//! Offline D6 qualification, isolated from the firmware's admin partition.
//! Exercise the real append/read-back code with simulated power loss. A
//! separate write-once witness for each append catches a missing log tail.
//! A rollback of both sectors is outside this test's durable-store contract.

#[path = "../../../../core/tests/common/offline_d6.rs"]
mod offline_d6;

use embedded_storage::nor_flash::NorFlash;
use offline_d6::{Device, Request};
use std::sync::{Arc, Barrier, Mutex};
use winterlock_board::sim::{SimFlash, WriteFault};
use winterlock_board::store::log::{Log, SECTOR, record_size};
use winterlock_core::flat_offline::{HEADER, USE};
use winterlock_core::keccak::keccak256;

const TREE: u8 = 0x41;
const RESERVED: u8 = 0x42;
const LEAVES: usize = 4;
const WITNESS: usize = 32;
type Result<T> = std::result::Result<T, &'static str>;

// The journal fits in the first sector. Each reservation commits the
// hash of its entire prefix in a fresh word range in sector two.
fn provision(device: &Device) -> SimFlash {
    let mut log = Log::new(SimFlash::new(2));
    log.append(TREE, &[&device.registration()]).unwrap();
    log.flash.reboot()
}

fn read(log: &mut Log<impl NorFlash>) -> Result<Vec<u8>> {
    let mut bytes = vec![];
    let mut damaged = false;
    let scan = log
        .scan(|record, payload| {
            let expected = if bytes.is_empty() {
                (TREE, HEADER)
            } else {
                (RESERVED, USE)
            };
            if (record.ty, record.len as usize) != expected || bytes.len() >= HEADER + USE * LEAVES
            {
                damaged = true;
            } else {
                bytes.extend_from_slice(&payload[..expected.1]);
            }
        })
        .map_err(|_| "read failed")?;
    // The admin log can skip records torn by a cut. Here even one skipped
    // record makes this disposable tree unusable, including on restart.
    if scan.skipped != 0 || damaged || bytes.is_empty() || log.end() >= SECTOR {
        return Err("unavailable history");
    }
    for i in 0..LEAVES {
        let mut witness = [0; WITNESS];
        log.flash
            .read(SECTOR + (i * WITNESS) as u32, &mut witness)
            .map_err(|_| "witness read failed")?;
        let expected = bytes
            .get(..HEADER + (i + 1) * USE)
            .map(keccak256)
            .unwrap_or([0xff; WITNESS]);
        if witness != expected {
            return Err("history differs from witness");
        }
    }
    Ok(bytes)
}

// Exclusive access through the entire transaction. Every request loads the
// durable log again, even if another host reviewed at the same time.
fn approve(
    flash: &mut SimFlash,
    device: &Device,
    live: [u8; 32],
    request: Request,
) -> Result<Vec<u8>> {
    let mut log = Log::new(flash);
    let current = read(&mut log)?;
    let next = device.reserve(&current, live, request)?;
    if next != current {
        let n = (current.len() - HEADER) / USE;
        if n >= LEAVES || log.end() + record_size(USE as u32) >= SECTOR {
            return Err("journal full");
        }
        log.append(RESERVED, &[&next[current.len()..]])
            .map_err(|_| "reservation failed")?;
        log.flash
            .write(SECTOR + (n * WITNESS) as u32, &keccak256(&next))
            .map_err(|_| "witness failed")?;
    }
    let back = read(&mut log)?;
    if back != next {
        return Err("wrong readback");
    }
    device.sign(&back, live, request)
}

#[test]
fn power_cuts_and_failed_writes_never_release_an_uncommitted_vote() {
    let signer = Device::fixture(3, 1);
    let live = signer.registration();
    let mut base = provision(&signer);
    assert!(signer.sign(&live, live, Request::Pay(1)).is_err());
    for tx in [Request::Pay(1), Request::Cancel] {
        let mut complete = base.reboot();
        let sig = approve(&mut complete, &signer, live, tx).unwrap();
        assert_eq!(complete.ops, 3, "log header, body and witness");
        for cut in 0..complete.ops {
            for pattern in 1..=16 {
                let mut interrupted = base.reboot();
                interrupted.cut_after(cut, pattern);
                assert!(approve(&mut interrupted, &signer, live, tx).is_err());
                assert!(interrupted.off);
                let mut restarted = interrupted.reboot();
                let mut log = Log::new(restarted.reboot());
                match read(&mut log) {
                    // A valid prefix may have no new record or a complete one.
                    Ok(state) => {
                        let committed = signer.reserve(&state, live, tx).unwrap() == state;
                        if committed {
                            assert!(
                                approve(&mut restarted, &signer, live, Request::Pay(2)).is_err()
                            );
                        }
                        assert_eq!(approve(&mut restarted, &signer, live, tx).unwrap(), sig);
                    }
                    Err(_) => {
                        assert!(approve(&mut restarted, &signer, live, tx).is_err());
                        assert!(approve(&mut restarted, &signer, live, Request::Pay(2)).is_err());
                    }
                }
            }
            let mut corrupted = base.reboot();
            corrupted.corrupt_at = Some(cut);
            assert!(approve(&mut corrupted, &signer, live, tx).is_err());
            for fault in [WriteFault::Ignored, WriteFault::Torn] {
                let mut failed = base.reboot();
                failed.fail_after(cut, fault, 7);
                assert!(approve(&mut failed, &signer, live, tx).is_err());
            }
        }
        let mut reboot = complete.reboot();
        assert_eq!(approve(&mut reboot, &signer, live, tx).unwrap(), sig);
        assert_eq!(reboot.ops, 0, "an exact retry never consumes another cell");
        base = reboot;
    }
}

#[test]
fn deletion_damage_and_replacement_refuse_stale_requests() {
    let signer = Device::fixture(3, 1);
    let live = signer.registration();
    let mut flash = provision(&signer);
    let first = approve(&mut flash, &signer, live, Request::Pay(1)).unwrap();
    for damage in 0..4 {
        let mut broken = flash.reboot();
        let start = record_size(HEADER as u32) as usize;
        match damage {
            0 => broken.mem.fill(0xff),
            1 => broken.mem[start..SECTOR as usize].fill(0xff),
            2 => broken.mem[start + 12] ^= 1,
            _ => broken.mem[SECTOR as usize..].fill(0xff),
        }
        // Even a retry of the original digest must stop on damaged history.
        assert!(approve(&mut broken, &signer, live, Request::Pay(1)).is_err());
        assert!(approve(&mut broken, &signer, live, Request::Pay(2)).is_err());
        assert_eq!(broken.ops, 0);
    }
    let fresh = Device::fixture(4, 2);
    let next = fresh.registration();
    assert!(approve(&mut flash, &signer, next, Request::Pay(1)).is_err());
    assert!(approve(&mut flash, &fresh, next, Request::Pay(1)).is_err());
    let mut new_flash = provision(&fresh);
    assert!(approve(&mut new_flash, &fresh, live, Request::Pay(1)).is_err());
    assert_eq!(new_flash.ops, 0);
    let second = approve(&mut new_flash, &fresh, next, Request::Pay(1)).unwrap();
    assert_ne!(&first[416..480], &second[416..480]);
}

#[test]
fn concurrent_requests_leave_one_payment_and_a_cancellation() {
    let signer = Device::fixture(3, 1);
    let live = signer.registration();
    let flash = Arc::new(Mutex::new(provision(&signer)));
    let barrier = Arc::new(Barrier::new(2));
    let jobs = [1, 2].map(|n| {
        let flash = Arc::clone(&flash);
        let barrier = Arc::clone(&barrier);
        std::thread::spawn(move || {
            let signer = Device::fixture(3, 1);
            barrier.wait();
            approve(&mut flash.lock().unwrap(), &signer, live, Request::Pay(n))
        })
    });
    let results = jobs.map(|t| t.join().unwrap());
    assert_eq!(results.iter().filter(|r| r.is_ok()).count(), 1);
    let mut reboot = flash.lock().unwrap().reboot();
    let winner = results.iter().position(|r| r.is_ok()).unwrap();
    assert_eq!(
        approve(&mut reboot, &signer, live, Request::Pay(winner as u64 + 1)),
        results[winner]
    );
    let cancel = approve(&mut reboot, &signer, live, Request::Cancel).unwrap();
    assert_eq!(cancel[63], 1);
    assert!(approve(&mut reboot, &signer, live, Request::Pay(3)).is_err());
}
