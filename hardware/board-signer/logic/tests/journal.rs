//! Storage invariants independent of a particular credential or request.
use winterlock_board::sim::{SimFlash, WriteFault};
use winterlock_board::store::log::{Log, LogError};

#[test]
fn erase_checks_the_last_sector_too() {
    for skip in 0..3 {
        let mut flash = SimFlash::new(3);
        flash.mem.fill(0);
        flash.corrupt_at = Some(skip);
        let mut log = Log::new(flash);
        assert_eq!(log.wipe(), Err(LogError::ReadBack));
        assert!(log.stopped());
        assert_eq!(log.append(1, &[b"no"]), Err(LogError::Stopped));
        log.wipe().unwrap();
        assert!(log.all_blank().unwrap());
        assert!(!log.stopped());
    }
}

#[test]
fn a_failed_append_stops_the_log_until_rescan() {
    let mut original = Log::new(SimFlash::new(3));
    original.append(1, &[b"prefix"]).unwrap();
    // Multiple unaligned parts, several write buffers and two sectors.
    let parts: &[&[u8]] = &[b"abc", &[0x35; 4221], b"z"];
    let mut complete = Log::new(original.flash.reboot());
    complete.scan(|_, _| {}).unwrap();
    complete.append(2, parts).unwrap();

    for op in 0..complete.flash.ops {
        for fault in [None, Some(WriteFault::Ignored), Some(WriteFault::Torn)] {
            let mut log = Log::new(original.flash.reboot());
            log.scan(|_, _| {}).unwrap();
            match fault {
                None => log.flash.corrupt_at = Some(op),
                Some(f) => log.flash.fail_after(op, f, 57),
            }
            assert!(log.append(2, parts).is_err());
            assert!(log.stopped());
            let count = log.flash.ops;
            assert_eq!(log.append(3, &[b"no"]), Err(LogError::Stopped));
            assert_eq!(log.flash.ops, count);
            // A reported failure can leave a complete record. Never forget a
            // previously committed record or any record seen after rescan.
            let mut seen = Vec::new();
            log.scan(|record, _| seen.push(record.ty)).unwrap();
            assert!(seen == [1] || seen == [1, 2]);
            assert!(!log.stopped());
            log.append(3, &[b"after scan"]).unwrap();
            let mut reboot = Log::new(log.flash.reboot());
            let mut found = Vec::new();
            reboot.scan(|record, _| found.push(record.ty)).unwrap();
            seen.push(3);
            assert_eq!(found, seen);
        }
    }
}
