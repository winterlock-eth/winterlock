//! Keccak-f permutations, time and heap use of the experimental leanSPHINCS:160-v1 signer, standard
//! profile, from the core's own counter: making a key, and the spread over many signatures.
//!
//! usage: cargo run --release --example l160_counts --features count [MESSAGES] [KEPT_LEVEL]
//!        (default 256 messages, kept level 1)

#[cfg(not(feature = "count"))]
fn main() {
    eprintln!("l160_counts needs the permutation counter: add --features count");
    std::process::exit(2);
}

/// The system allocator, counting the bytes in use and their peak. The only unsafe code of the
/// examples: the core itself has none.
#[cfg(feature = "count")]
mod heap {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::sync::atomic::{AtomicUsize, Ordering};

    static NOW: AtomicUsize = AtomicUsize::new(0);
    static PEAK: AtomicUsize = AtomicUsize::new(0);

    pub struct Counting;

    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let now = NOW.fetch_add(layout.size(), Ordering::Relaxed) + layout.size();
            PEAK.fetch_max(now, Ordering::Relaxed);
            unsafe { System.alloc(layout) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            NOW.fetch_sub(layout.size(), Ordering::Relaxed);
            unsafe { System.dealloc(ptr, layout) }
        }
    }

    /// The bytes in use now.
    pub fn now() -> usize {
        NOW.load(Ordering::Relaxed)
    }

    /// The most bytes in use since the last call, and a new start from what is in use now.
    pub fn peak() -> usize {
        PEAK.swap(NOW.load(Ordering::Relaxed), Ordering::Relaxed)
    }
}

#[cfg(feature = "count")]
#[global_allocator]
static ALLOCATOR: heap::Counting = heap::Counting;

#[cfg(feature = "count")]
fn main() {
    use std::time::Instant;
    use winterlock_core::keccak::{self, keccak256_parts};
    use winterlock_core::leansphincs160::{self as l, Key, Profile};

    fn taken() -> u64 {
        let n = keccak::permutations() as u64;
        keccak::reset_permutations();
        n
    }

    /// least, median, mean, most
    fn stats(v: &[f64]) -> (f64, f64, f64, f64) {
        let mut v = v.to_vec();
        v.sort_by(f64::total_cmp);
        (v[0], v[v.len() / 2], v.iter().sum::<f64>() / v.len() as f64, v[v.len() - 1])
    }

    fn line(what: &str, v: &[f64], digits: usize) {
        let (least, median, mean, most) = stats(v);
        println!(
            "  {what}: least {least:.digits$}, median {median:.digits$}, mean {mean:.digits$}, most {most:.digits$}"
        );
    }

    let mut args = std::env::args().skip(1);
    let n: u32 = args.next().map(|a| a.parse().expect("a number of messages")).unwrap_or(256);
    let level: u32 = args.next().map(|a| a.parse().expect("a kept level")).unwrap_or(l::DEFAULT_KEPT_LEVEL);
    let seed = keccak256_parts(&[b"l160_counts seed"]);
    let messages: Vec<[u8; 40]> = (0..n)
        .map(|i| {
            let mut m = [0u8; 40];
            m[..32].copy_from_slice(&keccak256_parts(&[b"l160_counts message", &i.to_be_bytes()]));
            m[32..].copy_from_slice(&keccak256_parts(&[b"l160_counts tail", &i.to_be_bytes()])[..8]);
            m
        })
        .collect();
    println!(
        "winterlock-core {}, keccak backend {}, {n} messages",
        env!("CARGO_PKG_VERSION"),
        keccak::backend().name()
    );

    let before = heap::now();
    heap::peak();
    taken();
    let t = Instant::now();
    let key = Key::new(&seed, Profile::Standard, level).unwrap();
    let seconds = t.elapsed().as_secs_f64();
    let (held, peak) = (heap::now() - before, heap::peak() - before);
    let keygen = taken();
    println!(
        "leanSPHINCS:160-v1, standard profile, kept level {level} ({} nodes, {} B to store): key generation {keygen} permutations, {:.3} s",
        key.kept_nodes().len(),
        key.kept_nodes_bytes().len(),
        seconds
    );
    println!("  heap: the key holds {held} B; {peak} B at the peak of making it");
    let nodes = key.kept_nodes().to_vec();
    taken();
    let t = Instant::now();
    let again = Key::from_nodes(&seed, Profile::Standard, level, nodes).unwrap();
    println!("  the key from its stored nodes: {} permutations, {:.3} ms", taken(), t.elapsed().as_secs_f64() * 1e3);
    assert_eq!(again.public_key(), key.public_key());
    drop(again);

    let pk = key.public_key();
    let (mut perms, mut ms, mut tries, mut counters, mut verify_ms) = (vec![], vec![], vec![], vec![], vec![]);
    let mut heap_peak = 0;
    for m in &messages {
        tries.push((key.grind_range(m, 0, l::ATTEMPTS).unwrap() + 1) as f64);
        taken();
        let before = heap::now();
        heap::peak();
        let t = Instant::now();
        let sig = key.sign(m).unwrap();
        let elapsed = t.elapsed().as_secs_f64() * 1e3;
        heap_peak = heap_peak.max(heap::peak() - before);
        ms.push(elapsed);
        perms.push(taken() as f64);
        counters.push(l::signature_counters(&sig).unwrap().iter().map(|&c| c as f64 + 1.0).sum::<f64>());
        let t = Instant::now();
        assert!(l::verify(&pk, m, &sig));
        verify_ms.push(t.elapsed().as_secs_f64() * 1e3);
        assert_eq!(taken(), 920, "permutations of one verification");
    }
    line("signature, permutations", &perms, 0);
    line("signature, ms", &ms, 2);
    line("of which the randomizer search, tries", &tries, 0);
    line("of which the three WOTS+C counter searches, tries", &counters, 0);
    let rest: Vec<f64> = perms.iter().zip(&tries).zip(&counters).map(|((p, t), c)| p - t - c).collect();
    line("the rest", &rest, 0);
    println!(
        "  heap: {heap_peak} B at the peak of a signature, above the key (the signature itself is {} B)",
        l::SIG_BYTES
    );
    println!("  verification: 920 permutations, every signature; {:.3} ms median", stats(&verify_ms).1);
}
