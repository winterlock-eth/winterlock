//! Keccak-f permutations, time and heap use of the experimental leanSPHINCS:160-v1 signer, standard
//! profile, from the core's own counter: making a key, and the spread over many signatures. Then
//! the same over two cores: what the caller waits for is the longer half of each phase and what
//! runs on one core. The two halves run one after the other here, each counted on its own.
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
    use winterlock_core::leansphincs160_budget::{Step, sign, sign_spread};
    use winterlock_core::stateless::budget::Budget;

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

    println!("over two cores:");
    let plan = l::plan(&seed, Profile::Standard, level).unwrap();
    let mut kept = vec![[0u8; l::NB]; plan.count as usize];
    let half = kept.len() / 2;
    let (first, second) = kept.split_at_mut(half);
    taken();
    l::nodes(&plan.p, &seed, level, 0, first);
    let a = taken();
    l::nodes(&plan.p, &seed, level, half as u32, second);
    let b = taken();
    assert_eq!(Key::from_nodes(&seed, Profile::Standard, level, kept).unwrap().public_key(), pk);
    println!("  the key's nodes in two halves: {a} and {b} permutations; the key from them on one core: {}", taken());

    // the budget's two entries, for the first 32 bytes of each message as the digest recorded last
    let (mut one_core, mut both_cores, mut waited) = (vec![], vec![], vec![]);
    let (mut rounds, mut search, mut here, mut there, mut end) = (vec![], vec![], vec![], vec![], vec![]);
    let mut heap_peak = 0;
    for m in &messages {
        let digest: [u8; 32] = m[..32].try_into().unwrap();
        let budget = Budget { limit: l::STANDARD_LIMIT, count: 1, last: Some(digest) };
        taken();
        let want = sign(&key, &budget, &digest).unwrap();
        one_core.push(taken() as f64);
        // the permutations of the two halves of each call; nothing is hashed between the calls
        let mut halves = Vec::with_capacity(64);
        let before = heap::now();
        heap::peak();
        let signed = sign_spread(&key, &budget, &digest, &mut |here, there| {
            assert_eq!(taken(), 0);
            here();
            let a = taken();
            there();
            halves.push((a as f64, taken() as f64));
        })
        .unwrap();
        heap_peak = heap_peak.max(heap::peak() - before);
        let rest = taken() as f64;
        assert!(matches!(signed, Step::Signed(_)) && signed == want);
        // the last call makes the parts, those before it are the rounds of the randomizer search
        let (a, b) = halves.pop().unwrap();
        rounds.push(halves.len() as f64);
        search.push(halves.iter().map(|&(a, b)| a.max(b)).sum::<f64>());
        both_cores.push(halves.iter().map(|&(a, b)| a + b).sum::<f64>() + a + b + rest);
        waited.push(search[search.len() - 1] + a.max(b) + rest);
        here.push(a);
        there.push(b);
        end.push(rest);
    }
    line("signature and its check on one core, permutations", &one_core, 0);
    line("the same over two cores, permutations of both", &both_cores, 0);
    line("what the caller waits for, permutations", &waited, 0);
    line("of which the randomizer search", &search, 0);
    line("rounds of that search", &rounds, 1);
    line("of which the parts, first core", &here, 0);
    line("the parts, second core", &there, 0);
    line("of which the end on one core, with the check", &end, 0);
    println!("  heap: {heap_peak} B at the peak of a signature, above the key");
}
