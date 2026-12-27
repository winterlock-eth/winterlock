//! leanSPHINCS:160-v1, Ethereum's stateless hash-based key type with 20-byte hash values: an
//! experimental signer for it.
//!
//! Experimental. Upstream is under audit and may change, and a change there changes keys and
//! signatures here. This signer is tested against the reference signer, not proved. It is a key
//! type of its own: its keys, its hashes and its code are not those of [`crate::leansphincs`] and
//! [`crate::leansphincs_f`], and [`crate::stateless`] does not know it.
//!
//! Parameters: n = 20; a hypertree of three layers of heights 5, 5 and 20 from the bottom (30 in
//! all); FORS with k = 17 trees of height a = 10, whose roots are hashed into one value; WOTS+C
//! with 40 chains of w = 16 and target sum 375. A public key is PK.seed ‖ PK.root (40 bytes), a
//! message is 40 bytes and a signature is 6,772 bytes: the randomizer R, the 17 FORS openings,
//! then for each layer a counter, 40 chain values and a path.
//!
//! Specification and reference: ethereum/lean-sphincs (https://github.com/ethereum/lean-sphincs)
//! at tag v0.2, commit 395169fc92c7c378aa7f39ef9c06af38a2ace67c, MIT OR Apache-2.0. Its Lean file
//! formal/Scheme/Spec.lean is the specification, and its Python signer evm/sphincs.py is the
//! reference: this repository holds that file unchanged, with both licences, under
//! contracts/vendor/lean-sphincs. Upstream has no Rust signer. This module is written for this core
//! after the Python signer, definition by definition, and makes the same bytes
//! (tests/leansphincs160_vectors.rs: the vectors of signer/tools/leansphincs160_vectors.py,
//! upstream's ten vectors and the contracts' fixtures).
//!
//! Hashes: Th(P, address, x) = keccak256(P ‖ address ‖ x)[0:20]. The address is the compressed one
//! of FIPS 205, 22 bytes: layer (1), tree (8), type (1), key pair (4) and two words (4 each), big
//! endian. Secrets are the output of SHAKE256(P ‖ address ‖ seed), 20 bytes each, so the seed
//! enters SHAKE256 only.
//!
//! Pruning profiles: a key keeps the first 2^b leaves of the top tree, whose height is 20, and
//! replaces the tree's other nodes by pseudo-random surrogates. A signature searches for a
//! randomizer whose top leaf is a kept one, about 2^(20 - b) digests. b is part of the key: it
//! enters P, so the two profiles of one seed are two keys. [`Profile::Standard`] has b = 10 and
//! upstream's limit of 130,687 signing requests for a key. [`Profile::Automated`] has b = 20, no
//! search and a limit of 33,981,680, and is the same code with another b. Its key is 2^20 one-time
//! keys, about 644 million Keccak-f permutations, so it is a key for a server, not for a board.
//!
//! What a signer stores, as in [`crate::leansphincs_f`]: one level of the kept part of the top
//! tree. Level c has 2^(b - c) nodes of 20 bytes, and a signature computes the 2^c one-time keys
//! under the kept node above its leaf anew (613 permutations each) and checks that they hash to
//! that node. [`DEFAULT_KEPT_LEVEL`] is 1 for the standard profile: 512 nodes, 10,240 bytes. A
//! signature then takes about 86,100 permutations on average, of which 1,227 are those two
//! one-time keys and their node. [`plan`] and [`nodes`] compute any range of the kept nodes, so a
//! platform can split the work of a key (two cores, workers) and pass them to
//! [`Key::from_nodes`], or cache them ([`Key::kept_nodes`]).
//!
//! A signature in parts, for two cores: [`Key::grind_range`] finds the randomizer,
//! [`Key::fors_part`] makes any of the 17 FORS trees, [`Key::leaves_part`] any of the one-time
//! keys that a signature computes, and [`Key::finish`] the signature from them. [`Key::sign`] is
//! these four, one after the other. What each costs, in permutations on average:
//!
//! ```text
//!   randomizer search                             1,024   any ranges of candidates
//!   17 FORS trees, 2,198 each                    37,366   any ranges of trees
//!   66 one-time keys, 613 each                   40,458   any ranges of keys (64 + 2^c of them)
//!   three WOTS+C signatures, 2,398 each           7,194   on one core: each is a counter search
//!                                                         (2,017), the secrets and the chains (381)
//!   nodes over the one-time keys, FORS key,          72   on one core
//!   and finding the candidate again
//! ```
//!
//! The parts do not count signatures and do not check the signature. A caller signs over two cores
//! with [`crate::leansphincs160_budget::sign_spread`], which does both.
//!
//! Signing is deterministic: a key and a message give one signature. Each of its four searches
//! (the randomizer, and the counter of each layer's WOTS+C signature) stops after [`ATTEMPTS`]
//! tries, as the specification says, and [`Key::sign`] then returns an error.
//!
//! This module does not count or store signatures. Upstream's limits count every signing request
//! for a key, also a repeated one and one that returns no signature. A caller keeps that count in
//! durable storage, adds to it before it calls [`Key::sign`], and stops at the limit. A key used
//! in two places (for example in a member and in Safe's own signer contract) has one count.

use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;

use crate::Error;
use crate::keccak::{Keccak256, RATE, keccak256, keccak256_parts, permute};

/// The bytes of a hash value.
pub const NB: usize = 20;
/// The heights of the three layers of trees, the bottom layer first: 30 in all.
pub const LAYERS: [u32; 3] = [5, 5, 20];
/// FORS: [`K`] trees of height [`A`].
pub const K: usize = 17;
pub const A: u32 = 10;
/// WOTS+C: [`V`] chains of [`W`] positions, with digits of sum [`TARGET`].
pub const V: usize = 40;
pub const W: u32 = 16;
pub const TARGET: u32 = 375;
/// The bytes of a message.
pub const MSG_BYTES: usize = 40;
/// The bytes of a public key: PK.seed ‖ PK.root.
pub const PK_BYTES: usize = 2 * NB;
pub const SIG_BYTES: usize = 6772;
/// The bytes of a member's proof: the public key, then the signature.
pub const PROOF_BYTES: usize = PK_BYTES + SIG_BYTES;
/// Each search of the signer stops after this many tries: the randomizer, and the counter of each
/// of the three WOTS+C signatures.
pub const ATTEMPTS: u64 = 1 << 32;
/// Upstream's limit of signing requests for a key of the standard profile (`Profile.limit` in
/// formal/Scheme/Spec.lean). It counts every request, also a repeated one and one that returns no
/// signature. Nothing here counts them: the caller does.
pub const STANDARD_LIMIT: u64 = 130_687;
/// Upstream's limit of signing requests for a key of the automated profile, counted in the same way.
pub const AUTOMATED_LIMIT: u64 = 33_981_680;
/// The level of the kept part of the top tree that a signer stores for the standard profile: 512
/// nodes, 10,240 bytes.
pub const DEFAULT_KEPT_LEVEL: u32 = 1;

/// A 20-byte hash value.
pub type Node = [u8; NB];

const TAG: &[u8; 11] = b"leanSPHINCS";
/// The framing of a message under the context "leanSPHINCS:160-v1", as in FIPS 205:
/// 0x00 ‖ len(context) ‖ context.
const FRAME: &[u8; 20] = b"\x00\x12leanSPHINCS:160-v1";

// Address types. 0 to 6 are those of FIPS 205.
const CHAIN: u8 = 0;
const WOTS_PK: u8 = 1;
const TREE: u8 = 2;
const FORS_TREE: u8 = 3;
const FORS_ROOTS: u8 = 4;
const WOTS_PRF: u8 = 5;
const FORS_PRF: u8 = 6;
const ENCODING: u8 = 7;
const SURROGATE: u8 = 8;
const KEYS: u8 = 9;

/// The height of the top tree.
const TOP_HEIGHT: u32 = LAYERS[2];
/// Offsets in a hash input P ‖ address ‖ x: the address, its two last words, and x.
const ADRS_AT: usize = NB;
const WORD2_AT: usize = ADRS_AT + 14;
const WORD3_AT: usize = ADRS_AT + 18;
const X_AT: usize = ADRS_AT + 22;
/// Where the first layer's signature starts: after R and the FORS openings.
const LAYERS_AT: usize = NB + K * FORS_SIG;
/// One layer's WOTS+C signature: the counter and the chain values.
const WOTS_SIG: usize = 4 + V * NB;
/// One FORS tree's bytes in a signature: its opened secret and its 10 path nodes.
const FORS_SIG: usize = NB * (1 + A as usize);
/// One FORS tree's share of a signature made in parts ([`Key::fors_part`]): its opened secret and
/// path (220 bytes, as in the signature), then its root (20 bytes).
pub const FORS_PART: usize = FORS_SIG + NB;
/// The one-time keys of one tree of the bottom or the middle layer.
const LOWER_LEAVES: usize = 1 << LAYERS[0];

const _: () = assert!(LAYERS_AT + 3 * WOTS_SIG + 30 * NB == SIG_BYTES && PROOF_BYTES == 6812);
const _: () = assert!(LAYERS[0] + LAYERS[1] + LAYERS[2] == 30 && LAYERS[0] == LAYERS[1] && V * 4 == 8 * NB);
// The 17 FORS indices of 10 bits fill the digest's first 22 bytes, and the hypertree index comes
// from the next five.
const _: () = assert!((K * A as usize).div_ceil(8) == 22 && 22 + 5 <= 32);

/// A pruning profile: how many leaves of the top tree a key keeps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Profile {
    /// b = 10: the first 1,024 leaves.
    Standard,
    /// b = 20: every leaf of the top tree.
    Automated,
}

impl Profile {
    /// b: the key keeps the first 2^b leaves of the top tree.
    pub const fn b(self) -> u32 {
        match self {
            Profile::Standard => 10,
            Profile::Automated => 20,
        }
    }

    /// Upstream's limit of signing requests for a key: [`STANDARD_LIMIT`] or [`AUTOMATED_LIMIT`].
    pub const fn limit(self) -> u64 {
        match self {
            Profile::Standard => STANDARD_LIMIT,
            Profile::Automated => AUTOMATED_LIMIT,
        }
    }
}

/// A tree of the hypertree: its layer (0 is the bottom one) and its index on that layer.
#[derive(Clone, Copy)]
struct Tree {
    layer: u8,
    index: u64,
}

const TOP: Tree = Tree { layer: 2, index: 0 };

fn adrs(layer: u8, tree: u64, typ: u8, keypair: u32, word2: u32, word3: u32) -> [u8; 22] {
    let mut a = [0u8; 22];
    a[0] = layer;
    a[1..9].copy_from_slice(&tree.to_be_bytes());
    a[9] = typ;
    a[10..14].copy_from_slice(&keypair.to_be_bytes());
    a[14..18].copy_from_slice(&word2.to_be_bytes());
    a[18..].copy_from_slice(&word3.to_be_bytes());
    a
}

#[inline(always)]
fn trunc(d: [u8; 32]) -> Node {
    let mut n = [0u8; NB];
    n.copy_from_slice(&d[..NB]);
    n
}

/// SHAKE256 (FIPS 202) over the crate's Keccak-f: absorbs its input at once, then gives its output
/// in any pieces. A piece that needs a further block costs one more permutation.
struct Shake256 {
    st: [u64; 25],
    block: [u8; RATE],
    at: usize,
}

impl Shake256 {
    fn new(parts: &[&[u8]]) -> Shake256 {
        let mut s = Shake256 { st: [0; 25], block: [0; RATE], at: 0 };
        for part in parts {
            for &byte in *part {
                s.block[s.at] = byte;
                s.at += 1;
                if s.at == RATE {
                    s.absorb();
                }
            }
        }
        s.block[s.at..].fill(0);
        s.block[s.at] = 0x1F;
        s.block[RATE - 1] |= 0x80;
        s.absorb();
        s.squeeze();
        s
    }

    fn absorb(&mut self) {
        for (lane, b) in self.st.iter_mut().zip(self.block.chunks_exact(8)) {
            *lane ^= u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        }
        permute(&mut self.st);
        self.at = 0;
    }

    fn squeeze(&mut self) {
        for (b, lane) in self.block.chunks_exact_mut(8).zip(self.st.iter()) {
            b.copy_from_slice(&lane.to_le_bytes());
        }
        self.at = 0;
    }

    fn read(&mut self, out: &mut [u8]) {
        for o in out {
            if self.at == RATE {
                permute(&mut self.st);
                self.squeeze();
            }
            *o = self.block[self.at];
            self.at += 1;
        }
    }
}

/// The secrets at `address`, 20 bytes each, in order: SHAKE256(P ‖ address ‖ seed).
fn secrets(p: &Node, address: &[u8; 22], seed: &[u8; 32]) -> Shake256 {
    Shake256::new(&[p, address, seed])
}

/// P and the randomizer's secret of the seed's key with kept height b:
/// SHAKE256("leanSPHINCS" ‖ 0^8 ‖ b ‖ address(KEYS) ‖ seed), 52 bytes.
fn parameters(seed: &[u8; 32], b: u32) -> (Node, [u8; 32]) {
    let mut head = [0u8; NB];
    head[..TAG.len()].copy_from_slice(TAG);
    head[NB - 1] = b as u8;
    let mut o = Shake256::new(&[&head, &adrs(0, 0, KEYS, 0, 0, 0), seed]);
    let (mut p, mut prf) = ([0u8; NB], [0u8; 32]);
    o.read(&mut p);
    o.read(&mut prf);
    (p, prf)
}

/// Chain `i` of the one-time key at `leaf` of `tree`, from position `start` to position `end`.
fn chain(p: &Node, tree: Tree, leaf: u32, i: u32, x: &[u8], start: u32, end: u32) -> Node {
    let mut b = [0u8; X_AT + NB];
    b[..NB].copy_from_slice(p);
    b[ADRS_AT..X_AT].copy_from_slice(&adrs(tree.layer, tree.index, CHAIN, leaf, i, 0));
    b[X_AT..].copy_from_slice(x);
    for j in start..end {
        b[WORD3_AT..X_AT].copy_from_slice(&j.to_be_bytes());
        let d = keccak256(&b);
        b[X_AT..].copy_from_slice(&d[..NB]);
    }
    let mut v = [0u8; NB];
    v.copy_from_slice(&b[X_AT..]);
    v
}

/// The WOTS+C one-time public key at `leaf` of `tree`: one SHAKE256 call gives the 40 chain
/// secrets, each is walked 15 steps, and the ends are hashed.
fn wots_pk(p: &Node, seed: &[u8; 32], tree: Tree, leaf: u32) -> Node {
    let mut sk = secrets(p, &adrs(tree.layer, tree.index, WOTS_PRF, leaf, 0, 0), seed);
    let mut h = Keccak256::new();
    h.update(p).update(&adrs(tree.layer, tree.index, WOTS_PK, leaf, 0, 0));
    let mut x = [0u8; NB];
    for i in 0..V as u32 {
        sk.read(&mut x);
        h.update(&chain(p, tree, leaf, i, &x, 0, W - 1));
    }
    trunc(h.finalize())
}

/// Node `i` at height `z` of `tree`, from its two children.
fn tree_node(p: &Node, tree: Tree, z: u32, i: u32, left: &[u8], right: &[u8]) -> Node {
    let mut b = [0u8; X_AT + 2 * NB];
    b[..NB].copy_from_slice(p);
    b[ADRS_AT..X_AT].copy_from_slice(&adrs(tree.layer, tree.index, TREE, 0, z, i));
    b[X_AT..X_AT + NB].copy_from_slice(left);
    b[X_AT + NB..].copy_from_slice(right);
    trunc(keccak256(&b))
}

/// Node `g` at height `height` of `tree`, from the 2^height one-time keys under it (`nodes`, which
/// is overwritten). With `open`, the place of a leaf among them and where to write: also appends
/// that leaf's `height` path siblings, lowest first.
fn join(p: &Node, tree: Tree, height: u32, g: u32, nodes: &mut [Node], mut open: Option<(usize, &mut Vec<u8>)>) -> Node {
    debug_assert_eq!(nodes.len(), 1 << height);
    let mut len = nodes.len();
    for z in 0..height {
        if let Some((local, out)) = open.as_mut() {
            out.extend_from_slice(&nodes[(*local >> z) ^ 1]);
        }
        let off = g << (height - z - 1);
        for j in 0..len / 2 {
            nodes[j] = tree_node(p, tree, z + 1, off + j as u32, &nodes[2 * j], &nodes[2 * j + 1]);
        }
        len /= 2;
    }
    nodes[0]
}

/// What making a key of `profile` stored from level c involves: P, and the nodes 0 .. `count` of
/// level c of the top tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plan {
    /// P, the public seed: the first half of the public key.
    pub p: Node,
    pub profile: Profile,
    /// c: the level of the kept part of the top tree that the signer stores, 0 (its leaves) to b
    /// (its root).
    pub level: u32,
    /// 2^(b - c)
    pub count: u32,
}

pub fn plan(seed: &[u8; 32], profile: Profile, level: u32) -> Result<Plan, Error> {
    Ok(plan_and_prf(seed, profile, level)?.0)
}

/// The plan, and the randomizer's secret, which only a [`Key`] holds.
fn plan_and_prf(seed: &[u8; 32], profile: Profile, level: u32) -> Result<(Plan, [u8; 32]), Error> {
    let b = profile.b();
    if level > b {
        return Err(Error::Invalid("the kept level c is 0 to b"));
    }
    let (p, prf) = parameters(seed, b);
    Ok((Plan { p, profile, level, count: 1 << (b - level) }, prf))
}

/// Nodes `first`, `first + 1`, ... of level `level` of the top tree into `out` (one per slot),
/// each from its 2^level one-time keys. Any range inside a key's kept nodes: split them between
/// cores or workers and join them for [`Key::from_nodes`].
pub fn nodes(p: &Node, seed: &[u8; 32], level: u32, first: u32, out: &mut [Node]) {
    debug_assert!(level <= TOP_HEIGHT && (first as u64 + out.len() as u64) << level <= 1 << TOP_HEIGHT);
    let mut leaves = vec![[0u8; NB]; 1 << level];
    for (g, o) in (first..).zip(out) {
        for (j, l) in leaves.iter_mut().enumerate() {
            *l = wots_pk(p, seed, TOP, (g << level) + j as u32);
        }
        *o = join(p, TOP, level, g, &mut leaves, None);
    }
}

/// What runs two pieces of work at the same time and returns when both are done, the first on the
/// caller's core and the second on the other: the board's `Platform::both`, or two threads. One
/// core runs them one after the other, in any order. It must run each of the two; running one
/// again repeats its work and changes nothing.
pub type Both<'a> = dyn FnMut(&mut (dyn FnMut() + Send), &mut (dyn FnMut() + Send)) + 'a;

/// How many candidates each core tries in one round of the randomizer search over two cores. A
/// round without a hit costs both cores this many permutations (and one more for R_0), and a round
/// hits with probability 0.22 for the standard profile: 4.5 rounds and about 580 permutations a
/// core on average, where the least possible is 512.
const GRIND_CHUNK: u64 = 128;
/// The 17 FORS trees cost as much as 61 one-time keys: 37,366 permutations and 37,393.
const FORS_IN_LEAVES: usize = 61;

const NO_RANDOMIZER: Error = Error::Invalid("no randomizer in 2^32 tries puts the signature under a kept leaf");
const HALF_RUN: Error = Error::Invalid("one of the two halves of a signature did not run");

/// A leanSPHINCS:160-v1 key of one profile, stored from level c of the kept part of its top tree
/// up. Holds the secret seed and the randomizer's secret.
#[derive(Clone)]
pub struct Key {
    seed: [u8; 32],
    prf: [u8; 32],
    plan: Plan,
    /// Levels c ..= b of the kept part of the top tree, one after the other: level l has
    /// 2^(b - l) nodes.
    tree: Vec<Node>,
    /// The 20 - b surrogate siblings above the kept part.
    surrogates: Vec<Node>,
    root: Node,
}

/// Where level c + `up` starts in a tree stored from level c, with n = b - c levels above it.
fn level_offset(n: u32, up: u32) -> usize {
    (1usize << (n + 1)) - (1usize << (n + 1 - up))
}

/// The two secrets are cleared when a key is dropped; `black_box` makes the compiler keep the
/// zeros, as if they were read (the core has no unsafe code for volatile writes).
impl Drop for Key {
    fn drop(&mut self) {
        self.seed.fill(0);
        self.prf.fill(0);
        core::hint::black_box((&self.seed, &self.prf));
    }
}

impl Key {
    /// Makes the key: all 2^b one-time keys on this core.
    pub fn new(seed: &[u8; 32], profile: Profile, level: u32) -> Result<Key, Error> {
        let (plan, prf) = plan_and_prf(seed, profile, level)?;
        let mut kept = Vec::with_capacity(2 * plan.count as usize - 1);
        kept.resize(plan.count as usize, [0u8; NB]);
        nodes(&plan.p, seed, level, 0, &mut kept);
        Key::from_plan(seed, prf, plan, kept)
    }

    /// The key from its kept nodes (computed elsewhere, or cached). The nodes are not checked
    /// here: a wrong one gives another public key, which the caller compares with the one it
    /// expects. A signature checks the one kept node above its leaf.
    pub fn from_nodes(seed: &[u8; 32], profile: Profile, level: u32, kept: Vec<Node>) -> Result<Key, Error> {
        let (plan, prf) = plan_and_prf(seed, profile, level)?;
        Key::from_plan(seed, prf, plan, kept)
    }

    /// The key from this seed's plan and secret and its kept nodes.
    fn from_plan(seed: &[u8; 32], prf: [u8; 32], plan: Plan, kept: Vec<Node>) -> Result<Key, Error> {
        let (b, p) = (plan.profile.b(), plan.p);
        if kept.len() != plan.count as usize {
            return Err(Error::Invalid("kept nodes: a key has 2^(b - c) of them"));
        }
        let n = b - plan.level;
        let mut tree = kept;
        tree.reserve_exact(plan.count as usize - 1);
        for up in 1..=n {
            let below = level_offset(n, up - 1);
            for j in 0..(1usize << (n - up)) {
                let v = tree_node(&p, TOP, plan.level + up, j as u32, &tree[below + 2 * j], &tree[below + 2 * j + 1]);
                tree.push(v);
            }
        }
        let mut root = tree[level_offset(n, n)];
        // the surrogates above the kept part are the blocks of one SHAKE256 call
        let mut surrogates = vec![[0u8; NB]; (TOP_HEIGHT - b) as usize];
        if b < TOP_HEIGHT {
            let mut o = secrets(&p, &adrs(TOP.layer, TOP.index, SURROGATE, 0, 0, 0), seed);
            for (z, s) in (b + 1..).zip(surrogates.iter_mut()) {
                o.read(s);
                root = tree_node(&p, TOP, z, 0, &root, s);
            }
        }
        Ok(Key { seed: *seed, prf, plan, tree, surrogates, root })
    }

    pub fn profile(&self) -> Profile {
        self.plan.profile
    }

    /// c: the level of the kept part of the top tree from which this key is stored.
    pub fn kept_level(&self) -> u32 {
        self.plan.level
    }

    /// P
    pub fn p(&self) -> Node {
        self.plan.p
    }

    pub fn root(&self) -> Node {
        self.root
    }

    /// P ‖ root (40 bytes), the key upstream's verifier takes. A member stores its keccak256
    /// ([`key_material`]).
    pub fn public_key(&self) -> [u8; PK_BYTES] {
        let mut k = [0u8; PK_BYTES];
        k[..NB].copy_from_slice(&self.plan.p);
        k[NB..].copy_from_slice(&self.root);
        k
    }

    /// The 2^(b - c) kept nodes of level c: public values, safe to cache.
    pub fn kept_nodes(&self) -> &[Node] {
        &self.tree[..self.plan.count as usize]
    }

    /// The kept nodes as one byte string (20 bytes each).
    pub fn kept_nodes_bytes(&self) -> Vec<u8> {
        self.kept_nodes().concat()
    }

    /// Signs a 40-byte message: the 6,772-byte signature, the one the reference signer makes for
    /// this seed and profile. It is not checked here ([`Key::member_proof`] checks its own). The
    /// call is one signing request of the key's limit: the caller counts it first.
    ///
    /// An error if a kept node is not what the seed gives ([`Key::from_nodes`] with a wrong
    /// cache), or if one of the four searches ends without a result after [`ATTEMPTS`] tries.
    pub fn sign(&self, m: &[u8; MSG_BYTES]) -> Result<Vec<u8>, Error> {
        let i = self.grind_range(m, 0, ATTEMPTS).ok_or(NO_RANDOMIZER)?;
        let fors = self.fors_part(m, i, 0..K)?;
        let leaves = self.leaves_part(m, i, 0..self.leaves_per_signature())?;
        self.finish(m, i, &fors, leaves)
    }

    /// A member's proof for a 32-byte digest: P ‖ root ‖ the signature of digest ‖ 0^8, 6,812
    /// bytes, checked with [`verify_proof`] before it is returned. One signing request, as
    /// [`Key::sign`].
    pub fn member_proof(&self, digest: &[u8; 32]) -> Result<Vec<u8>, Error> {
        self.checked_proof(digest, &self.sign(&message(digest))?)
    }

    /// The member's proof with this signature of `digest` ‖ 0^8, if it is one.
    fn checked_proof(&self, digest: &[u8; 32], sig: &[u8]) -> Result<Vec<u8>, Error> {
        let pk = self.public_key();
        let made = proof(&pk, sig)?;
        if !verify_proof(&key_material(&pk), digest, &made) {
            return Err(Error::SelfCheck("stateless signature"));
        }
        Ok(made)
    }

    /// [`Key::member_proof`] over two cores: the same bytes. `both` runs the two halves of each
    /// phase ([`Both`]).
    ///
    /// The randomizer search goes in rounds; the least hit wins, as on one core. Then one half is
    /// all 17 FORS trees and a few one-time keys, and the other half is the other one-time keys:
    /// within one one-time key of each other. The rest ([`Key::finish`]) and the check run on the
    /// caller's core.
    ///
    /// An error if `both` did not run both halves. The check at the end does not replace this: a
    /// later hit than the least one also gives a signature that verifies, but a second one for the
    /// same digest, which a budget does not count.
    pub(crate) fn member_proof_spread(&self, digest: &[u8; 32], both: &mut Both<'_>) -> Result<Vec<u8>, Error> {
        let m = message(digest);
        let i = self.grind_spread(&m, ATTEMPTS, both)?;
        let n = self.leaves_per_signature();
        let cut = (n - FORS_IN_LEAVES).div_ceil(2);
        let (mut here, mut there) = (None, None);
        both(&mut || here = Some((self.fors_part(&m, i, 0..K), self.leaves_part(&m, i, 0..cut))), &mut || {
            there = Some(self.leaves_part(&m, i, cut..n))
        });
        let ((fors, first), rest) = here.zip(there).ok_or(HALF_RUN)?;
        let (fors, mut leaves) = (fors?, first?);
        leaves.extend(rest?);
        let sig = self.finish(&m, i, &fors, leaves)?;
        drop(fors); // 4,080 bytes that the check needs no more
        self.checked_proof(digest, &sig)
    }

    /// The least candidate below `attempts` that hits, found over two cores in rounds of
    /// [`GRIND_CHUNK`] candidates each. Each half says that it ran, so a half that did not run is
    /// not taken for one without a hit.
    fn grind_spread(&self, m: &[u8; MSG_BYTES], attempts: u64, both: &mut Both<'_>) -> Result<u64, Error> {
        let mut from = 0;
        while from < attempts {
            let next = from + GRIND_CHUNK;
            let (mut here, mut there) = (None, None);
            both(&mut || here = Some(self.grind_range(m, from, GRIND_CHUNK)), &mut || {
                there = Some(self.grind_range(m, next, GRIND_CHUNK))
            });
            let (first, second) = here.zip(there).ok_or(HALF_RUN)?;
            if let Some(i) = first.or(second) {
                return if i < attempts { Ok(i) } else { Err(NO_RANDOMIZER) };
            }
            from = next + GRIND_CHUNK;
        }
        Err(NO_RANDOMIZER)
    }

    /// The least candidate i in `from .. from + count`, below [`ATTEMPTS`], whose randomizer
    /// R_0 + i puts the signature under a kept leaf, if any. [`Key::sign`] takes the least i from
    /// 0, so i + 1 is the number of randomizers it tries. Split the candidates between cores and
    /// take the least hit of all ranges from 0 on to get the same signature. One permutation for
    /// each candidate tried, and one more for each call.
    pub fn grind_range(&self, m: &[u8; MSG_BYTES], from: u64, count: u64) -> Option<u64> {
        self.search(m, from, count).map(|(i, _, _)| i)
    }

    /// [`Key::grind_range`], with the randomizer found and its digest. R_0 is the first 20 bytes
    /// of keccak256(prf ‖ P ‖ frame ‖ m) as a number, big endian, and candidate i is R_0 + i
    /// modulo 2^160.
    fn search(&self, m: &[u8; MSG_BYTES], from: u64, count: u64) -> Option<(u64, Node, [u8; 32])> {
        let mut h = Keccak256::new();
        h.update(&self.prf).update(&self.plan.p).update(FRAME).update(m);
        let mut block = digest_input(&add(&trunc(h.finalize()), from), &self.plan.p, &self.root, m);
        let kept = 1u32 << self.plan.profile.b();
        for i in from..from.saturating_add(count).min(ATTEMPTS) {
            let d = keccak256(&block);
            if top_leaf(&d) < kept {
                let mut r = [0u8; NB];
                r.copy_from_slice(&block[..NB]);
                return Some((i, r, d));
            }
            increment(&mut block[..NB]);
        }
        None
    }

    /// The randomizer of candidate `i` and its digest. Refused if its top leaf is not a kept one:
    /// this key has no signature there. Two permutations.
    fn candidate(&self, m: &[u8; MSG_BYTES], i: u64) -> Result<(Node, [u8; 32]), Error> {
        match self.search(m, i, 1) {
            Some((_, r, d)) => Ok((r, d)),
            None => Err(Error::Invalid("this randomizer candidate's top leaf is not a kept one")),
        }
    }

    /// FORS trees `trees` (a range of 0..17) of the signature of `m` at candidate `i` (from
    /// [`Key::grind_range`]): for each tree, [`FORS_PART`] bytes (its opened secret, its path, its
    /// root). Split the trees between cores and join the parts in order for [`Key::finish`]. 2,198
    /// permutations for each tree, and two for each call.
    ///
    /// The opened secrets belong in the signature of `m` at the least candidate that hits, and
    /// nowhere else: do not give out a part of another candidate.
    pub fn fors_part(&self, m: &[u8; MSG_BYTES], i: u64, trees: Range<usize>) -> Result<Vec<u8>, Error> {
        if trees.start > trees.end || trees.end > K {
            return Err(Error::Invalid("FORS trees are 0 to 16"));
        }
        let (index, indices) = split(&self.candidate(m, i)?.1);
        let (bottom, leaf) = position(index, 0);
        let mut out = Vec::with_capacity(FORS_PART * trees.len());
        for c in trees {
            let root = self.fors_tree(bottom.index, leaf, c as u32, indices[c] as u32, &mut out);
            out.extend_from_slice(&root);
        }
        Ok(out)
    }

    /// How many one-time keys a signature computes: the 32 of its bottom tree, the 32 of its
    /// middle tree, and the 2^c under the kept node above its top leaf. 66 at
    /// [`DEFAULT_KEPT_LEVEL`].
    pub fn leaves_per_signature(&self) -> usize {
        2 * LOWER_LEAVES + (1 << self.plan.level)
    }

    /// One-time public keys `leaves` (a range of 0..[`Key::leaves_per_signature`]) that the
    /// signature of `m` at candidate `i` computes, in the order named there. Split them between
    /// cores and join the parts in order for [`Key::finish`]. 613 permutations for each, and two
    /// for each call. They do not depend on the FORS trees.
    pub fn leaves_part(&self, m: &[u8; MSG_BYTES], i: u64, leaves: Range<usize>) -> Result<Vec<Node>, Error> {
        if leaves.start > leaves.end || leaves.end > self.leaves_per_signature() {
            return Err(Error::Invalid("a signature computes 64 + 2^c one-time keys"));
        }
        let (index, _) = split(&self.candidate(m, i)?.1);
        let mut out = Vec::with_capacity(leaves.len());
        for j in leaves {
            let layer = (j / LOWER_LEAVES).min(2);
            let local = (j - layer * LOWER_LEAVES) as u32;
            let (tree, leaf) = position(index, layer);
            // a lower tree from its first leaf, the top one from the first under the kept node
            let first = if layer == 2 { leaf >> self.plan.level << self.plan.level } else { 0 };
            out.push(wots_pk(&self.plan.p, &self.seed, tree, first + local));
        }
        Ok(out)
    }

    /// The signature of `m` at candidate `i`, from the FORS parts of all 17 trees in order and all
    /// one-time keys of [`Key::leaves_part`] in order. With the least candidate that hits, it is
    /// byte for byte the signature [`Key::sign`] makes. About 7,270 permutations, of which the
    /// three WOTS+C signatures take 7,194 on average: each is a counter search of 2,017 tries and
    /// 381 for the secrets and the chains.
    ///
    /// Pass only what [`Key::fors_part`] and [`Key::leaves_part`] of this key returned for the same
    /// `m` and `i`. The result is not checked here, and [`verify`] does not find every wrong part:
    /// a one-time key of a lower tree that is wrong, other than the signing one, or a FORS path
    /// with a root that fits it, still gives a signature that verifies. It is not the one of
    /// [`Key::sign`], and in it a one-time key signs another value than it does there, which
    /// weakens the key. A later candidate that hits gives a second signature of `m` too.
    ///
    /// An error if a part has a wrong length, if candidate `i` does not hit, if a counter search
    /// ends without a result, or if the one-time keys of the top tree do not hash to the kept node
    /// above them.
    pub fn finish(&self, m: &[u8; MSG_BYTES], i: u64, fors: &[u8], mut leaves: Vec<Node>) -> Result<Vec<u8>, Error> {
        if fors.len() != FORS_PART * K {
            return Err(Error::Invalid("the FORS parts of all 17 trees are needed"));
        }
        if leaves.len() != self.leaves_per_signature() {
            return Err(Error::Invalid("all the one-time keys that a signature computes are needed"));
        }
        let p = &self.plan.p;
        let (r, d) = self.candidate(m, i)?;
        let (index, _) = split(&d);
        let mut out = Vec::with_capacity(SIG_BYTES);
        out.extend_from_slice(&r);
        let (bottom, leaf) = position(index, 0);
        let mut roots = Keccak256::new();
        roots.update(p).update(&adrs(0, bottom.index, FORS_ROOTS, leaf, 0, 0));
        for part in fors.chunks_exact(FORS_PART) {
            out.extend_from_slice(&part[..FORS_SIG]);
            roots.update(&part[FORS_SIG..]);
        }
        // what a layer's one-time key signs: the FORS key, then the root of the tree below
        let mut signed = trunc(roots.finalize());
        let (lower, top) = leaves.split_at_mut(2 * LOWER_LEAVES);
        for (layer, nodes) in lower.chunks_exact_mut(LOWER_LEAVES).enumerate() {
            let (tree, leaf) = position(index, layer);
            self.wots_sign(tree, leaf, &signed, &mut out)?;
            signed = join(p, tree, LAYERS[layer], 0, nodes, Some((leaf as usize, &mut out)));
        }
        let (_, leaf) = position(index, 2);
        self.wots_sign(TOP, leaf, &signed, &mut out)?;
        // levels 0 .. c of the top tree: from the one-time keys under the kept node above this leaf
        let (b, level) = (self.plan.profile.b(), self.plan.level);
        let g = leaf >> level;
        let local = (leaf & ((1 << level) - 1)) as usize;
        if join(p, TOP, level, g, top, Some((local, &mut out))) != self.tree[g as usize] {
            return Err(Error::SelfCheck("a kept node of the stateless key"));
        }
        let n = b - level;
        for z in level..b {
            out.extend_from_slice(&self.tree[level_offset(n, z - level) + ((leaf >> z) ^ 1) as usize]);
        }
        for s in &self.surrogates {
            out.extend_from_slice(s);
        }
        debug_assert_eq!(out.len(), SIG_BYTES);
        Ok(out)
    }

    /// FORS tree `c` of the instance at `leaf` of the bottom tree `tree`, which opens its secret
    /// `s`: appends the secret and its 10 path nodes to `out`, and returns the root. The 1,024
    /// secrets are one SHAKE256 call, read as they are used; the tree is hashed with a stack of
    /// one node per height.
    fn fors_tree(&self, tree: u64, leaf: u32, c: u32, s: u32, out: &mut Vec<u8>) -> Node {
        let p = &self.plan.p;
        let mut sk = secrets(p, &adrs(0, tree, FORS_PRF, leaf, 0, c << A), &self.seed);
        let mut b = [0u8; X_AT + 2 * NB];
        b[..NB].copy_from_slice(p);
        b[ADRS_AT..X_AT].copy_from_slice(&adrs(0, tree, FORS_TREE, leaf, 0, 0));
        let mut x = [0u8; NB];
        let mut opened = [0u8; NB];
        let mut left = [[0u8; NB]; A as usize];
        let mut path = [[0u8; NB]; A as usize];
        let mut root = [0u8; NB];
        for j in 0..1u32 << A {
            sk.read(&mut x);
            if j == s {
                opened = x;
            }
            b[WORD2_AT..WORD3_AT].fill(0);
            b[WORD3_AT..X_AT].copy_from_slice(&((c << A) + j).to_be_bytes());
            b[X_AT..X_AT + NB].copy_from_slice(&x);
            // v is node i at height z: first leaf j, then each parent that this leaf completes
            let mut v = trunc(keccak256(&b[..X_AT + NB]));
            let (mut z, mut i) = (0u32, j);
            while z < A {
                if i == (s >> z) ^ 1 {
                    path[z as usize] = v;
                }
                if i & 1 == 0 {
                    left[z as usize] = v;
                    break;
                }
                (z, i) = (z + 1, i >> 1);
                b[WORD2_AT..WORD3_AT].copy_from_slice(&z.to_be_bytes());
                b[WORD3_AT..X_AT].copy_from_slice(&((c << (A - z)) + i).to_be_bytes());
                b[X_AT..X_AT + NB].copy_from_slice(&left[z as usize - 1]);
                b[X_AT + NB..].copy_from_slice(&v);
                v = trunc(keccak256(&b));
            }
            if z == A {
                // the last leaf completes the root
                root = v;
            }
        }
        out.extend_from_slice(&opened);
        out.extend_from_slice(path.as_flattened());
        root
    }

    /// The WOTS+C signature of `signed` by the one-time key at `leaf` of `tree`: the counter, then
    /// each chain walked as many steps as its digit.
    fn wots_sign(&self, tree: Tree, leaf: u32, signed: &Node, out: &mut Vec<u8>) -> Result<(), Error> {
        let p = &self.plan.p;
        let (c, x) = counter(p, tree, leaf, signed)
            .ok_or(Error::Invalid("no WOTS+C counter in 2^32 tries gives the target sum"))?;
        out.extend_from_slice(&c.to_be_bytes());
        let mut sk = secrets(p, &adrs(tree.layer, tree.index, WOTS_PRF, leaf, 0, 0), &self.seed);
        let mut start = [0u8; NB];
        for i in 0..V {
            sk.read(&mut start);
            out.extend_from_slice(&chain(p, tree, leaf, i as u32, &start, 0, digit(&x, i)));
        }
        Ok(())
    }
}

/// The input of the message digest: R ‖ P ‖ root ‖ frame ‖ m, 120 bytes.
fn digest_input(r: &[u8], p: &[u8], root: &[u8], m: &[u8]) -> [u8; 4 * NB + MSG_BYTES] {
    let mut b = [0u8; 4 * NB + MSG_BYTES];
    b[..NB].copy_from_slice(r);
    b[NB..2 * NB].copy_from_slice(p);
    b[2 * NB..3 * NB].copy_from_slice(root);
    b[3 * NB..4 * NB].copy_from_slice(FRAME);
    b[4 * NB..].copy_from_slice(m);
    b
}

/// What a message digest selects: the leaf of the hypertree (30 bits, the bottom layer lowest)
/// from bytes 22..27, and the 17 FORS indices, 10 bits each, from the first 22 bytes, most
/// significant first.
fn split(d: &[u8; 32]) -> (u32, [u16; K]) {
    let index = (u32::from_be_bytes([d[22], d[23], d[24], d[25]]) & 0x1FF_FFFF) << 5 | (d[26] & 31) as u32;
    let indices = core::array::from_fn(|c| {
        let bit = A as usize * c;
        let two = u16::from_be_bytes([d[bit / 8], d[bit / 8 + 1]]);
        (two >> (6 - bit % 8)) & 0x3FF
    });
    (index, indices)
}

/// The leaf of the top tree that a message digest selects: 20 bits.
#[inline(always)]
fn top_leaf(d: &[u8; 32]) -> u32 {
    (u32::from_be_bytes([d[22], d[23], d[24], d[25]]) & 0x1FF_FFFF) >> 5
}

/// The tree and the leaf of hypertree leaf `index` at `layer`.
fn position(index: u32, layer: usize) -> (Tree, u32) {
    let e = index >> LAYERS[..layer].iter().sum::<u32>();
    (Tree { layer: layer as u8, index: (e >> LAYERS[layer]) as u64 }, e & ((1 << LAYERS[layer]) - 1))
}

/// r + i modulo 2^160, r a number of 20 bytes, big endian.
fn add(r: &Node, i: u64) -> Node {
    let mut out = *r;
    let mut carry = i;
    for byte in out.iter_mut().rev() {
        let sum = *byte as u64 + (carry & 0xFF);
        *byte = sum as u8;
        carry = (carry >> 8) + (sum >> 8);
    }
    out
}

/// r + 1 modulo 2^(8 len), r a number, big endian.
#[inline(always)]
fn increment(r: &mut [u8]) {
    for byte in r.iter_mut().rev() {
        *byte = byte.wrapping_add(1);
        if *byte != 0 {
            return;
        }
    }
}

/// Digit `i` of 40: 4 bits, most significant first.
#[inline(always)]
fn digit(x: &Node, i: usize) -> u32 {
    ((x[i / 2] >> (4 * (1 - i % 2))) & 15) as u32
}

fn digit_sum(x: &Node) -> u32 {
    x.iter().map(|&b| (b >> 4) as u32 + (b & 15) as u32).sum()
}

/// The input of the WOTS+C encoding at `leaf` of `tree`: P ‖ address(ENCODING) ‖ signed ‖ counter,
/// 66 bytes, with a counter of zero.
fn encoding_input(p: &Node, tree: Tree, leaf: u32, signed: &Node) -> [u8; X_AT + NB + 4] {
    let mut b = [0u8; X_AT + NB + 4];
    b[..NB].copy_from_slice(p);
    b[ADRS_AT..X_AT].copy_from_slice(&adrs(tree.layer, tree.index, ENCODING, leaf, 0, 0));
    b[X_AT..X_AT + NB].copy_from_slice(signed);
    b
}

/// WOTS+C: the least counter whose 40 digits have sum 375, with the 20 bytes that hold them. One
/// permutation for each try.
fn counter(p: &Node, tree: Tree, leaf: u32, signed: &Node) -> Option<(u32, Node)> {
    let mut b = encoding_input(p, tree, leaf, signed);
    for c in 0..=u32::MAX {
        b[X_AT + NB..].copy_from_slice(&c.to_be_bytes());
        let x = trunc(keccak256(&b));
        if digit_sum(&x) == TARGET {
            return Some((c, x));
        }
    }
    None
}

/// What the randomizer `r` selects for message `m` under the public key `pk`: the leaf of the
/// hypertree (30 bits, the bottom layer lowest) and the 17 FORS indices.
pub fn digest(r: &Node, pk: &[u8; PK_BYTES], m: &[u8; MSG_BYTES]) -> (u32, [u16; K]) {
    split(&keccak256(&digest_input(r, &pk[..NB], &pk[NB..], m)))
}

/// Whether `sig` is a signature of the message `m` under the public key `pk` = P ‖ root, as the
/// reference's `verify` and upstream's on-chain verifier decide it: false for a key, a message or
/// a signature of another length.
pub fn verify(pk: &[u8], m: &[u8], sig: &[u8]) -> bool {
    if pk.len() != PK_BYTES || m.len() != MSG_BYTES || sig.len() != SIG_BYTES {
        return false;
    }
    let mut p = [0u8; NB];
    p.copy_from_slice(&pk[..NB]);
    let (index, indices) = split(&keccak256(&digest_input(&sig[..NB], &p, &pk[NB..], m)));
    let (bottom, leaf) = position(index, 0);
    let mut roots = Keccak256::new();
    roots.update(&p).update(&adrs(0, bottom.index, FORS_ROOTS, leaf, 0, 0));
    let mut b = [0u8; X_AT + 2 * NB];
    b[..NB].copy_from_slice(&p);
    let mut at = NB;
    for (c, &s) in indices.iter().enumerate() {
        let (c, s) = (c as u32, s as u32);
        b[ADRS_AT..X_AT].copy_from_slice(&adrs(0, bottom.index, FORS_TREE, leaf, 0, (c << A) + s));
        b[X_AT..X_AT + NB].copy_from_slice(&sig[at..at + NB]);
        let mut v = trunc(keccak256(&b[..X_AT + NB]));
        at += NB;
        for z in 1..=A {
            b[WORD2_AT..WORD3_AT].copy_from_slice(&z.to_be_bytes());
            b[WORD3_AT..X_AT].copy_from_slice(&((c << (A - z)) + (s >> z)).to_be_bytes());
            let (mine, sibling) = if (s >> (z - 1)) & 1 == 0 { (X_AT, X_AT + NB) } else { (X_AT + NB, X_AT) };
            b[mine..mine + NB].copy_from_slice(&v);
            b[sibling..sibling + NB].copy_from_slice(&sig[at..at + NB]);
            v = trunc(keccak256(&b));
            at += NB;
        }
        roots.update(&v);
    }
    let mut signed = trunc(roots.finalize());
    for (layer, &height) in LAYERS.iter().enumerate() {
        let (tree, leaf) = position(index, layer);
        let mut e = encoding_input(&p, tree, leaf, &signed);
        e[X_AT + NB..].copy_from_slice(&sig[at..at + 4]);
        let x = trunc(keccak256(&e));
        if digit_sum(&x) != TARGET {
            return false;
        }
        at += 4;
        let mut h = Keccak256::new();
        h.update(&p).update(&adrs(tree.layer, tree.index, WOTS_PK, leaf, 0, 0));
        for i in 0..V {
            h.update(&chain(&p, tree, leaf, i as u32, &sig[at..at + NB], digit(&x, i), W - 1));
            at += NB;
        }
        let mut v = trunc(h.finalize());
        for z in 1..=height {
            let sibling = &sig[at..at + NB];
            v = if (leaf >> (z - 1)) & 1 == 0 {
                tree_node(&p, tree, z, leaf >> z, &v, sibling)
            } else {
                tree_node(&p, tree, z, leaf >> z, sibling, &v)
            };
            at += NB;
        }
        signed = v;
    }
    debug_assert_eq!(at, SIG_BYTES);
    signed[..] == pk[NB..]
}

/// The WOTS+C counters of a signature's three layers, the bottom layer first, for showing or
/// checking.
pub fn signature_counters(sig: &[u8]) -> Option<[u32; 3]> {
    if sig.len() != SIG_BYTES {
        return None;
    }
    let mut at = LAYERS_AT;
    Some(LAYERS.map(|height| {
        let c = u32::from_be_bytes([sig[at], sig[at + 1], sig[at + 2], sig[at + 3]]);
        at += WOTS_SIG + height as usize * NB;
        c
    }))
}

// The member's form (contracts/src/flat/LeanSphincs160Profile.sol, the experimental adapter for
// upstream's verifier).

/// The key material a member stores for a key of this type: keccak256(P ‖ root).
pub fn key_material(pk: &[u8; PK_BYTES]) -> [u8; 32] {
    keccak256(pk)
}

/// The words of a key's check code.
pub const CHECK_WORDS: usize = 8;

/// A key's check code: eight words of BIP-39's English list, 11 bits each from the first bit of
/// keccak256("winterlock.key-check.v1" ‖ key material) on. Two devices show it for the same key, and
/// a person compares the words before the key is allowed. It takes the 32 bytes that a member stores
/// ([`key_material`]), so a device that sees only those can show it too.
///
/// 88 bits, because keys of this type are cheap to vary: the last sibling of the top tree is any
/// 20 bytes to a verifier, so another key costs about three hashes a try. The code is no secret and
/// no recovery phrase.
pub fn check_code(material: &[u8; 32]) -> [&'static str; CHECK_WORDS] {
    let h = keccak256_parts(&[b"winterlock.key-check.v1", material]);
    core::array::from_fn(|i| crate::phrase::wordlist()[crate::phrase::bits11(&h, i)])
}

/// The 40-byte message that stands for a 32-byte digest: the digest, then eight zero bytes.
pub fn message(digest: &[u8; 32]) -> [u8; MSG_BYTES] {
    let mut m = [0u8; MSG_BYTES];
    m[..32].copy_from_slice(digest);
    m
}

/// A member's proof from a public key and a signature: P ‖ root ‖ signature, 6,812 bytes.
pub fn proof(pk: &[u8; PK_BYTES], sig: &[u8]) -> Result<Vec<u8>, Error> {
    if sig.len() != SIG_BYTES {
        return Err(Error::Invalid("a leanSPHINCS:160-v1 signature has 6,772 bytes"));
    }
    let mut out = Vec::with_capacity(PROOF_BYTES);
    out.extend_from_slice(pk);
    out.extend_from_slice(sig);
    Ok(out)
}

/// What the adapter checks for a member: the proof has 6,812 bytes, its public key hashes to the
/// key material, and its signature is one of digest ‖ 0^8 under that key.
pub fn verify_proof(key_material: &[u8; 32], digest: &[u8; 32], proof: &[u8]) -> bool {
    proof.len() == PROOF_BYTES
        && keccak256(&proof[..PK_BYTES]) == *key_material
        && verify(&proof[..PK_BYTES], &message(digest), &proof[PK_BYTES..])
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(target_arch = "wasm32")]
    use wasm_bindgen_test::wasm_bindgen_test as test;

    fn shake(data: &[u8], n: usize) -> Vec<u8> {
        let mut out = vec![0u8; n];
        Shake256::new(&[data]).read(&mut out);
        out
    }

    /// SHAKE256 against known answers: the empty input (FIPS 202), and for inputs around one
    /// block the keccak256 of 300 bytes of output, as Python's hashlib gives them. Any split of
    /// the input and of the output gives the same bytes.
    #[test]
    fn shake256_known_answers() {
        assert_eq!(
            crate::hex::encode0x(&shake(b"", 32)),
            "0x46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
        );
        let data: [u8; 300] = core::array::from_fn(|i| (i % 251) as u8);
        for (len, want) in [
            (74, "0x994a7210f09e43fed5abde6f7392e52fa051ecafefcc77324410367f12a8da3a"),
            (135, "0x6c322144756ca830902e728d4d4f3b9fdc46f829ee059bb7d2592ebe8201ae34"),
            (136, "0x8696ad91490456d8e4cd0ae3045793def4df998d292ef56aacf079b85fdd9a62"),
            (137, "0xfd3806c076e57f23b8e2ed28f6a151477ddd93828f2bd62f7cda979c2b72fe7c"),
            (300, "0xb54dfdbc1e1716719192ae5b644afe6ff0ac98c2d45e2349a04d68c2f961770a"),
        ] {
            let out = shake(&data[..len], 300);
            assert_eq!(crate::hex::encode0x(&keccak256(&out)), want, "input of {len} bytes");
            let mut s = Shake256::new(&[&data[..len / 3], &data[len / 3..len]]);
            let mut pieces = vec![0u8; 300];
            let (a, rest) = pieces.split_at_mut(1);
            let (b, c) = rest.split_at_mut(136);
            s.read(a);
            s.read(b);
            s.read(c);
            assert_eq!(pieces, out, "input of {len} bytes, in pieces");
        }
    }

    #[test]
    fn randomizer_arithmetic_wraps() {
        let mut r = [0xFFu8; NB];
        assert_eq!(add(&r, 0), r);
        assert_eq!(add(&r, 1), [0u8; NB]);
        assert_eq!(add(&r, 0x1_0000_0001)[NB - 5..], [1, 0, 0, 0, 0]);
        increment(&mut r);
        assert_eq!(r, [0u8; NB]);
        let mut n = [0u8; NB];
        n[NB - 1] = 0xFF;
        n[NB - 2] = 0xFF;
        let mut by_one = n;
        increment(&mut by_one);
        assert_eq!(by_one, add(&n, 1));
        assert_eq!(by_one[NB - 3..], [1, 0, 0]);
        assert_eq!(add(&n, u64::MAX)[NB - 9..], [1, 0, 0, 0, 0, 0, 0, 0xFF, 0xFE]);
    }

    /// The search over two cores: the least hit, as on one core, in any order of the halves. No
    /// result at the end of the candidates, and none if a half did not run in any one round, also
    /// when the other half has a hit. A search needs P, the root and the randomizer's secret only,
    /// so the kept nodes are made up here.
    #[test]
    fn search_over_two_cores() {
        let key = Key::from_nodes(&[3; 32], Profile::Standard, 10, vec![[5; NB]]).unwrap();
        let (mut by_first, mut by_second) = (0, 0);
        for t in 0..24u8 {
            let m = message(&[t; 32]);
            let least = key.grind_range(&m, 0, ATTEMPTS).unwrap();
            if (least / GRIND_CHUNK) % 2 == 0 { by_first += 1 } else { by_second += 1 }
            let mut rounds = 0;
            let found = key.grind_spread(&m, ATTEMPTS, &mut |here, there| {
                rounds += 1;
                here();
                there();
            });
            assert_eq!((found, rounds), (Ok(least), least / (2 * GRIND_CHUNK) + 1));
            let mut reversed = |here: &mut (dyn FnMut() + Send), there: &mut (dyn FnMut() + Send)| {
                there();
                here();
            };
            assert_eq!(key.grind_spread(&m, ATTEMPTS, &mut reversed), Ok(least));
            // the candidates end just after the hit, just before it, and at once
            assert_eq!(key.grind_spread(&m, least + 1, &mut reversed), Ok(least));
            assert_eq!(key.grind_spread(&m, least, &mut reversed), Err(NO_RANDOMIZER));
            assert_eq!(key.grind_spread(&m, 0, &mut reversed), Err(NO_RANDOMIZER));
            for bad in 0..rounds {
                for first in [true, false] {
                    let mut round = 0;
                    let found = key.grind_spread(&m, ATTEMPTS, &mut |here, there| {
                        if round != bad || first {
                            here();
                        }
                        if round != bad || !first {
                            there();
                        }
                        round += 1;
                    });
                    assert_eq!(found, Err(HALF_RUN), "round {bad} of {rounds}");
                }
            }
        }
        assert!(by_first > 0 && by_second > 0, "hits in both halves");
    }

    /// The parts of a digest, with every bit of the index and of the FORS indices set in turn.
    #[test]
    fn digest_split() {
        let mut d = [0u8; 32];
        assert_eq!(split(&d), (0, [0; K]));
        d[..22].fill(0xFF);
        assert_eq!(split(&d), (0, [0x3FF; K]));
        d = [0u8; 32];
        d[1] = 0x40; // bit 9 from the top: the lowest bit of FORS index 0
        d[21] = 0x40; // bit 169: the lowest bit of FORS index 16
        d[21] |= 0x3F; // the six bits after the indices are not read
        let (index, indices) = split(&d);
        assert_eq!((index, indices[0], indices[16], indices[1]), (0, 1, 1, 0));
        d = [0u8; 32];
        d[22] = 0xFE; // the seven bits above the index are not read
        d[26] = 0xE0; // nor are the three high bits of this byte
        d[27..].fill(0xFF);
        assert_eq!(split(&d).0, 0);
        d[22] = 0x01;
        assert_eq!((split(&d).0, top_leaf(&d)), (1 << 29, 1 << 19));
        d[22] = 0;
        d[25] = 0x20;
        assert_eq!((split(&d).0, top_leaf(&d)), (1 << 10, 1));
        d[25] = 0x1F;
        d[26] = 0x1F;
        assert_eq!((split(&d).0, top_leaf(&d)), (0x3FF, 0));
        let (tree, leaf) = position(0x2AAA_AAAA, 0);
        assert_eq!((tree.layer, tree.index, leaf), (0, 0x155_5555, 0x0A));
        let (tree, leaf) = position(0x2AAA_AAAA, 1);
        assert_eq!((tree.layer, tree.index, leaf), (1, 0xA_AAAA, 0x15));
        let (tree, leaf) = position(0x2AAA_AAAA, 2);
        assert_eq!((tree.layer, tree.index, leaf), (2, 0, 0xA_AAAA));
    }
}
