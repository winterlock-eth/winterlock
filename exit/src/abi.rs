//! The ABI encoding this tool needs: the calls it makes to a Safe and to a member, and what they
//! answer. Every value is a 32-byte word or a byte string, so this is written out by hand.

use winterlock_core::U256;
use winterlock_core::abi::{word_address, word_u64};
use winterlock_core::keccak::keccak256;
use winterlock_core::safe::SafeTx;

pub type Address = [u8; 20];
pub type Word = [u8; 32];

/// Safe keeps its owners in a linked list that starts and ends at this address.
pub const SENTINEL: Address = {
    let mut a = [0u8; 20];
    a[19] = 1;
    a
};

/// The first four bytes of a call: keccak256 of the function's signature.
pub fn selector(signature: &str) -> [u8; 4] {
    keccak256(signature.as_bytes())[..4].try_into().unwrap()
}

pub fn word_u128(v: u128) -> Word {
    U256::from_u128(v).0
}

/// A call's data: the selector, then the words.
fn call(signature: &str, words: &[Word]) -> Vec<u8> {
    [&selector(signature)[..], words.as_flattened()].concat()
}

/// A byte string in the tail of an encoding: its length, then the bytes, padded to whole words.
fn tail(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&word_u64(bytes.len() as u64));
    out.extend_from_slice(bytes);
    out.resize(out.len() + (32 - bytes.len() % 32) % 32, 0);
}

/// The bytes a byte string takes in a tail.
fn tail_len(bytes: &[u8]) -> u64 {
    32 + (bytes.len() as u64).div_ceil(32) * 32
}

// --- a member's rows ---

/// A key as a member's row holds it (FlatOwner.Key).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Key {
    pub profile: Word,
    pub material: Word,
    pub scope: Address,
    pub start: u64,
    pub height: u8,
    pub rights: u8,
}

impl Key {
    pub fn words(&self) -> [Word; 6] {
        [
            self.profile,
            self.material,
            word_address(&self.scope),
            word_u64(self.start),
            word_u64(self.height.into()),
            word_u64(self.rights.into()),
        ]
    }
}

/// A row as `rowAt` gives it (FlatOwner.Row). A row without a live key is all zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Row {
    pub key: Key,
    pub stamp: Word,
    pub era: u64,
    pub epoch: u64,
}

impl Row {
    pub fn is_empty(&self) -> bool {
        self.stamp == [0; 32]
    }
}

/// A group's head (FlatOwner.Head): what an edit of a row in the group signs over.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Head {
    pub digest: Word,
    pub epoch: u64,
    pub writes: u64,
}

// --- calls to a Safe ---

pub fn get_owners() -> Vec<u8> {
    call("getOwners()", &[])
}

pub fn get_threshold() -> Vec<u8> {
    call("getThreshold()", &[])
}

pub fn nonce() -> Vec<u8> {
    call("nonce()", &[])
}

pub fn version() -> Vec<u8> {
    call("VERSION()", &[])
}

pub fn add_owner(owner: &Address, threshold: u64) -> Vec<u8> {
    call("addOwnerWithThreshold(address,uint256)", &[word_address(owner), word_u64(threshold)])
}

pub fn remove_owner(prev: &Address, owner: &Address, threshold: u64) -> Vec<u8> {
    call("removeOwner(address,address,uint256)", &[word_address(prev), word_address(owner), word_u64(threshold)])
}

pub fn swap_owner(prev: &Address, old: &Address, new: &Address) -> Vec<u8> {
    call("swapOwner(address,address,address)", &[word_address(prev), word_address(old), word_address(new)])
}

/// The nine words that `execTransaction` and `getTransactionHash` share, with the place of the
/// data in the second one's stead.
fn safe_tx_head(tx: &SafeTx) -> [Word; 9] {
    [
        word_address(&tx.to),
        tx.value.0,
        word_u64(10 * 32),
        word_u64(tx.operation as u64),
        tx.safe_tx_gas.0,
        tx.base_gas.0,
        tx.gas_price.0,
        word_address(&tx.gas_token),
        word_address(&tx.refund_receiver),
    ]
}

/// `execTransaction` with these signatures: the call that a sender makes to the Safe.
pub fn exec_transaction(tx: &SafeTx, signatures: &[u8]) -> Vec<u8> {
    let mut out = call(
        "execTransaction(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,bytes)",
        &safe_tx_head(tx),
    );
    out.extend_from_slice(&word_u64(10 * 32 + tail_len(&tx.data)));
    tail(&mut out, &tx.data);
    tail(&mut out, signatures);
    out
}

/// `getTransactionHash`: the Safe's own hash of the transaction, to compare with the core's.
pub fn get_transaction_hash(tx: &SafeTx) -> Vec<u8> {
    let mut out = call(
        "getTransactionHash(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,uint256)",
        &safe_tx_head(tx),
    );
    out.extend_from_slice(&tx.nonce.0);
    tail(&mut out, &tx.data);
    out
}

// --- calls to a member ---

pub fn plan_hash() -> Vec<u8> {
    call("planHash()", &[])
}

pub fn era() -> Vec<u8> {
    call("era()", &[])
}

pub fn row_count() -> Vec<u8> {
    call("rowCount()", &[])
}

pub fn row_at(row: u128) -> Vec<u8> {
    call("rowAt(uint128)", &[word_u128(row)])
}

pub fn head(group: u64) -> Vec<u8> {
    call("head(uint64)", &[word_u64(group)])
}

pub fn active(profile: &Word) -> Vec<u8> {
    call("active(bytes32)", &[*profile])
}

const KEY: &str = "(bytes32,bytes32,address,uint64,uint8,uint8)";

/// `editDigest`: the member's own digest of a grant, or of the key's possession of it.
pub fn edit_digest(signer: u128, target: u128, next: &Key, possession: bool, deadline: u64) -> Vec<u8> {
    let mut words = vec![word_u128(signer), word_u128(target)];
    words.extend_from_slice(&next.words());
    words.extend_from_slice(&[word_u64(possession.into()), word_u64(deadline)]);
    call(&format!("editDigest(uint128,uint128,{KEY},bool,uint64)"), &words)
}

/// `approvalDigest` of a transaction's vote: the member's own digest of what a payment key signs.
pub fn approval_digest(row: u128, safe: &Address, safe_tx_hash: &Word, nonce: &U256) -> Vec<u8> {
    call(
        "approvalDigest((uint128,address,bytes32,bool,uint256,uint8))",
        &[word_u128(row), word_address(safe), *safe_tx_hash, word_u64(0), nonce.0, word_u64(0)],
    )
}

/// `edit`: the key `next` at the row `target`, with the grant of the key at the row `signer` and
/// the new key's own signature of the same statement. Anyone can send it until the deadline.
pub fn edit(signer: u128, target: u128, next: &Key, deadline: u64, grant: &[u8], possession: &[u8], survivor: u128) -> Vec<u8> {
    // Eleven words come first: the two rows, the key's six, the places of the grant and of the
    // possession, and the survivor.
    const FIRST: u64 = 11 * 32;
    // A grant is a deadline, the place of its proof, and the proof.
    let grant_len = 2 * 32 + tail_len(grant);
    let mut words = vec![word_u128(signer), word_u128(target)];
    words.extend_from_slice(&next.words());
    words.extend_from_slice(&[word_u64(FIRST), word_u64(FIRST + grant_len), word_u128(survivor)]);
    let mut out = call(&format!("edit(uint128,uint128,{KEY},(uint64,bytes),bytes,uint128)"), &words);
    out.extend_from_slice(&word_u64(deadline));
    out.extend_from_slice(&word_u64(2 * 32));
    tail(&mut out, grant);
    tail(&mut out, possession);
    out
}

/// The body that an edit and its possession sign: abi.encode(target, head, key, deadline).
pub fn edit_body(target: u128, head: &Head, next: &Key, deadline: u64) -> Vec<u8> {
    let mut words = vec![word_u128(target), head.digest, word_u64(head.epoch), word_u64(head.writes)];
    words.extend_from_slice(&next.words());
    words.push(word_u64(deadline));
    words.as_flattened().to_vec()
}

// --- answers ---

/// Why an answer can't be read: it is not what the contract at that address should return.
pub const UNEXPECTED: &str = "The network's answer is not what this contract should return.";

type Decoded<T> = Result<T, &'static str>;

/// An answer of exactly `N` words.
pub fn words<const N: usize>(answer: &[u8]) -> Decoded<[Word; N]> {
    let (words, rest) = answer.as_chunks::<32>();
    if !rest.is_empty() {
        return Err(UNEXPECTED);
    }
    words.try_into().map_err(|_| UNEXPECTED)
}

/// The last `N` bytes of a word whose other bytes are zero.
fn narrow<const N: usize>(word: &Word) -> Decoded<[u8; N]> {
    if word[..32 - N].iter().any(|&b| b != 0) {
        return Err(UNEXPECTED);
    }
    Ok(word[32 - N..].try_into().unwrap())
}

pub fn as_u64(word: &Word) -> Decoded<u64> {
    Ok(u64::from_be_bytes(narrow(word)?))
}

pub fn as_address(word: &Word) -> Decoded<Address> {
    narrow(word)
}

pub fn as_bool(word: &Word) -> Decoded<bool> {
    match as_u64(word)? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(UNEXPECTED),
    }
}

/// One word.
pub fn word(answer: &[u8]) -> Decoded<Word> {
    Ok(words::<1>(answer)?[0])
}

/// One word that is a number below 2^64.
pub fn uint(answer: &[u8]) -> Decoded<u64> {
    as_u64(&word(answer)?)
}

/// `rowAt`'s answer.
pub fn row(answer: &[u8]) -> Decoded<Row> {
    let [profile, material, scope, start, height, rights, stamp, era, epoch] = words(answer)?;
    Ok(Row {
        key: Key {
            profile,
            material,
            scope: as_address(&scope)?,
            start: as_u64(&start)?,
            height: narrow::<1>(&height)?[0],
            rights: narrow::<1>(&rights)?[0],
        },
        stamp,
        era: as_u64(&era)?,
        epoch: as_u64(&epoch)?,
    })
}

/// `head`'s answer.
pub fn group_head(answer: &[u8]) -> Decoded<Head> {
    let [digest, epoch, writes] = words(answer)?;
    Ok(Head { digest, epoch: as_u64(&epoch)?, writes: as_u64(&writes)? })
}

/// One byte string, as `VERSION()` returns its text: its place, its length, its bytes.
fn bytes(answer: &[u8]) -> Decoded<&[u8]> {
    let (words, rest) = answer.as_chunks::<32>();
    let [place, length, content @ ..] = words else { return Err(UNEXPECTED) };
    let length = as_u64(length)? as usize;
    if !rest.is_empty() || as_u64(place)? != 32 || content.len() != length.div_ceil(32) {
        return Err(UNEXPECTED);
    }
    Ok(&content.as_flattened()[..length])
}

/// `VERSION()`'s answer: a short text of printable ASCII.
pub fn text(answer: &[u8]) -> Decoded<String> {
    let text = bytes(answer)?;
    if text.len() > 32 || !text.iter().all(|b| b.is_ascii_graphic()) {
        return Err(UNEXPECTED);
    }
    Ok(String::from_utf8_lossy(text).into_owned())
}

/// `getOwners()`'s answer: the place of the list, its length, its addresses.
pub fn addresses(answer: &[u8]) -> Decoded<Vec<Address>> {
    let (words, rest) = answer.as_chunks::<32>();
    let [place, length, list @ ..] = words else { return Err(UNEXPECTED) };
    if !rest.is_empty() || as_u64(place)? != 32 || as_u64(length)? != list.len() as u64 {
        return Err(UNEXPECTED);
    }
    list.iter().map(as_address).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use winterlock_core::hex::{decode, encode, h20};

    const A: Address = h20("00000000000000000000000000000000000000a1");
    const B: Address = h20("00000000000000000000000000000000000000b2");
    const C: Address = h20("00000000000000000000000000000000000000c3");

    /// Safe's selectors, as its ABI lists them (safe-smart-account v1.4.1), and the member's.
    #[test]
    fn selectors() {
        for (signature, expected) in [
            ("getOwners()", "a0e67e2b"),
            ("getThreshold()", "e75235b8"),
            ("nonce()", "affed0e0"),
            ("VERSION()", "ffa1ad74"),
            ("addOwnerWithThreshold(address,uint256)", "0d582f13"),
            ("removeOwner(address,address,uint256)", "f8dc5dd9"),
            ("swapOwner(address,address,address)", "e318b52b"),
            ("execTransaction(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,bytes)", "6a761202"),
            ("getTransactionHash(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,uint256)", "d8d11f78"),
        ] {
            assert_eq!(encode(&selector(signature)), expected, "{signature}");
        }
    }

    #[test]
    fn the_three_owner_calls() {
        let pad = "000000000000000000000000";
        assert_eq!(
            encode(&add_owner(&A, 2)),
            format!("0d582f13{pad}{}{:064x}", encode(&A), 2),
        );
        assert_eq!(
            encode(&remove_owner(&SENTINEL, &B, 1)),
            format!("f8dc5dd9{pad}{}{pad}{}{:064x}", encode(&SENTINEL), encode(&B), 1),
        );
        assert_eq!(
            encode(&swap_owner(&A, &B, &C)),
            format!("e318b52b{pad}{}{pad}{}{pad}{}", encode(&A), encode(&B), encode(&C)),
        );
        assert_eq!(encode(&SENTINEL), "0000000000000000000000000000000000000001");
    }

    /// An `execTransaction` that Sepolia holds (the app's fixture): taken apart by hand and put
    /// together again, it is the same bytes.
    #[test]
    fn exec_transaction_as_sepolia_holds_one() {
        let fixture = decode(include_str!("../../app/test/fixtures/sepolia-exec-0x3cb420c5.hex").trim()).unwrap();
        assert_eq!(fixture[..4], [0x6a, 0x76, 0x12, 0x02]);
        let (w, rest) = fixture[4..].as_chunks::<32>();
        assert!(rest.is_empty());
        let at = |place: &Word| as_u64(place).unwrap() as usize / 32;
        let string = |place: &Word| {
            let length = as_u64(&w[at(place)]).unwrap() as usize;
            w[at(place) + 1..].as_flattened()[..length].to_vec()
        };
        let tx = SafeTx {
            to: as_address(&w[0]).unwrap(),
            value: U256(w[1]),
            data: string(&w[2]),
            operation: winterlock_core::safe::Operation::from_u8(w[3][31]).unwrap(),
            safe_tx_gas: U256(w[4]),
            base_gas: U256(w[5]),
            gas_price: U256(w[6]),
            gas_token: as_address(&w[7]).unwrap(),
            refund_receiver: as_address(&w[8]).unwrap(),
            nonce: U256::ZERO,
        };
        assert!(!tx.data.is_empty() && !tx.gas_price.is_zero());
        assert_eq!(exec_transaction(&tx, &string(&w[9])), fixture);
    }

    /// The calls of check/calldata.json, each with its calldata as Foundry's cast encodes it
    /// (check/calldata-fixtures.sh wrote the file, and check/test/calldata.test.ts compares it
    /// with viem's encoder and the app's ABIs). The tool's encoder gives the same bytes: every
    /// part at the next free place, lengths and contents padded to whole words, nothing after.
    #[test]
    fn calldata_as_cast_encodes_it() {
        let fixture: serde_json::Value = serde_json::from_str(include_str!("../check/calldata.json")).unwrap();
        let text = |v: &serde_json::Value| v.as_str().unwrap().to_string();
        let bytes = |v: &serde_json::Value| decode(&text(v)).unwrap();
        let address = |v: &serde_json::Value| -> Address { bytes(v).try_into().unwrap() };
        let number = |v: &serde_json::Value| U256::from_dec_str(&text(v)).unwrap();
        let small = |v: &serde_json::Value| u8::try_from(v.as_u64().unwrap()).unwrap();

        let calls = fixture["execTransaction"].as_array().unwrap();
        assert_eq!(calls.len(), 4);
        for call in calls {
            let tx = SafeTx {
                to: address(&call["to"]),
                value: number(&call["value"]),
                data: bytes(&call["data"]),
                operation: winterlock_core::safe::Operation::from_u8(small(&call["operation"])).unwrap(),
                safe_tx_gas: number(&call["safeTxGas"]),
                base_gas: number(&call["baseGas"]),
                gas_price: number(&call["gasPrice"]),
                gas_token: address(&call["gasToken"]),
                refund_receiver: address(&call["refundReceiver"]),
                nonce: U256::ZERO,
            };
            let made = exec_transaction(&tx, &bytes(&call["signatures"]));
            assert_eq!(winterlock_core::hex::encode0x(&made), text(&call["calldata"]), "{}", call["name"]);
        }

        let calls = fixture["edit"].as_array().unwrap();
        assert_eq!(calls.len(), 3);
        for call in calls {
            let row = |v: &serde_json::Value| text(v).parse::<u128>().unwrap();
            let key = Key {
                profile: bytes(&call["key"]["profile"]).try_into().unwrap(),
                material: bytes(&call["key"]["material"]).try_into().unwrap(),
                scope: address(&call["key"]["scope"]),
                start: call["key"]["start"].as_u64().unwrap(),
                height: small(&call["key"]["height"]),
                rights: small(&call["key"]["rights"]),
            };
            let deadline = text(&call["deadline"]).parse::<u64>().unwrap();
            let made = edit(row(&call["signer"]), row(&call["target"]), &key, deadline, &bytes(&call["proof"]), &bytes(&call["possession"]), row(&call["survivor"]));
            assert_eq!(winterlock_core::hex::encode0x(&made), text(&call["calldata"]), "{}", call["name"]);
        }
    }

    #[test]
    fn exec_transaction_without_data() {
        let tx = SafeTx { to: A, value: U256::from_u64(7), ..Default::default() };
        let out = exec_transaction(&tx, &[0xaa; 65]);
        let (w, rest) = out[4..].as_chunks::<32>();
        assert!(rest.is_empty());
        // the data at word 10 is empty, and the signatures follow it at once
        assert_eq!((as_u64(&w[2]).unwrap(), as_u64(&w[9]).unwrap()), (320, 352));
        assert_eq!((as_u64(&w[10]).unwrap(), as_u64(&w[11]).unwrap()), (0, 65));
        assert_eq!(w.len(), 12 + 3);
        assert_eq!(w[12..].as_flattened()[..65], [0xaa; 65]);
        assert_eq!(w[12..].as_flattened()[65..], [0; 31]);
    }

    #[test]
    fn the_hash_call_has_the_nonce_in_the_tenth_place() {
        let tx = SafeTx { to: A, data: vec![1, 2, 3], nonce: U256::from_u64(9), ..Default::default() };
        let out = get_transaction_hash(&tx);
        let (w, _) = out[4..].as_chunks::<32>();
        assert_eq!((as_u64(&w[2]).unwrap(), as_u64(&w[9]).unwrap(), as_u64(&w[10]).unwrap()), (320, 9, 3));
        assert_eq!(w[11][..3], [1, 2, 3]);
        assert_eq!(w.len(), 12);
    }

    fn key() -> Key {
        Key { profile: [0x11; 32], material: [0x22; 32], scope: A, start: 0, height: 0, rights: 8 }
    }

    /// An edit's parts are where the ABI puts them: each place is counted from the start of the
    /// arguments, and the proof's place from the start of the grant.
    #[test]
    fn edit_call() {
        let (grant, possession) = (vec![0x33; 70], vec![0x44; 33]);
        let out = edit(0, 3 << 64, &key(), 1_900_000_000, &grant, &possession, 0);
        assert_eq!(out[..4], selector("edit(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),(uint64,bytes),bytes,uint128)"));
        let (w, rest) = out[4..].as_chunks::<32>();
        assert!(rest.is_empty());
        assert_eq!((w[0], w[1]), (word_u128(0), word_u128(3 << 64)));
        assert_eq!(w[2..8], key().words());
        let (g, p) = (as_u64(&w[8]).unwrap() as usize / 32, as_u64(&w[9]).unwrap() as usize / 32);
        assert_eq!(w[10], word_u128(0));
        assert_eq!(g, 11);
        assert_eq!((as_u64(&w[g]).unwrap(), as_u64(&w[g + 1]).unwrap(), as_u64(&w[g + 2]).unwrap()), (1_900_000_000, 64, 70));
        assert_eq!(w[g + 3..].as_flattened()[..70], grant[..]);
        assert_eq!(p, g + 3 + 3);
        assert_eq!(as_u64(&w[p]).unwrap(), 33);
        assert_eq!(w[p + 1..].as_flattened()[..33], possession[..]);
        assert_eq!(w.len(), p + 1 + 2);
    }

    #[test]
    fn an_edits_body_is_eleven_words() {
        let head = Head { digest: [0x55; 32], epoch: 2, writes: 6 };
        let body = edit_body(3 << 64, &head, &key(), 77);
        let w: [Word; 11] = words(&body).unwrap();
        assert_eq!(w[0], word_u128(3 << 64));
        assert_eq!((w[1], as_u64(&w[2]).unwrap(), as_u64(&w[3]).unwrap()), ([0x55; 32], 2, 6));
        assert_eq!(w[4..10], key().words());
        assert_eq!(as_u64(&w[10]).unwrap(), 77);
    }

    #[test]
    fn answers() {
        let mut row_words = key().words().to_vec();
        row_words.extend_from_slice(&[[0x77; 32], word_u64(1), word_u64(4)]);
        let read = row(row_words.as_flattened()).unwrap();
        assert_eq!(read, Row { key: key(), stamp: [0x77; 32], era: 1, epoch: 4 });
        assert!(!read.is_empty() && row(&[0; 288]).unwrap().is_empty());
        // a word too few, a byte too many, a height that is no uint8
        assert!(row(&row_words.as_flattened()[32..]).is_err());
        assert!(row(&[row_words.as_flattened(), &[0]].concat()).is_err());
        row_words[4][30] = 1;
        assert!(row(row_words.as_flattened()).is_err());

        let head = [[0x55; 32], word_u64(2), word_u64(6)];
        assert_eq!(group_head(head.as_flattened()).unwrap(), Head { digest: [0x55; 32], epoch: 2, writes: 6 });

        let owners = [word_u64(32), word_u64(2), word_address(&A), word_address(&B)];
        assert_eq!(addresses(owners.as_flattened()).unwrap(), vec![A, B]);
        assert_eq!(addresses([word_u64(32), word_u64(0)].as_flattened()).unwrap(), Vec::<Address>::new());
        assert!(addresses([word_u64(32), word_u64(3), word_address(&A)].as_flattened()).is_err());
        assert!(addresses(&[]).is_err());

        let mut version = [word_u64(32), word_u64(5), [0; 32]];
        version[2][..5].copy_from_slice(b"1.4.1");
        assert_eq!(text(version.as_flattened()).unwrap(), "1.4.1");
        version[2][1] = b'\n';
        assert!(text(version.as_flattened()).is_err());

        assert_eq!(uint(&word_u64(5)).unwrap(), 5);
        assert!(uint(&[0xff; 32]).is_err() && uint(&[]).is_err());
        assert!(as_bool(&word_u64(1)).unwrap() && !as_bool(&word_u64(0)).unwrap() && as_bool(&word_u64(2)).is_err());
    }
}
