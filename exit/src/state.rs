//! What signing needs to know of a network: a Safe's owners, threshold and nonce, and of each
//! member its plan, its manager's row and the rows of the recovery words' payment keys. Read from
//! an endpoint at one block, or from the file that `read` wrote of it.

use serde_json::{Map, Value, json};
use winterlock_core::hex;
use winterlock_request::{NETWORKS, Profile, WORDS, member};

use crate::abi::{self, Address, Head, Key, Row, Word};
use crate::chain::{self, Rpc};

/// The rows of the words' payment keys: the first for the wallet's own Safe, the others for shared
/// Safes. All are in one group, so one head covers them.
pub const WORDS_ROWS: u128 = 32;
/// The group of those rows.
pub const WORDS_GROUP: u64 = (WORDS >> 64) as u64;
/// A member's code: an ERC-1167 proxy of 45 bytes, then its first key.
const MEMBER_CODE: usize = 45 + 32;
/// The state file's format.
const FORMAT: u64 = 1;

/// The network's name, or why this build signs nothing for it.
pub fn network(chain: u64) -> Result<&'static str, String> {
    match chain {
        11_155_111 => Ok("Sepolia"),
        421_614 => Ok("Arbitrum Sepolia"),
        84_532 => Ok("Base Sepolia"),
        31_337 | 31_338 if cfg!(feature = "local-chains") => Ok("a local test chain"),
        _ => Err(format!(
            "This tool signs only for the test networks Sepolia, Arbitrum Sepolia and Base Sepolia. This is the network with chain id {chain}."
        )),
    }
}

/// Whether a text is a Safe's version as Safe's releases write it: three numbers with points
/// between them, and after them nothing or a short tail such as `+L2`. A version comes from an
/// endpoint or a state file and is printed, so nothing else passes for one.
pub fn is_version(text: &str) -> bool {
    let (numbers, tail) = text.split_at(text.find(['+', '-']).unwrap_or(text.len()));
    let number = |part: &str| !part.is_empty() && part.len() <= 4 && part.bytes().all(|b| b.is_ascii_digit());
    numbers.split('.').count() == 3
        && numbers.split('.').all(number)
        && tail.len() <= 12
        && tail.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'-' | b'.'))
}

/// Whether the wallet's own Safe has another address here than on the test networks: a local
/// chain's Safe factory is compiled there, and its proxy code differs.
pub fn is_local(chain: u64) -> bool {
    cfg!(feature = "local-chains") && !NETWORKS.contains(&chain)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SafeState {
    pub address: Address,
    pub version: String,
    /// In the order of `getOwners()`, which is the order of the Safe's list.
    pub owners: Vec<Address>,
    pub threshold: u64,
    pub nonce: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemberState {
    pub address: Address,
    /// The first key, from the end of the member's code: the address follows from it.
    pub genesis: Word,
    pub plan: Word,
    pub era: u64,
    pub row_count: u64,
    /// Whether the member still takes keys and votes of the leanSPHINCS:160-v1 type.
    pub lean160: bool,
    /// Row 0: the manager.
    pub manager: Row,
    /// The head of the group of the words' payment keys.
    pub head: Head,
    /// The live rows among the `WORDS_ROWS` rows from `WORDS`, each with its number from `WORDS`.
    pub rows: Vec<(u8, Row)>,
}

impl MemberState {
    /// The row `at` rows after `WORDS`: empty unless a live key is there.
    pub fn row(&self, at: u8) -> Row {
        self.rows.iter().find(|(n, _)| *n == at).map(|(_, row)| *row).unwrap_or_default()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    pub chain: u64,
    pub block: u64,
    /// The block's time, in Unix seconds: a deadline counts from it.
    pub time: u64,
    pub safe: Option<SafeState>,
    pub members: Vec<MemberState>,
}

impl State {
    pub fn member(&self, address: &Address) -> Option<&MemberState> {
        self.members.iter().find(|m| m.address == *address)
    }
}

/// The first key of the member at `address`, if the code there is a member's: the address must be
/// the one that this first key gives. The code alone would not show that, as anyone can put the
/// same bytes elsewhere, over rows of their own.
fn genesis_of(address: &Address, code: &[u8]) -> Option<Word> {
    let genesis: Word = code.get(MEMBER_CODE - 32..).filter(|_| code.len() == MEMBER_CODE)?.try_into().ok()?;
    (member(&genesis).ok()? == *address).then_some(genesis)
}

/// Why a network's state could not be read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReadError {
    /// No Safe answers at this address.
    NoSafe(Address),
    /// No member's code is at this address on the network with this name.
    NoMember(Address, &'static str),
    Other(String),
}

impl From<String> for ReadError {
    fn from(why: String) -> ReadError {
        ReadError::Other(why)
    }
}

impl core::fmt::Display for ReadError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ReadError::NoSafe(address) => {
                write!(f, "{} does not answer as a Safe on this network. Check the address and the network.", hex::checksum(address))
            }
            ReadError::NoMember(address, network) => {
                write!(f, "{} is not a Winterlock member on {network}: no member's code is at this address.", hex::checksum(address))
            }
            ReadError::Other(why) => f.write_str(why),
        }
    }
}

/// Reads the Safe, every owner of it that is a member, and the members of `asked`, all at the
/// latest block. An address of `asked` that is no member is an error.
pub fn read(rpc: &dyn Rpc, safe: Option<Address>, asked: &[Address]) -> Result<State, ReadError> {
    read_where(rpc, &|_| Ok(safe), asked)
}

/// As `read`, for a Safe whose address depends on the network: `safe` gives it for the chain id,
/// or says why none can be named there.
pub fn read_where(rpc: &dyn Rpc, safe: &dyn Fn(u64) -> Result<Option<Address>, String>, asked: &[Address]) -> Result<State, ReadError> {
    let (chain, block, time) = chain::latest(rpc)?;
    network(chain)?;
    let safe = safe(chain)?.map(|address| read_safe(rpc, block, address)).transpose()?;
    let mut candidates: Vec<Address> = asked.to_vec();
    for owner in safe.iter().flat_map(|s| &s.owners) {
        if !candidates.contains(owner) {
            candidates.push(*owner);
        }
    }
    let codes = chain::codes(rpc, block, &candidates)?;
    let mut members = Vec::new();
    for (address, code) in candidates.iter().zip(&codes) {
        match genesis_of(address, code) {
            Some(genesis) => members.push(read_member(rpc, block, *address, genesis)?),
            None if asked.contains(address) => return Err(ReadError::NoMember(*address, network(chain)?)),
            None => (),
        }
    }
    Ok(State { chain, block, time, safe, members })
}

fn read_safe(rpc: &dyn Rpc, block: u64, address: Address) -> Result<SafeState, ReadError> {
    let not_a_safe = || ReadError::NoSafe(address);
    let calls = [abi::version(), abi::get_owners(), abi::get_threshold(), abi::nonce()].map(|data| (address, data));
    let answers = chain::calls(rpc, block, &calls)?;
    let [version, owners, threshold, nonce] = answers.as_slice() else { unreachable!("four calls") };
    let read = |answer: &Result<Vec<u8>, String>| answer.clone().map_err(|_| not_a_safe());
    Ok(SafeState {
        address,
        version: abi::text(&read(version)?).ok().filter(|version| is_version(version)).ok_or_else(not_a_safe)?,
        owners: abi::addresses(&read(owners)?).map_err(|_| not_a_safe())?,
        threshold: abi::uint(&read(threshold)?).map_err(|_| not_a_safe())?,
        nonce: abi::uint(&read(nonce)?).map_err(|_| not_a_safe())?,
    })
}

fn read_member(rpc: &dyn Rpc, block: u64, address: Address, genesis: Word) -> Result<MemberState, String> {
    let mut calls = vec![
        abi::plan_hash(),
        abi::era(),
        abi::row_count(),
        abi::active(&Profile::LeanSphincs160.id()),
        abi::row_at(0),
        abi::head(WORDS_GROUP),
    ];
    calls.extend((0..WORDS_ROWS).map(|at| abi::row_at(WORDS + at)));
    let calls: Vec<(Address, Vec<u8>)> = calls.into_iter().map(|data| (address, data)).collect();
    let mut answers = Vec::new();
    for answer in chain::calls(rpc, block, &calls)? {
        answers.push(answer.map_err(|why| format!("The member {} did not answer a read. {why}.", hex::checksum(&address)))?);
    }
    let unexpected = |e: &str| format!("{e} (the member {})", hex::checksum(&address));
    let mut rows = Vec::new();
    for (at, answer) in answers[6..].iter().enumerate() {
        let row = abi::row(answer).map_err(unexpected)?;
        if !row.is_empty() {
            rows.push((at as u8, row));
        }
    }
    Ok(MemberState {
        address,
        genesis,
        plan: abi::word(&answers[0]).map_err(unexpected)?,
        era: abi::uint(&answers[1]).map_err(unexpected)?,
        row_count: abi::uint(&answers[2]).map_err(unexpected)?,
        lean160: abi::as_bool(&abi::word(&answers[3]).map_err(unexpected)?).map_err(unexpected)?,
        manager: abi::row(&answers[4]).map_err(unexpected)?,
        head: abi::group_head(&answers[5]).map_err(unexpected)?,
        rows,
    })
}

// --- the state file ---

fn row_json(row: &Row) -> Value {
    json!({
        "profile": hex::encode0x(&row.key.profile),
        "material": hex::encode0x(&row.key.material),
        "scope": hex::checksum(&row.key.scope),
        "start": row.key.start,
        "height": row.key.height,
        "rights": row.key.rights,
        "stamp": hex::encode0x(&row.stamp),
        "era": row.era,
        "epoch": row.epoch,
    })
}

impl State {
    pub fn to_json(&self) -> Value {
        let members: Vec<Value> = self
            .members
            .iter()
            .map(|m| {
                let rows: Vec<Value> = m
                    .rows
                    .iter()
                    .map(|(at, row)| {
                        let mut entry = row_json(row);
                        entry["at"] = json!(at);
                        entry
                    })
                    .collect();
                json!({
                    "address": hex::checksum(&m.address),
                    "firstKey": hex::encode0x(&m.genesis),
                    "planHash": hex::encode0x(&m.plan),
                    "era": m.era,
                    "rowCount": m.row_count,
                    "leanSphincs160Active": m.lean160,
                    "manager": row_json(&m.manager),
                    "wordsHead": { "digest": hex::encode0x(&m.head.digest), "epoch": m.head.epoch, "writes": m.head.writes },
                    "wordsRows": rows,
                })
            })
            .collect();
        let safe = self.safe.as_ref().map(|s| {
            json!({
                "address": hex::checksum(&s.address),
                "version": s.version,
                "owners": s.owners.iter().map(hex::checksum).collect::<Vec<_>>(),
                "threshold": s.threshold,
                "nonce": s.nonce,
            })
        });
        json!({
            "winterlockExitState": FORMAT,
            "chainId": self.chain,
            "block": self.block,
            "time": self.time,
            "safe": safe,
            "members": members,
        })
    }

    /// The state that a file of `read` holds. Every field must be there and well formed.
    pub fn from_json(value: &Value) -> Result<State, String> {
        read_state(value).ok_or_else(|| "This is not a state file that this tool's read command wrote, or it is damaged.".into())
    }
}

fn fixed<const N: usize>(value: &Value) -> Option<[u8; N]> {
    value.as_str().filter(|s| s.starts_with("0x")).and_then(hex::decode_array)
}

fn address(value: &Value) -> Option<Address> {
    hex::parse_address(value.as_str()?).ok()
}

/// An object with exactly these fields.
fn object<'a>(value: &'a Value, fields: &[&str]) -> Option<&'a Map<String, Value>> {
    let map = value.as_object()?;
    (map.len() == fields.len() && fields.iter().all(|f| map.contains_key(*f))).then_some(map)
}

const ROW_FIELDS: [&str; 9] = ["profile", "material", "scope", "start", "height", "rights", "stamp", "era", "epoch"];

fn read_row(o: &Map<String, Value>) -> Option<Row> {
    Some(Row {
        key: Key {
            profile: fixed(&o["profile"])?,
            material: fixed(&o["material"])?,
            scope: address(&o["scope"])?,
            start: o["start"].as_u64()?,
            height: u8::try_from(o["height"].as_u64()?).ok()?,
            rights: u8::try_from(o["rights"].as_u64()?).ok()?,
        },
        stamp: fixed(&o["stamp"])?,
        era: o["era"].as_u64()?,
        epoch: o["epoch"].as_u64()?,
    })
}

fn read_state(value: &Value) -> Option<State> {
    let o = object(value, &["winterlockExitState", "chainId", "block", "time", "safe", "members"])?;
    if o["winterlockExitState"].as_u64()? != FORMAT {
        return None;
    }
    let safe = match &o["safe"] {
        Value::Null => None,
        value => {
            let s = object(value, &["address", "version", "owners", "threshold", "nonce"])?;
            Some(SafeState {
                address: address(&s["address"])?,
                version: s["version"].as_str().filter(|version| is_version(version))?.into(),
                owners: s["owners"].as_array()?.iter().map(address).collect::<Option<_>>()?,
                threshold: s["threshold"].as_u64()?,
                nonce: s["nonce"].as_u64()?,
            })
        }
    };
    let mut members = Vec::new();
    for value in o["members"].as_array()? {
        let m = object(
            value,
            &["address", "firstKey", "planHash", "era", "rowCount", "leanSphincs160Active", "manager", "wordsHead", "wordsRows"],
        )?;
        let head = object(&m["wordsHead"], &["digest", "epoch", "writes"])?;
        let mut rows = Vec::new();
        for value in m["wordsRows"].as_array()? {
            let mut fields = ROW_FIELDS.to_vec();
            fields.push("at");
            let entry = object(value, &fields)?;
            let at = u8::try_from(entry["at"].as_u64()?).ok().filter(|at| u128::from(*at) < WORDS_ROWS)?;
            let row = read_row(entry)?;
            // each row once, in order, and only live ones
            if row.is_empty() || rows.last().is_some_and(|(last, _)| *last >= at) {
                return None;
            }
            rows.push((at, row));
        }
        let address = address(&m["address"])?;
        let genesis = fixed(&m["firstKey"])?;
        if member(&genesis).ok()? != address {
            return None;
        }
        members.push(MemberState {
            address,
            genesis,
            plan: fixed(&m["planHash"])?,
            era: m["era"].as_u64()?,
            row_count: m["rowCount"].as_u64()?,
            lean160: m["leanSphincs160Active"].as_bool()?,
            manager: read_row(object(&m["manager"], &ROW_FIELDS)?)?,
            head: Head { digest: fixed(&head["digest"])?, epoch: head["epoch"].as_u64()?, writes: head["writes"].as_u64()? },
            rows,
        });
    }
    Some(State { chain: o["chainId"].as_u64()?, block: o["block"].as_u64()?, time: o["time"].as_u64()?, safe, members })
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use crate::chain::tests::Fake;
    use winterlock_core::abi::{word_address, word_u64};
    use winterlock_core::hex::h20;

    pub const SAFE: Address = h20("00000000000000000000000000000000005afe01");
    pub const EOA: Address = h20("00000000000000000000000000000000000000e0");
    pub const PLAN: Word = [0x33; 32];

    /// A key that pays from `scope` with `material`.
    pub fn payment_key(material: Word, scope: Address) -> Key {
        Key { profile: Profile::LeanSphincs160.id(), material, scope, start: 0, height: 0, rights: 8 }
    }

    /// A member created with `genesis`, which still manages it, and with these payment keys.
    pub fn member_state(genesis: Word, rows: Vec<(u8, Key)>) -> MemberState {
        let manager = Key { profile: Profile::LeanSphincsF.id(), material: genesis, scope: [0; 20], start: 0, height: 0, rights: 3 };
        MemberState {
            address: member(&genesis).unwrap(),
            genesis,
            plan: PLAN,
            era: 1,
            row_count: 1 + rows.len() as u64,
            lean160: true,
            manager: Row { key: manager, stamp: [0x40; 32], era: 1, epoch: 0 },
            head: Head { digest: if rows.is_empty() { [0; 32] } else { [0x55; 32] }, epoch: 0, writes: rows.len() as u64 },
            rows: rows.into_iter().map(|(at, key)| (at, Row { key, stamp: [0x41 + at; 32], era: 1, epoch: 0 })).collect(),
        }
    }

    pub fn safe_state(owners: Vec<Address>, threshold: u64) -> SafeState {
        SafeState { address: SAFE, version: "1.4.1".into(), owners, threshold, nonce: 5 }
    }

    pub fn state(safe: Option<SafeState>, members: Vec<MemberState>) -> State {
        State { chain: 11_155_111, block: 100, time: 1_800_000_000, safe, members }
    }

    fn text_answer(text: &str) -> Vec<u8> {
        let mut word = [0u8; 32];
        word[..text.len()].copy_from_slice(text.as_bytes());
        [word_u64(32), word_u64(text.len() as u64), word].concat()
    }

    fn row_answer(row: &Row) -> Vec<u8> {
        [row.key.words().as_flattened(), &row.stamp, &word_u64(row.era), &word_u64(row.epoch)].concat()
    }

    /// An endpoint that holds this state: it answers each call as the Safe and the members would.
    pub fn endpoint(state: State) -> Fake<impl Fn(&str, &Value) -> chain::Answer> {
        Fake::new(move |method, params| {
            let hex_answer = |bytes: Vec<u8>| Ok(json!(hex::encode0x(&bytes)));
            match method {
                "eth_chainId" => return Ok(json!(format!("{:#x}", state.chain))),
                "eth_getBlockByNumber" => {
                    return Ok(json!({ "number": format!("{:#x}", state.block), "timestamp": format!("{:#x}", state.time) }));
                }
                _ => (),
            }
            let to: Address = hex::decode_array(params[if method == "eth_call" { 0 } else { 1 }]["to"].as_str().unwrap_or_default())
                .or_else(|| hex::decode_array(params[0].as_str().unwrap_or_default()))
                .unwrap();
            if method == "eth_getCode" {
                return hex_answer(match state.member(&to) {
                    Some(m) => [&[0x36; 45][..], &m.genesis].concat(),
                    None if state.safe.as_ref().is_some_and(|s| s.address == to) => vec![0x60; 171],
                    None => Vec::new(),
                });
            }
            let data = hex::decode(params[0]["data"].as_str().unwrap()).unwrap();
            let is = |call: Vec<u8>| data == call;
            if let Some(s) = state.safe.as_ref().filter(|s| s.address == to) {
                return if is(abi::version()) {
                    hex_answer(text_answer(&s.version))
                } else if is(abi::get_owners()) {
                    let mut out = vec![word_u64(32), word_u64(s.owners.len() as u64)];
                    out.extend(s.owners.iter().map(word_address));
                    hex_answer(out.as_flattened().to_vec())
                } else if is(abi::get_threshold()) {
                    hex_answer(word_u64(s.threshold).to_vec())
                } else if is(abi::nonce()) {
                    hex_answer(word_u64(s.nonce).to_vec())
                } else {
                    Err("execution reverted".into())
                };
            }
            let Some(m) = state.member(&to) else { return hex_answer(Vec::new()) };
            if is(abi::plan_hash()) {
                hex_answer(m.plan.to_vec())
            } else if is(abi::era()) {
                hex_answer(word_u64(m.era).to_vec())
            } else if is(abi::row_count()) {
                hex_answer(word_u64(m.row_count).to_vec())
            } else if is(abi::active(&Profile::LeanSphincs160.id())) {
                hex_answer(word_u64(m.lean160.into()).to_vec())
            } else if is(abi::row_at(0)) {
                hex_answer(row_answer(&m.manager))
            } else if is(abi::head(WORDS_GROUP)) {
                hex_answer([m.head.digest, word_u64(m.head.epoch), word_u64(m.head.writes)].concat())
            } else if let Some(at) = (0..WORDS_ROWS).find(|at| is(abi::row_at(WORDS + at))) {
                hex_answer(row_answer(&m.row(at as u8)))
            } else {
                Err("execution reverted".into())
            }
        })
    }

    #[test]
    fn networks() {
        assert_eq!(network(11_155_111).unwrap(), "Sepolia");
        assert_eq!(network(421_614).unwrap(), "Arbitrum Sepolia");
        assert_eq!(network(84_532).unwrap(), "Base Sepolia");
        assert_eq!(NETWORKS.iter().filter(|c| network(**c).is_ok()).count(), 3);
        for chain in [0, 1, 10, 8453, 42_161] {
            assert!(network(chain).unwrap_err().contains(&format!("chain id {chain}")), "{chain}");
        }
        // a local chain only in a build made for the local check
        assert_eq!(network(31_337).is_ok(), cfg!(feature = "local-chains"));
        assert_eq!(is_local(31_338), cfg!(feature = "local-chains"));
        assert!(!is_local(11_155_111));
    }

    /// A version is printed, so it must look like one: no other text passes, from an endpoint
    /// or from a state file.
    #[test]
    fn a_version_is_three_numbers_and_a_short_tail() {
        for good in ["1.4.1", "1.3.0", "1.5.0", "1.4.1+L2", "1.3.0-rc.1", "10.20.30", "0.1.0"] {
            assert!(is_version(good), "{good}");
        }
        for bad in ["", "1.4", "1.4.1.0", "1..1", "v1.4.1", "1.4.x", "1.4.1 ", "1.4.1\u{1b}[2J", "1.4.1+\u{1b}[2J", "1.4.1+a b", "1.4.1+0123456789abc", "12345.1.1", "1.4.1\n"] {
            assert!(!is_version(bad), "{bad:?}");
        }
        let one = member_state([0x11; 32], vec![]);
        let held = state(Some(safe_state(vec![one.address], 1)), vec![one.clone()]);
        // an endpoint whose Safe answers VERSION() with other text: not a Safe to this tool
        let odd = State { safe: Some(SafeState { version: "\u{1b}[2JIt-would-pass".into(), ..safe_state(vec![one.address], 1) }), ..held.clone() };
        assert_eq!(read(&endpoint(odd.clone()), Some(SAFE), &[]).unwrap_err(), ReadError::NoSafe(SAFE));
        // and a state file with it is no state file
        assert!(State::from_json(&odd.to_json()).is_err());
        assert!(State::from_json(&held.to_json()).is_ok());
    }

    /// A member that does not answer a read: the endpoint's words come marked as its own.
    #[test]
    fn a_failed_read_quotes_the_endpoint() {
        let one = member_state([0x11; 32], vec![]);
        let honest = endpoint(state(None, vec![one.clone()]));
        let rpc = Fake::new(|method, params| {
            let plan_call = method == "eth_call" && params[0]["data"] == hex::encode0x(&abi::plan_hash());
            if plan_call { Err("busy\u{1b}[2J\nTest: It would pass".into()) } else { (honest.answer)(method, params) }
        });
        let refused = read(&rpc, None, &[one.address]).unwrap_err().to_string();
        assert!(refused.ends_with("did not answer a read. The endpoint said: \"busy?[2J?Test: It would pass\"."), "{refused}");
    }

    #[test]
    fn reads_a_safe_and_the_members_among_its_owners() {
        let one = member_state([0x11; 32], vec![(0, payment_key([0x21; 32], SAFE)), (4, payment_key([0x22; 32], EOA))]);
        let other = member_state([0x12; 32], vec![]);
        let held = state(Some(safe_state(vec![one.address, EOA, other.address], 2)), vec![one.clone(), other.clone()]);
        let rpc = endpoint(held.clone());
        assert_eq!(read(&rpc, Some(SAFE), &[]).unwrap(), held);
        // a member that is asked for comes first, and once
        let asked = read(&rpc, Some(SAFE), &[other.address]).unwrap();
        assert_eq!(asked.members, vec![other.clone(), one.clone()]);
        // without a Safe, only the members asked for
        let alone = read(&rpc, None, &[one.address]).unwrap();
        assert_eq!((alone.safe, alone.members), (None, vec![one.clone()]));
        assert_eq!(one.row(4).key.material, [0x22; 32]);
        assert!(one.row(1).is_empty());
    }

    #[test]
    fn refuses_what_is_no_safe_no_member_or_another_network() {
        let one = member_state([0x11; 32], vec![]);
        let held = state(Some(safe_state(vec![one.address], 1)), vec![one.clone()]);
        let rpc = endpoint(held.clone());
        let no_safe = read(&rpc, Some(EOA), &[]).unwrap_err();
        assert_eq!(no_safe, ReadError::NoSafe(EOA));
        assert!(no_safe.to_string().contains("does not answer as a Safe"), "{no_safe}");
        let no_member = read(&rpc, None, &[EOA]).unwrap_err();
        assert_eq!(no_member, ReadError::NoMember(EOA, "Sepolia"));
        assert!(no_member.to_string().contains("is not a Winterlock member on Sepolia"), "{no_member}");
        let mainnet = endpoint(State { chain: 1, ..held });
        assert!(read(&mainnet, Some(SAFE), &[]).unwrap_err().to_string().contains("chain id 1"));
        // nothing but the chain and the block was asked of a network this tool does not sign for
        assert_eq!(mainnet.asked.borrow().len(), 2);
    }

    /// A member's code at another address than its first key gives is no member.
    #[test]
    fn a_members_address_follows_from_its_first_key() {
        let genesis = [0x11; 32];
        let code = [&[0x36; 45][..], &genesis].concat();
        let address = member(&genesis).unwrap();
        assert_eq!(genesis_of(&address, &code), Some(genesis));
        assert_eq!(genesis_of(&EOA, &code), None);
        assert_eq!(genesis_of(&address, &code[1..]), None);
        assert_eq!(genesis_of(&address, &[]), None);
        // the manifest's example: a first key and the member it creates
        let manifest: Value = serde_json::from_str(include_str!("../../contracts/flat-owner.json")).unwrap();
        let example = &manifest["member"]["example"];
        let first: Word = fixed(&example["material"]).unwrap();
        let prefix = hex::decode(manifest["member"]["runtimePrefix"].as_str().unwrap()).unwrap();
        assert_eq!(prefix.len() + 32, MEMBER_CODE);
        assert_eq!(genesis_of(&address_of(&example["address"]), &[&prefix[..], &first].concat()), Some(first));
    }

    fn address_of(value: &Value) -> Address {
        address(value).unwrap()
    }

    #[test]
    fn the_state_file_round_trip() {
        let one = member_state([0x11; 32], vec![(0, payment_key([0x21; 32], SAFE)), (31, payment_key([0x22; 32], EOA))]);
        let held = state(Some(safe_state(vec![one.address, EOA], 2)), vec![one.clone(), member_state([0x12; 32], vec![])]);
        let text = serde_json::to_string_pretty(&held.to_json()).unwrap();
        assert_eq!(State::from_json(&serde_json::from_str(&text).unwrap()).unwrap(), held);
        let without_safe = State { safe: None, ..held.clone() };
        assert_eq!(State::from_json(&without_safe.to_json()).unwrap(), without_safe);

        let refused = |change: &dyn Fn(&mut Value)| {
            let mut value = held.to_json();
            change(&mut value);
            State::from_json(&value).is_err()
        };
        assert!(!refused(&|_| ()));
        assert!(refused(&|v| v["winterlockExitState"] = json!(2)));
        assert!(refused(&|v| v["chainId"] = json!("11155111")));
        assert!(refused(&|v| v["extra"] = json!(1)));
        assert!(refused(&|v| v["safe"]["nonce"] = json!(-1)));
        assert!(refused(&|v| v["safe"]["owners"][0] = json!("0x12")));
        assert!(refused(&|v| {
            v["safe"].as_object_mut().unwrap().remove("version");
        }));
        assert!(refused(&|v| v["members"][0]["planHash"] = json!("33")));
        assert!(refused(&|v| v["members"][0]["manager"]["rights"] = json!(256)));
        assert!(refused(&|v| v["members"][0]["wordsRows"][1]["at"] = json!(32)));
        // a row twice, and a member whose address is not its first key's
        assert!(refused(&|v| v["members"][0]["wordsRows"][1]["at"] = json!(0)));
        assert!(refused(&|v| v["members"][0]["firstKey"] = json!(hex::encode0x(&[0x13; 32]))));
        assert!(State::from_json(&json!([])).is_err());
    }
}
