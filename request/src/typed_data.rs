//! EIP-712 hashing from the JSON the extension sends. What is shown comes from the same walk that
//! hashes it, so a field that isn't in the types can't appear and can't hide.
use alloc::{
    borrow::ToOwned,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use serde_json::{Map, Value};
use winterlock_core::{
    U256,
    flat_owner::{Address, Word},
    hex,
    keccak::keccak256,
};

/// UTF-16 units of the message as pretty-printed JSON, the count JavaScript gives.
const MAX_PRETTY: usize = 8_000;
/// Bytes of every path, type and value, before escaping, so the extension can count the same.
const MAX_SHOWN: usize = 16_000;
/// Arrays and structs around a value, not counting the message itself.
const MAX_DEPTH: usize = 32;

type Refusal = &'static str;
type Types = BTreeMap<String, Vec<(String, String)>>;

const UNREADABLE: Refusal = "This typed message isn't valid.";

/// `hash` is the EIP-712 digest. Each line is a field's path, type and value, in signing order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reviewed {
    pub hash: Word,
    pub primary: String,
    pub domain: Vec<Line>,
    pub message: Vec<Line>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
    pub path: String,
    pub kind: String,
    pub value: String,
}

fn identifier(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 128
        && s.bytes().enumerate().all(|(i, b)| {
            matches!(b, b'_' | b'$') || b.is_ascii_alphabetic() || (i > 0 && b.is_ascii_digit())
        })
}

/// The element type and fixed length of an array type.
fn array(kind: &str) -> Result<Option<(&str, Option<usize>)>, Refusal> {
    let Some(open) = kind.strip_suffix(']') else {
        return Ok(None);
    };
    let (inner, size) = open.rsplit_once('[').ok_or(UNREADABLE)?;
    if size.is_empty() {
        return Ok(Some((inner, None)));
    }
    let n: usize = size.parse().map_err(|_| UNREADABLE)?;
    if n == 0 || n.to_string() != size {
        return Err(UNREADABLE);
    }
    Ok(Some((inner, Some(n))))
}

fn base(mut kind: &str) -> Result<&str, Refusal> {
    while let Some((inner, _)) = array(kind)? {
        kind = inner;
    }
    Ok(kind)
}

fn types(v: &Value) -> Result<Types, Refusal> {
    let mut out = Types::new();
    for (name, fields) in v.as_object().ok_or(UNREADABLE)? {
        if !identifier(name) || atomic(name) {
            return Err(UNREADABLE);
        }
        let mut seen = BTreeSet::new();
        let mut list = Vec::new();
        for f in fields.as_array().ok_or(UNREADABLE)? {
            let get = |k| f.get(k).and_then(Value::as_str).ok_or(UNREADABLE);
            let (field, kind) = (get("name")?, get("type")?);
            if !identifier(field) || !seen.insert(field.to_owned()) {
                return Err(UNREADABLE);
            }
            list.push((field.to_owned(), kind.to_owned()));
        }
        out.insert(name.clone(), list);
    }
    // Every type a field names must be known, whether or not the message uses it.
    for (_, kind) in out.values().flatten() {
        let b = base(kind)?;
        if !atomic(b) && !out.contains_key(b) {
            return Err(UNREADABLE);
        }
    }
    Ok(out)
}

fn sized(kind: &str, prefix: &str) -> Option<usize> {
    let digits = kind.strip_prefix(prefix)?;
    let n: usize = digits.parse().ok()?;
    (n.to_string() == digits).then_some(n)
}

fn integer(kind: &str) -> Option<(bool, usize)> {
    let (signed, bits) = match sized(kind, "uint") {
        Some(n) => (false, n),
        None => (true, sized(kind, "int")?),
    };
    (bits > 0 && bits <= 256 && bits % 8 == 0).then_some((signed, bits))
}

fn atomic(kind: &str) -> bool {
    matches!(kind, "string" | "bytes" | "address" | "bool")
        || integer(kind).is_some()
        || sized(kind, "bytes").is_some_and(|n| (1..=32).contains(&n))
}

fn encode_type(types: &Types, primary: &str) -> Result<String, Refusal> {
    let mut found = BTreeSet::new();
    let mut open = vec![primary];
    while let Some(name) = open.pop() {
        if !found.insert(name) {
            continue;
        }
        for (_, kind) in types.get(name).ok_or(UNREADABLE)? {
            let b = base(kind)?;
            if !atomic(b) {
                open.push(b);
            }
        }
    }
    found.remove(primary);
    Ok(core::iter::once(primary)
        .chain(found)
        .map(|name| {
            let fields: Vec<_> = types[name].iter().map(|(f, k)| format!("{k} {f}")).collect();
            format!("{name}({})", fields.join(","))
        })
        .collect())
}

fn negate(mut w: Word) -> Word {
    let mut carry = true;
    for b in w.iter_mut().rev() {
        (*b, carry) = (!*b).overflowing_add(carry as u8);
    }
    w
}

fn number(v: &Value, signed: bool, bits: usize) -> Result<(Word, String), Refusal> {
    let text = match v {
        Value::Number(n) if n.is_u64() || n.is_i64() => n.to_string(),
        Value::String(s) => s.clone(),
        _ => return Err(UNREADABLE),
    };
    let (negative, digits) = match text.strip_prefix('-') {
        Some(rest) if signed => (true, rest),
        _ => (false, text.as_str()),
    };
    let size = U256::from_dec_str(digits).ok_or(UNREADABLE)?;
    // One spelling for each number, so the phone shows what the extension showed.
    if size.to_dec_string() != digits || (negative && size.is_zero()) {
        return Err(UNREADABLE);
    }
    let word = if negative { negate(size.0) } else { size.0 };
    let outside = 32 - bits / 8;
    let fits = if signed {
        // Bits above the type's width repeat its sign, and the sign matches the text.
        let fill = if negative { 0xff } else { 0 };
        word[..outside].iter().all(|b| *b == fill) && (word[outside] >> 7 == 1) == negative
    } else {
        word[..outside].iter().all(|b| *b == 0)
    };
    if !fits {
        return Err(UNREADABLE);
    }
    Ok((word, text))
}

fn hex_bytes(v: &Value) -> Result<Vec<u8>, Refusal> {
    v.as_str().filter(|s| s.starts_with("0x")).and_then(hex::decode).ok_or(UNREADABLE)
}

struct Walk<'a> {
    types: &'a Types,
    lines: Vec<Line>,
    shown: usize,
}

impl Walk<'_> {
    /// `size` is the value's length before escaping.
    fn line(&mut self, path: &str, kind: &str, value: String, size: usize) -> Result<(), Refusal> {
        self.shown += path.len() + kind.len() + size;
        if self.shown > MAX_SHOWN {
            return Err("This typed message is too long to review on this device.");
        }
        self.lines.push(Line { path: path.into(), kind: kind.into(), value });
        Ok(())
    }

    fn value(&mut self, path: &str, kind: &str, v: &Value, depth: usize) -> Result<Word, Refusal> {
        if depth > MAX_DEPTH {
            return Err(UNREADABLE);
        }
        if let Some((inner, size)) = array(kind)? {
            let items = v.as_array().ok_or(UNREADABLE)?;
            if size.is_some_and(|n| n != items.len()) {
                return Err(UNREADABLE);
            }
            if items.is_empty() {
                self.line(path, kind, "[]".into(), 2)?;
            }
            let mut words = Vec::with_capacity(32 * items.len());
            for (i, item) in items.iter().enumerate() {
                words.extend(self.value(&format!("{path}[{i}]"), inner, item, depth + 1)?);
            }
            return Ok(keccak256(&words));
        }
        let (word, shown) = match kind {
            "string" => {
                let s = v.as_str().ok_or(UNREADABLE)?;
                // Rust's escapes make control, bidirectional and invisible characters visible.
                (keccak256(s.as_bytes()), format!("{s:?}"))
            }
            "bytes" => {
                let b = hex_bytes(v)?;
                (keccak256(&b), hex::encode0x(&b))
            }
            "bool" => {
                let b = v.as_bool().ok_or(UNREADABLE)?;
                let mut w = [0; 32];
                w[31] = b.into();
                (w, b.to_string())
            }
            "address" => {
                let a: Address = hex_bytes(v)?.try_into().map_err(|_| UNREADABLE)?;
                (winterlock_core::abi::word_address(&a), hex::checksum(&a))
            }
            _ if self.types.contains_key(kind) => return self.hash_struct(path, kind, v, depth + 1),
            _ => {
                if let Some((signed, bits)) = integer(kind) {
                    number(v, signed, bits)?
                } else {
                    let b = hex_bytes(v)?;
                    if sized(kind, "bytes") != Some(b.len()) {
                        return Err(UNREADABLE);
                    }
                    let mut w = [0; 32];
                    w[..b.len()].copy_from_slice(&b);
                    (w, hex::encode0x(&b))
                }
            }
        };
        let size = v.as_str().filter(|_| kind == "string").map_or(shown.len(), str::len);
        self.line(path, kind, shown, size)?;
        Ok(word)
    }

    fn hash_struct(&mut self, path: &str, name: &str, v: &Value, depth: usize) -> Result<Word, Refusal> {
        let object = v.as_object().ok_or(UNREADABLE)?;
        let types = self.types;
        let mut data = keccak256(encode_type(types, name)?.as_bytes()).to_vec();
        for (field, kind) in &types[name] {
            let at = if path.is_empty() { field.clone() } else { format!("{path}.{field}") };
            data.extend(self.value(&at, kind, object.get(field).ok_or(UNREADABLE)?, depth)?);
        }
        Ok(keccak256(&data))
    }
}

/// Hash and list a message for `chain`. `accounts` can't be the contract that checks it.
pub fn review(json: &[u8], chain: u64, accounts: &[Address]) -> Result<Reviewed, Refusal> {
    let root: Value = serde_json::from_slice(json).map_err(|_| UNREADABLE)?;
    let root = root.as_object().ok_or(UNREADABLE)?;
    let get = |k: &str| root.get(k).ok_or(UNREADABLE);
    if root.len() != 4 {
        return Err(UNREADABLE);
    }
    let types = types(get("types")?)?;
    let primary = get("primaryType")?.as_str().ok_or(UNREADABLE)?;
    if matches!(primary, "SafeTx" | "SafeMessage" | "SafeOp" | "EIP712Domain") {
        return Err("This message could count as another Safe's approval. This device never signs it.");
    }
    if !types.contains_key(primary) {
        return Err(UNREADABLE);
    }
    let (domain, message) = (get("domain")?, get("message")?);
    let pretty = serde_json::to_string_pretty(message).map_err(|_| UNREADABLE)?;
    if pretty.encode_utf16().count() > MAX_PRETTY {
        return Err("This typed message is too long to review on this device.");
    }
    let fields = types.get("EIP712Domain").ok_or(UNREADABLE)?;
    check_domain(fields, domain.as_object().ok_or(UNREADABLE)?, chain, accounts)?;
    let mut d = Walk { types: &types, lines: Vec::new(), shown: 0 };
    let domain_hash = d.hash_struct("", "EIP712Domain", domain, 0)?;
    let mut m = Walk { types: &types, lines: Vec::new(), shown: 0 };
    let message_hash = m.hash_struct("", primary, message, 0)?;
    Ok(Reviewed {
        hash: keccak256(&[&[0x19, 0x01][..], &domain_hash, &message_hash].concat()),
        primary: primary.into(),
        domain: d.lines,
        message: m.lines,
    })
}

fn check_domain(
    fields: &[(String, String)],
    domain: &Map<String, Value>,
    chain: u64,
    accounts: &[Address],
) -> Result<(), Refusal> {
    for (name, kind) in fields {
        let expected = match name.as_str() {
            "name" | "version" => "string",
            "chainId" => "uint256",
            "verifyingContract" => "address",
            "salt" => "bytes32",
            _ => return Err(UNREADABLE),
        };
        if kind != expected {
            return Err(UNREADABLE);
        }
    }
    // A domain value that the types leave out isn't signed. Don't let it look as if it were.
    if domain.len() != fields.len() || !fields.iter().any(|(name, _)| name == "chainId") {
        return Err("This message doesn't say which network it is for.");
    }
    let (word, _) = number(domain.get("chainId").ok_or(UNREADABLE)?, false, 256)?;
    if word != winterlock_core::abi::word_u64(chain) {
        return Err("This message is for a different network.");
    }
    if let Some(v) = domain.get("verifyingContract") {
        let at: Address = hex_bytes(v)?.try_into().map_err(|_| UNREADABLE)?;
        if accounts.contains(&at) {
            return Err("This message is addressed to one of your own accounts.");
        }
    }
    Ok(())
}
