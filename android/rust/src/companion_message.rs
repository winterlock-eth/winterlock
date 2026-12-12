//! Rebuild a Safe's site message hash from exactly the values shown on Android.
//! No digest-only requests. The site label is untrusted and is never part of the digest.
use crate::companion_wire::SiteMessage;
use std::collections::BTreeSet;
use winterlock_core::{U256, admin_owner::TreePlace, hex, keccak::keccak256, safe::personal_hash};

#[derive(Clone, uniffi::Record)]
pub struct MessageReview {
    pub site: String,
    pub typed: bool,
    pub content: String,
    pub hash: String,
}

type Field = (String, String, String);
type Word = [u8; 32];

fn identifier(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .enumerate()
            .all(|(i, b)| b == b'_' || b.is_ascii_alphabetic() || (i > 0 && b.is_ascii_digit()))
}

fn printable(s: &str) -> bool {
    s.bytes().all(|b| (32..=126).contains(&b))
}

fn width(kind: &str, prefix: &str, max: usize) -> Option<usize> {
    let n = kind.strip_prefix(prefix)?.parse::<usize>().ok()?;
    (n > 0 && n <= max && kind == format!("{prefix}{n}")).then_some(n)
}

// Flat scalar EIP-712 fields only. Tuples, in the declared order, avoid parsing duplicate
// JSON object keys or coercing floating-point numbers. All UI strings come from these tuples.
fn word(kind: &str, value: &str) -> Option<Word> {
    let mut out = [0; 32];
    match kind {
        "string" if printable(value) => return Some(keccak256(value.as_bytes())),
        "address" if value.starts_with("0x") => {
            out[12..].copy_from_slice(&hex::decode_array::<20>(value)?)
        }
        "bool" => {
            out[31] = match value {
                "true" => 1,
                "false" => 0,
                _ => return None,
            }
        }
        "bytes" if value.starts_with("0x") => return Some(keccak256(&hex::decode(value)?)),
        _ if kind.starts_with("bytes") && value.starts_with("0x") => {
            let n = width(kind, "bytes", 32)?;
            let bytes = hex::decode(value)?;
            if bytes.len() != n {
                return None;
            }
            out[..n].copy_from_slice(&bytes);
        }
        _ => {
            let n = width(kind, "uint", 256)?;
            if n % 8 != 0 {
                return None;
            }
            let v = U256::from_dec_str(value)?;
            if v.to_dec_string() != value || v.0[..32 - n / 8].iter().any(|b| *b != 0) {
                return None;
            }
            out = v.0;
        }
    }
    Some(out)
}

fn hash_fields(name: &str, fields: &[Field], shown: &mut String) -> Option<Word> {
    if !identifier(name) || fields.is_empty() {
        return None;
    }
    let mut seen = BTreeSet::new();
    let mut schema = Vec::new();
    let mut data = vec![0; 32];
    shown.push_str(&format!("{name}\n"));
    for (field, kind, value) in fields {
        if !identifier(field) || !seen.insert(field) {
            return None;
        }
        data.extend(word(kind, value)?);
        schema.push(format!("{kind} {field}"));
        shown.push_str(&format!("  {field} ({kind}) = {value:?}\n"));
    }
    data[..32].copy_from_slice(&keccak256(
        format!("{}({})", name, schema.join(",")).as_bytes(),
    ));
    Some(keccak256(&data))
}

fn typed_hash(at: &TreePlace, body: &[u8], shown: &mut String) -> Option<Word> {
    let (primary, domain, fields): (String, Vec<Field>, Vec<Field>) =
        serde_json::from_slice(body).ok()?;
    if matches!(
        primary.as_str(),
        "SafeTx" | "SafeOp" | "SafeMessage" | "EIP712Domain"
    ) {
        return None;
    }
    let mut chain = false;
    for (name, kind, value) in &domain {
        match (name.as_str(), kind.as_str()) {
            ("name" | "version", "string") | ("salt", "bytes32") => (),
            ("chainId", "uint256") if value == &at.chain.to_string() => chain = true,
            ("verifyingContract", "address") => {
                let contract = hex::decode_array::<20>(value)?;
                if contract == at.safe || contract == at.owner || contract == [0; 20] {
                    return None;
                }
            }
            _ => return None,
        }
    }
    if !chain {
        return None;
    }
    let domain_hash = hash_fields("EIP712Domain", &domain, shown)?;
    shown.push('\n');
    let message_hash = hash_fields(&primary, &fields, shown)?;
    Some(keccak256(
        &[&[0x19, 0x01][..], &domain_hash, &message_hash].concat(),
    ))
}

pub fn inspect(at: &TreePlace, m: &SiteMessage<'_>) -> Result<MessageReview, &'static str> {
    let mut content = String::new();
    let hash = if m.typed {
        typed_hash(at,m.body,&mut content).ok_or("Unsupported typed data. Use flat fields, the matching chain ID and a separate verifying contract.")?
    } else {
        let text = std::str::from_utf8(m.body)
            .map_err(|_| "Only readable personal messages are supported.")?;
        if text.trim().is_empty() || text.len() == 32 || !text.split('\n').all(printable) {
            return Err(
                "Use printable text. Binary, 32-byte and hidden-character messages are refused.",
            );
        }
        // Quote each line so a message cannot introduce its own UI headings.
        content = text
            .split('\n')
            .map(|line| format!("{line:?}"))
            .collect::<Vec<_>>()
            .join("\n");
        personal_hash(m.body)
    };
    if m.hash != hash {
        return Err("The phone computed a different site message hash.");
    }
    Ok(MessageReview {
        site: m.site.into(),
        typed: m.typed,
        content,
        hash: hex::encode0x(&hash),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn place() -> TreePlace {
        TreePlace {
            chain: 11155111,
            owner: [1; 20],
            safe: [2; 20],
            slot: 1,
            setting: 1,
            start: 0,
        }
    }

    #[test]
    fn refuses_opaque_or_hidden_personal_messages_even_with_correct_hash() {
        for body in [
            &[b'a'; 32][..],
            b"hidden\x00text",
            b"\x1b[31m",
            b"",
            b"\n  ",
            b"\xff",
            "abc\u{202e}".as_bytes(),
        ] {
            let m = SiteMessage {
                site: "test",
                typed: false,
                hash: personal_hash(body),
                body,
            };
            assert!(inspect(&place(), &m).is_err());
        }
    }

    #[test]
    fn rejects_other_domains_unsafe_types_and_ambiguous_values() {
        let good = r#"["Login",[["chainId","uint256","11155111"]],[["number","uint8","42"]]]"#;
        let hash = |s: &str| typed_hash(&place(), s.as_bytes(), &mut String::new());
        assert!(hash(good).is_some());
        for body in [
            good.replace("11155111","10"),
            good.replace("uint8","uint8[]"),
            good.replace("42","256"),
            good.replace("42","042"),
            good.replace("Login","SafeTx"),
            good.replace("Login","SafeMessage"),
            good.replace("Login","SafeOp"),
            good.replace("number","number)"),
            good.replace("[\"number\"", "[\"number\",\"uint8\",\"9\"],[\"number\""),
            good.replace("[\"chainId\"", "[\"verifyingContract\",\"address\",\"0x0202020202020202020202020202020202020202\"],[\"chainId\""),
        ] {assert!(hash(&body).is_none())}
    }
}
