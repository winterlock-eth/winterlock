//! Testnet-only QR formats shared by the Android signer and extension decoder.
use winterlock_core::{admin_owner::TreePlace, wots};

pub const RECOVER: &str = "winterlock-companion-recover";
pub const SETUP: &str = "winterlock-companion-key";
pub const REQUEST: &str = "winterlock-companion-request";
pub const ANSWER: &str = "winterlock-companion-answer";
pub const HEIGHT: u32 = 10;

pub struct SiteMessage<'a> {
    pub typed: bool,
    pub site: &'a str,
    pub hash: [u8; 32],
    pub body: &'a [u8],
}

pub struct Request<'a> {
    pub message: Option<SiteMessage<'a>>,
    pub key: [u8; 32],
    pub at: TreePlace,
    pub transaction: Option<(wots::Value, &'a [u8])>,
}

/// Fixed-width big-endian v1 header, followed only for a transaction by its enrolled
/// root and full SafeTx fields (encodeForCore).
pub fn parse(b: &[u8]) -> Result<Request<'_>, String> {
    if b.len() < 87 || b.len() > 800 || b[0] != 1 {
        return Err("Invalid companion request".into());
    }
    let at = TreePlace {
        chain: u32::from_be_bytes(b[34..38].try_into().unwrap()).into(),
        owner: b[38..58].try_into().unwrap(),
        safe: b[58..78].try_into().unwrap(),
        slot: b[78],
        setting: u32::from_be_bytes(b[79..83].try_into().unwrap()),
        start: u32::from_be_bytes(b[83..87].try_into().unwrap()).into(),
    };
    at.check().map_err(|e| e.to_string())?;
    if !matches!(at.chain, 11155111 | 421614 | 11155420) {
        return Err("Companion testing requires a supported testnet".into());
    }
    let mut message = None;
    let transaction = match b[1] {
        0 if b.len() == 87 => None,
        1 if b.len() >= 87 + wots::N + 221 => {
            Some((b[87..87 + wots::N].try_into().unwrap(), &b[87 + wots::N..]))
        }
        2 | 3 if at.start == 0 && b.len() > 120 => {
            let end = 120 + usize::from(b[119]);
            if end >= b.len() {
                return Err("Missing message".into());
            }
            let site = std::str::from_utf8(&b[120..end]).map_err(|_| "Invalid site label")?;
            if site.is_empty() || !site.bytes().all(|x| x.is_ascii_graphic()) {
                return Err("Invalid site label".into());
            }
            message = Some(SiteMessage {
                typed: b[1] == 3,
                site,
                hash: b[87..119].try_into().unwrap(),
                body: &b[end..],
            });
            None
        }
        _ => return Err("Invalid companion operation or length".into()),
    };
    Ok(Request {
        key: b[2..34].try_into().unwrap(),
        at,
        transaction,
        message,
    })
}

/// First personal wallet only. Version 2 wraps the existing enrollment payload
/// followed by the admin CBOR. Both signatures keep their original domains.
pub const PAIR_REQUEST: &str = "winterlock-companion-pair";
pub const PAIR_ANSWER: &str = "winterlock-companion-paired";
pub const PAIR_VERSION: u8 = 2;
pub const ENROLL_BYTES: usize = 87;
pub const MAX_PAIR_ADMIN_BYTES: usize = 5120;
pub const CERT_BYTES: usize = 32 + wots::N + winterlock_core::leansphincs_f::SIG_BYTES;

/// The same SafeL2 1.4.1 factory, singleton, fallback and salt as app/src/lib/solo.ts.
/// Derive it offline so a first pairing cannot silently enroll another Safe.
pub fn solo_safe(owner: &[u8; 20]) -> [u8; 20] {
    use winterlock_core::{
        abi::{create2, word_address, word_u64},
        hex::{h20, h32},
        keccak::{keccak256, keccak256_parts},
    };
    const FACTORY: [u8; 20] = h20("4e1DCf7AD4e460CfD30791CCC4F9c8a4f820ec67");
    const HANDLER: [u8; 20] = h20("fd0732Dc9E303f09fCEf3a7388Ad10A83459Ec99");
    // keccak256(proxyCreationCode() || word_address(SAFE_141.singletonL2))
    const INIT: [u8; 32] = h32("e298282cefe913ab5d282047161268a8222e4bd4ed106300c547894bbefd31ee");
    // Safe.setup([owner], 1, address(0), "", HANDLER, address(0), 0, address(0))
    let setup = keccak256_parts(&[
        &[0xb6, 0x3e, 0x80, 0x0d],
        &word_u64(8 * 32),
        &word_u64(1),
        &[0; 32],
        &word_u64(10 * 32),
        &word_address(&HANDLER),
        &[0; 32 * 3],
        &word_u64(1),
        &word_address(owner),
        &[0; 32],
    ]);
    let salt = keccak256_parts(&[&setup, &keccak256(b"winterlock.solo-safe.v1")]);
    create2(&FACTORY, &salt, &INIT)
}

/// The two requests must agree before the phone can even offer to sign the first.
pub fn parse_pair(bytes: &[u8]) -> Result<(&[u8], &[u8]), String> {
    use winterlock_core::admin::{Ask, KeyRef, Op, Request as AdminRequest};
    if bytes.len() <= 1 + ENROLL_BYTES || bytes.len() > 800 || bytes[0] != PAIR_VERSION {
        return Err("Invalid combined pairing request".into());
    }
    let (header, cbor) = bytes[1..].split_at(ENROLL_BYTES);
    let r = parse(header)?;
    let pairing = AdminRequest::from_cbor(cbor).map_err(|e| e.to_string())?;
    let expected = Ask::Op(Op::Set {
        slot: 1,
        was: KeyRef::NONE,
        key: KeyRef::f(r.key),
    });
    if r.at.slot != 1
        || r.at.setting != 1
        || r.at.start != 0
        || r.at.safe != solo_safe(&r.at.owner)
        || pairing.owner != r.at.owner
        || pairing.number != 1
        || pairing.ask != expected
    {
        return Err("Pairing and enrollment must match the first personal wallet".into());
    }
    Ok((cbor, header))
}

/// Concatenate the complete, separately persisted answers for one animated QR.
pub fn pair_answer(admin_cbor: &[u8], enrollment_reply: &[u8]) -> Result<Vec<u8>, String> {
    if enrollment_reply.len() != CERT_BYTES
        || admin_cbor.is_empty()
        || admin_cbor.len() > MAX_PAIR_ADMIN_BYTES
    {
        return Err("Invalid combined answer size".into());
    }
    Ok([&[PAIR_VERSION], enrollment_reply, admin_cbor].concat())
}
