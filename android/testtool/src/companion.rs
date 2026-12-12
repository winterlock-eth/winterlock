//! Testnet QR exchange for an offline transaction key. No secrets or signature logs cross this link.
use super::{Collector, R, js, single_part};
use wasm_bindgen::prelude::*;
use winterlock_core::{admin_owner, keccak::keccak256, leansphincs_f, wots};

#[path = "../../rust/src/companion_wire.rs"]
mod wire;
pub use wire::*;

/// Setup: independent transaction public key followed by the usual admin setup CBOR.
#[wasm_bindgen(js_name = companionSetup)]
pub fn setup(text: &str) -> Result<Vec<u8>, JsError> {
    let kind = if text
        .trim()
        .to_ascii_lowercase()
        .starts_with("ur:winterlock-companion-recover/")
    {
        RECOVER
    } else {
        SETUP
    };
    let b = js(single_part(text, kind))?;
    if b.len() <= 32 || b.len() > 256 {
        return Err(JsError::new("Invalid companion setup code"));
    }
    Ok(b)
}

pub fn decode(text: &str) -> R<Vec<u8>> {
    single_part(text, REQUEST)
}
/// Construct the calldata locally only after verifying the device's certificate on the
/// exact place and public key. Transaction replies also pass treeUse and EIP-1271 in the app.
fn checked(request: &[u8], reply: &[u8]) -> R<Vec<u8>> {
    let r = parse(request)?;
    let data = reply
        .strip_prefix(&keccak256(request))
        .ok_or("The phone answered a different request")?;
    if let Some(m) = r.message {
        let at = &r.at;
        let digest = admin_owner::message_key_digest(
            at.chain, &at.owner, &at.safe, at.slot, at.setting, &m.hash,
        )
        .map_err(|e| e.to_string())?;
        let sig = data
            .get(128..)
            .filter(|s| s.len() == leansphincs_f::SIG_BYTES)
            .ok_or("Invalid message signature length")?;
        let expected = admin_owner::message_signature(at.slot, &at.safe, &keccak256(&m.hash), sig)
            .map_err(|e| e.to_string())?;
        if expected != data || !leansphincs_f::verify(&r.key, &digest, sig) {
            return Err("The phone signature does not match the reviewed message".into());
        }
        return Ok(expected);
    }
    if r.transaction.is_some() {
        return Ok(data.to_vec());
    }
    if data.len() != wots::N + leansphincs_f::SIG_BYTES {
        return Err("Invalid tree certificate length".into());
    }
    let root = data[..wots::N].try_into().unwrap();
    let sig = &data[wots::N..];
    let digest = admin_owner::tree_digest(&r.at, &root, HEIGHT).map_err(|e| e.to_string())?;
    if !leansphincs_f::verify(&r.key, &digest, sig) {
        return Err("The phone's tree signature does not match the paired key".into());
    }
    let call = admin_owner::enroll_call(&r.at, &root, HEIGHT, sig).map_err(|e| e.to_string())?;
    Ok([root.as_slice(), &call].concat())
}
#[wasm_bindgen]
pub struct CompanionAnswer {
    request: Vec<u8>,
    parts: Collector,
}

#[wasm_bindgen]
impl CompanionAnswer {
    #[wasm_bindgen(constructor)]
    pub fn new(request: &[u8]) -> Result<CompanionAnswer, JsError> {
        js(parse(request))?;
        Ok(Self {
            request: request.to_vec(),
            parts: Collector::default(),
        })
    }

    pub fn qr(&self) -> String {
        ur::ur::encode(&self.request, &ur::Type::Custom(REQUEST)).to_uppercase()
    }

    pub fn take(&mut self, text: &str) -> Result<String, JsError> {
        if text.len() > 1024 {
            return Err(JsError::new("Companion fragment is too long"));
        }
        js(self.parts.take_as(text, ANSWER))
    }

    pub fn result(&self) -> Result<Vec<u8>, JsError> {
        let reply = self
            .parts
            .whole
            .as_deref()
            .ok_or_else(|| JsError::new("Scan the remaining codes"))?;
        js(checked(&self.request, reply))
    }
}

/// Build exactly the request that the phone will review.
pub fn pair_request(admin_cbor: &[u8], enrollment: &[u8]) -> R<Vec<u8>> {
    if enrollment.len() != ENROLL_BYTES || admin_cbor.len() > 800 - 1 - ENROLL_BYTES {
        return Err("Invalid combined request size".into());
    }
    let bytes = [&[PAIR_VERSION], enrollment, admin_cbor].concat();
    parse_pair(&bytes)?;
    Ok(bytes)
}

pub fn split_pair_answer(reply: &[u8]) -> R<(&[u8], &[u8])> {
    if reply.len() <= 1 + CERT_BYTES
        || reply.len() > 1 + CERT_BYTES + MAX_PAIR_ADMIN_BYTES
        || reply[0] != PAIR_VERSION
    {
        return Err("Invalid combined answer".into());
    }
    let (enrollment, cbor) = reply[1..].split_at(CERT_BYTES);
    Ok((cbor, enrollment))
}

/// Verify both replies before exposing either to the browser. The first
/// operation must be signed by the key from which the owner was derived.
fn checked_pair(request: &[u8], reply: &[u8]) -> R<(Vec<u8>, Vec<u8>)> {
    use winterlock_core::admin::{self, Ask, Response};
    let (admin_request, enrollment) = parse_pair(request)?;
    let pairing = admin::Request::from_cbor(admin_request).map_err(|e| e.to_string())?;
    let (cbor, certificate) = split_pair_answer(reply)?;
    let answer = Response::from_cbor(cbor).map_err(|e| e.to_string())?;
    if answer.owner != pairing.owner
        || answer.number != pairing.number
        || Ask::Op(answer.op) != pairing.ask
        || answer.new_key_signature.is_some()
        || admin::owner_address(&answer.signer).map_err(|e| e.to_string())? != pairing.owner
        || !admin::check(&answer).map_err(|e| e.to_string())?.signature
    {
        return Err("The phone's pairing signature does not match this wallet".into());
    }
    Ok((cbor.to_vec(), checked(enrollment, certificate)?))
}

#[wasm_bindgen]
pub struct CompanionPair {
    request: Vec<u8>,
    parts: Collector,
    verified: Option<(Vec<u8>, Vec<u8>)>,
}

#[wasm_bindgen]
impl CompanionPair {
    #[wasm_bindgen(constructor)]
    pub fn new(admin_request: &str, enrollment: &[u8]) -> Result<CompanionPair, JsError> {
        let cbor = js(super::request_cbor(admin_request))?;
        Ok(Self {
            request: js(pair_request(&cbor, enrollment))?,
            parts: Collector::default(),
            verified: None,
        })
    }

    pub fn qr(&self) -> String {
        ur::ur::encode(&self.request, &ur::Type::Custom(PAIR_REQUEST)).to_uppercase()
    }

    pub fn take(&mut self, text: &str) -> Result<String, JsError> {
        if text.len() > 1024 {
            return Err(JsError::new("Pairing fragment is too long"));
        }
        let progress = js(self.parts.take_as(text, PAIR_ANSWER))?;
        if self.verified.is_none()
            && let Some(reply) = &self.parts.whole
        {
            // Start fresh after a complete but unrelated response.
            let result = checked_pair(&self.request, reply);
            if result.is_err() {
                self.parts = Collector::default();
            }
            self.verified = Some(js(result)?);
        }
        Ok(progress)
    }

    pub fn admin(&self) -> Result<Vec<u8>, JsError> {
        self.verified
            .as_ref()
            .map(|r| r.0.clone())
            .ok_or_else(|| JsError::new("Scan the remaining codes"))
    }

    pub fn enrollment(&self) -> Result<Vec<u8>, JsError> {
        self.verified
            .as_ref()
            .map(|r| r.1.clone())
            .ok_or_else(|| JsError::new("Scan the remaining codes"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use winterlock_core::derive::erc8499;

    fn header() -> Vec<u8> {
        let mut b = vec![1; 87];
        b[1] = 0;
        b[34..38].copy_from_slice(&11155111u32.to_be_bytes());
        b[79..83].copy_from_slice(&1u32.to_be_bytes());
        b
    }

    fn first_wallet(owner: [u8; 20], key: [u8; 32]) -> (winterlock_core::admin::Request, Vec<u8>) {
        use winterlock_core::admin::{Ask, KeyRef, Op, Request};
        let request = Request {
            owner,
            number: 1,
            ask: Ask::Op(Op::Set {
                slot: 1,
                was: KeyRef::NONE,
                key: KeyRef::f(key),
            }),
        };
        let mut b = header();
        b[2..34].copy_from_slice(&key);
        b[38..58].copy_from_slice(&owner);
        b[58..78].copy_from_slice(&solo_safe(&owner));
        b[83..87].fill(0);
        (request, b)
    }

    #[test]
    fn only_the_first_matching_personal_wallet_can_be_paired_and_enrolled() {
        use winterlock_core::{
            admin::{Ask, KeyRef, Op},
            hex::h20,
        };
        // viem soloSafe() in app/src/lib/solo.ts
        let owner = [0x11; 20];
        assert_eq!(
            solo_safe(&owner),
            h20("33998eeFF6B42A12dDC598Afae591D505d0173E0")
        );
        let (mut admin, header) = first_wallet(owner, [7; 32]);
        let cbor = admin.to_cbor();
        let request = pair_request(&cbor, &header).unwrap();
        assert_eq!(
            parse_pair(&request).unwrap(),
            (cbor.as_slice(), header.as_slice())
        );
        for n in 0..request.len() {
            assert!(parse_pair(&request[..n]).is_err());
        }
        let mut invalid = request.clone();
        invalid[0] = 1;
        assert!(parse_pair(&invalid).is_err());
        invalid = request;
        invalid.push(0);
        assert!(parse_pair(&invalid).is_err());
        for i in [0, 1, 2, 34, 38, 58, 78, 82, 86] {
            let mut other = header.clone();
            other[i] ^= 2;
            assert!(
                pair_request(&cbor, &other).is_err(),
                "accepted change at {i}"
            );
        }
        let key = KeyRef::f([7; 32]);
        admin.ask = Ask::Op(Op::Set {
            slot: 1,
            was: KeyRef::f([8; 32]),
            key,
        });
        assert!(pair_request(&admin.to_cbor(), &header).is_err());
        admin.ask = Ask::Op(Op::Set {
            slot: 1,
            was: KeyRef::NONE,
            key,
        });
        admin.number = 2;
        let mut later = header;
        later[82] = 2;
        assert!(pair_request(&admin.to_cbor(), &later).is_err());
    }

    #[test]
    fn both_signatures_must_match_before_either_is_released() {
        use winterlock_core::admin;
        let admin_key = admin::admin_key(&[4; 16]).unwrap();
        let owner = admin::admin_key_info(&admin_key).unwrap().owner;
        let device = erc8499::stateless_f_key(&erc8499::device_root(&[7; 32])).unwrap();
        let (pairing, header) = first_wallet(owner, device.public_key());
        let request = pair_request(&pairing.to_cbor(), &header).unwrap();
        let admin_reply = admin::sign(&admin_key, &pairing, None).unwrap().to_cbor();
        let root = [4; wots::N];
        let sig =
            admin_owner::sign_tree(&device, &parse(&header).unwrap().at, &root, HEIGHT).unwrap();
        let certificate = [keccak256(&header).as_slice(), &root, &sig].concat();
        let reply = pair_answer(&admin_reply, &certificate).unwrap();
        let (admin, enrollment) = checked_pair(&request, &reply).unwrap();
        assert_eq!(admin, admin_reply);
        assert_eq!(enrollment, checked(&header, &certificate).unwrap());
        for i in [0, 1, 33, CERT_BYTES, reply.len() - 1] {
            let mut other = reply.clone();
            other[i] ^= 1;
            assert!(checked_pair(&request, &other).is_err());
        }
        // A valid admin signature for the exact operation from a different signer.
        let unrelated = admin::sign(&device, &pairing, None).unwrap();
        let other = pair_answer(&unrelated.to_cbor(), &certificate).unwrap();
        assert!(checked_pair(&request, &other).is_err());
        // A valid certificate for another testnet cannot be substituted.
        let mut other = header;
        other[34..38].copy_from_slice(&421614u32.to_be_bytes());
        let request = pair_request(&pairing.to_cbor(), &other).unwrap();
        assert!(checked_pair(&request, &reply).is_err());
        let mut retagged = reply;
        retagged[1..33].copy_from_slice(&keccak256(&other));
        assert!(checked_pair(&request, &retagged).is_err());
    }

    #[test]
    fn only_a_complete_testnet_request() {
        let mut b = header();
        assert!(parse(&b).is_ok());
        for len in 0..87 {
            assert!(parse(&b[..len]).is_err());
        }
        for id in [1u32, 10, 42161] {
            b[34..38].copy_from_slice(&id.to_be_bytes());
            assert!(parse(&b).is_err());
        }
        b[34..38].copy_from_slice(&421614u32.to_be_bytes());
        b[1] = 1;
        b.extend([0; wots::N + 220]);
        assert!(parse(&b).is_err());
        b.push(0);
        assert!(parse(&b).unwrap().transaction.is_some());
        b.resize(801, 0);
        assert!(parse(&b).is_err());
    }

    #[test]
    fn enrollment_authenticates_the_place_and_key_even_with_a_rewritten_request_tag() {
        let mut b = header();
        let k = erc8499::stateless_f_key(&erc8499::device_root(&[7; 32])).unwrap();
        b[2..34].copy_from_slice(&k.public_key());
        let r = parse(&b).unwrap();
        let root = [4; wots::N];
        let sig = admin_owner::sign_tree(&k, &r.at, &root, HEIGHT).unwrap();
        let mut reply = [keccak256(&b).as_slice(), &root, &sig].concat();
        assert_eq!(
            &checked(&b, &reply).unwrap()[wots::N..],
            &admin_owner::enroll_call(&r.at, &root, HEIGHT, &sig).unwrap()
        );
        for index in [2, 38, 58, 82, 86] {
            let mut other = b.clone();
            other[index] ^= 2;
            reply[..32].copy_from_slice(&keccak256(&other));
            assert!(checked(&other, &reply).is_err());
        }
    }
}
