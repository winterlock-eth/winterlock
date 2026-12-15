//! Offline input and QR helpers for Android diagnostics. Only the opt-in local
//! laboratory build includes the separate, chain-31337 signing prototype.

use std::{
    fmt,
    sync::{Arc, Mutex},
};
use winterlock_core::{hex, phrase};

uniffi::setup_scaffolding!();

#[cfg(not(target_os = "android"))]
pub mod companion_message;
pub mod companion_transfer;
pub use companion_transfer::TransferReview;
#[cfg(any(not(target_os = "android"), feature = "flat-prototype"))]
pub use companion_transfer::flat_review;

#[cfg(feature = "flat-prototype")]
mod flat_prototype;
#[cfg(feature = "flat-prototype")]
pub use flat_prototype::*;
#[cfg(feature = "flat-prototype")]
mod flat_manager;
#[cfg(feature = "flat-prototype")]
pub use flat_manager::*;

/// Bytes of the payload in each part of an animated QR code: with the part's header and
/// bytewords' two letters a byte, about 470 characters, a QR code of version 13 to 15.
pub const FRAGMENT_BYTES: usize = 200;

/// Why something was refused, in words for the screen.
#[derive(Debug, uniffi::Error)]
#[uniffi(flat_error)]
pub enum InputError {
    /// The words as typed: which word, or the checksum.
    Words(String),
    /// A QR code's payload.
    Payload(String),
}

impl fmt::Display for InputError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            InputError::Words(m) | InputError::Payload(m) => f.write_str(m),
        }
    }
}

fn words_err(e: phrase::PhraseError) -> InputError {
    InputError::Words(e.to_string())
}

fn seed16(seed: &[u8]) -> Result<[u8; 16], InputError> {
    seed.try_into()
        .map_err(|_| InputError::Words("a 12-word phrase holds 16 bytes".into()))
}

// --- words ---

/// The 12 words of 16 bytes of entropy.
#[uniffi::export]
pub fn words_of_seed(seed: Vec<u8>) -> Result<Vec<String>, InputError> {
    Ok(phrase::to_phrase_12(&seed16(&seed)?)
        .iter()
        .map(|w| w.to_string())
        .collect())
}

/// The 16-byte seed of 12 words as typed (abbreviations of four letters or more, any case,
/// numbering and punctuation), or what is wrong with them.
#[uniffi::export]
pub fn seed_of_words(text: String) -> Result<Vec<u8>, InputError> {
    Ok(phrase::to_seed_12(&text).map_err(words_err)?.to_vec())
}

/// Whether `answer` is word `position` (1 to 12) of `words`, as typed: the backup check.
#[uniffi::export]
pub fn word_matches(words: Vec<String>, position: u32, answer: String) -> bool {
    position >= 1
        && phrase::matches(
            &words.iter().map(String::as_str).collect::<Vec<_>>(),
            position as usize,
            &answer,
        )
}

/// The list's words that start with `prefix`, at most `limit`, for typing help.
#[uniffi::export]
pub fn words_starting(prefix: String, limit: u32) -> Vec<String> {
    let p = prefix.trim().to_lowercase();
    if p.is_empty() {
        return Vec::new();
    }
    phrase::wordlist()
        .iter()
        .filter(|w| w.starts_with(&p))
        .take(limit as usize)
        .map(|w| w.to_string())
        .collect()
}

/// The 16 bytes of a CompactSeedQR for 12 words: the code's byte-mode data itself.
#[uniffi::export]
pub fn seed_of_compact_seed_qr(data: Vec<u8>) -> Result<Vec<u8>, InputError> {
    if data.len() != 16 {
        return Err(InputError::Words(format!(
            "a CompactSeedQR of 12 words holds 16 bytes; this one holds {}",
            data.len()
        )));
    }
    Ok(data)
}

/// The 16-byte seed of a standard SeedQR of 12 words: 48 digits, each word's number in the list
/// in four.
#[uniffi::export]
pub fn seed_of_seed_qr(digits: String) -> Result<Vec<u8>, InputError> {
    let d = digits.trim();
    if d.len() != 48 || !d.bytes().all(|b| b.is_ascii_digit()) {
        return Err(InputError::Words(
            "a SeedQR of 12 words holds 48 digits".into(),
        ));
    }
    let list = phrase::wordlist();
    let mut words = [""; phrase::WORDS_12];
    for (i, w) in words.iter_mut().enumerate() {
        let n: usize = d[4 * i..4 * i + 4].parse().expect("four digits");
        *w = list.get(n).ok_or_else(|| {
            InputError::Words(format!(
                "word {} of this SeedQR is number {n}; the list has 2048",
                i + 1
            ))
        })?;
    }
    Ok(phrase::from_words_12(&words).map_err(words_err)?.to_vec())
}

/// A fixed public sample. The app can check the native bridge and display
/// a code without accessing private state or accepting external input.
#[uniffi::export]
pub fn diagnostic_code() -> String {
    let mut sample = vec![0x58, 0x80]; // CBOR byte string, 128 bytes
    sample.extend(0..128);
    ur::ur::encode(&sample, &ur::Type::Bytes).to_uppercase()
}

/// Multipart transport for an already encoded CBOR byte string. Codes carry
/// no authority. The diagnostic activity never passes user data here.
#[derive(uniffi::Object)]
pub struct QrParts {
    encoder: Mutex<ur::Encoder<'static>>,
}

#[uniffi::export]
impl QrParts {
    #[uniffi::constructor]
    pub fn new(cbor: Vec<u8>) -> Result<Arc<Self>, InputError> {
        let encoder = ur::Encoder::new(&cbor, FRAGMENT_BYTES, "bytes")
            .map_err(|e| InputError::Payload(e.to_string()))?;
        Ok(Arc::new(Self {
            encoder: Mutex::new(encoder),
        }))
    }

    /// The number of fragments before fountain-code redundancy.
    pub fn fragments(&self) -> u32 {
        self.encoder.lock().unwrap().fragment_count() as u32
    }

    /// The next part's text, in capitals (a QR code's alphanumeric mode).
    pub fn next_part(&self) -> String {
        self.encoder
            .lock()
            .unwrap()
            .next_part()
            .expect("a part of an encoder that was made")
            .to_uppercase()
    }
}

// --- helpers ---

/// The payload of a one-part UR of `ur_type`.
pub fn single_part(text: &str, ur_type: &str) -> Result<Vec<u8>, InputError> {
    let t = text.trim().to_ascii_lowercase();
    let prefix = format!("ur:{ur_type}/");
    if !t.starts_with(&prefix) {
        return Err(InputError::Payload(format!(
            "this QR code isn't a {ur_type}"
        )));
    }
    match ur::ur::decode(&t) {
        Ok((ur::ur::Kind::SinglePart, data)) => Ok(data),
        Ok((ur::ur::Kind::MultiPart, _)) => {
            Err(InputError::Payload("expected a single QR code".into()))
        }
        Err(e) => Err(InputError::Payload(format!(
            "the QR code's text is damaged: {e}"
        ))),
    }
}

/// An address with EIP-55's checksum capitals.
pub fn checksummed(a: &[u8; 20]) -> String {
    let lower = hex::encode(a);
    let h = winterlock_core::keccak::keccak256(lower.as_bytes());
    let mut out = String::from("0x");
    for (i, c) in lower.chars().enumerate() {
        let nibble = (h[i / 2] >> (if i % 2 == 0 { 4 } else { 0 })) & 0xf;
        out.push(if c.is_ascii_alphabetic() && nibble >= 8 {
            c.to_ascii_uppercase()
        } else {
            c
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn words_round_trip_and_check() {
        let words = words_of_seed(vec![0x9e; 16]).unwrap();
        assert_eq!(words.len(), 12);
        assert_eq!(seed_of_words(words.join(" ")).unwrap(), vec![0x9e; 16]);
        assert!(word_matches(words.clone(), 3, words[2][..4].to_uppercase()));
        assert!(!word_matches(words.clone(), 3, words[3].clone()) || words[2] == words[3]);
        assert!(
            seed_of_words("abandon abandon".into())
                .unwrap_err()
                .to_string()
                .contains("12 words")
        );
        assert_eq!(words_starting("zo".into(), 5), vec!["zone", "zoo"]);
        assert!(words_of_seed(vec![0; 32]).is_err());
    }

    #[test]
    fn seed_qrs() {
        // "abandon" 11 times and "about": numbers 0 and 3
        assert_eq!(
            seed_of_seed_qr(format!("{}0003", "0000".repeat(11))).unwrap(),
            vec![0; 16]
        );
        // the checksum still counts: "abandon" 12 times is no phrase
        assert!(seed_of_seed_qr("0000".repeat(12)).is_err());
        assert!(seed_of_seed_qr(format!("{}2048", "0000".repeat(11))).is_err());
        assert!(seed_of_seed_qr("0000".repeat(24)).is_err());
        // a CompactSeedQR is the 16 bytes themselves
        assert_eq!(seed_of_compact_seed_qr(vec![7; 16]).unwrap(), vec![7; 16]);
    }

    #[test]
    fn eip55() {
        // EIP-55's own examples
        let a: [u8; 20] = hex::decode_array("5aaeb6053f3e94c9b9a09f33669435e7ef1beaed").unwrap();
        assert_eq!(
            checksummed(&a),
            "0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAed"
        );
        let b: [u8; 20] = hex::decode_array("fb6916095ca1df60bb79ce92ce3ea74c37c5d359").unwrap();
        assert_eq!(
            checksummed(&b),
            "0xfB6916095ca1df60bB79Ce92cE3Ea74c37c5d359"
        );
    }

    #[test]
    fn diagnostic_code_matches_the_independent_qr_fixture() {
        let text = diagnostic_code();
        assert_eq!(text, include_str!("../fixtures/diagnostic.txt").trim());
        let decoded = single_part(&text, "bytes").unwrap();
        assert_eq!(decoded[..2], [0x58, 0x80]);
        assert_eq!(decoded[2..], (0..128).collect::<Vec<_>>());
        assert!(single_part(&text, "other").is_err());
        assert!(single_part(&text[..text.len() - 2], "bytes").is_err());
    }

    #[test]
    fn multipart_transport_tolerates_missed_frames() {
        let mut sample = vec![0x59, 0x10, 0x00];
        sample.extend((0..=255).cycle().take(4096));
        let parts = QrParts::new(sample.clone()).unwrap();
        let mut decoder = ur::Decoder::default();
        for index in 0..parts.fragments() * 6 {
            let code = parts.next_part();
            assert!(single_part(&code, "bytes").is_err());
            if index % 3 != 0 {
                decoder.receive(&code.to_ascii_lowercase()).unwrap();
                if decoder.complete() {
                    break;
                }
            }
        }
        assert_eq!(decoder.message().unwrap(), Some(sample));
    }
}
