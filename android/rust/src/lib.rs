//! The offline signer app's Rust side: words, QR codes, and the wallet that reviews and signs the
//! extension's requests (docs/signer-protocol.md). Only the opt-in local laboratory build includes
//! the separate, chain-31337 signing prototype.

use std::{
    fmt,
    sync::{Arc, Mutex},
};
use winterlock_core::{hex, phrase};
use winterlock_parts::Sender;

uniffi::setup_scaffolding!();

pub mod companion_transfer;
pub mod request;
pub mod typed_data;
pub mod wallet;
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

const LENGTHS: &str = "a recovery phrase has 24 or 12 words";

// --- words ---

/// The 24 words of 32 bytes of entropy, or the 12 words of 16.
#[uniffi::export]
pub fn words_of_seed(seed: Vec<u8>) -> Result<Vec<String>, InputError> {
    let words = if let Ok(seed) = seed.as_slice().try_into() {
        phrase::to_phrase(seed).to_vec()
    } else if let Ok(seed) = seed.as_slice().try_into() {
        phrase::to_phrase_12(seed).to_vec()
    } else {
        return Err(InputError::Words(LENGTHS.into()));
    };
    Ok(words.into_iter().map(String::from).collect())
}

/// The seed of 24 or 12 words as typed (abbreviations of four letters or more, any case,
/// numbering and punctuation), or what is wrong with them. Words only, no hex form.
#[uniffi::export]
pub fn seed_of_words(text: String) -> Result<Vec<u8>, InputError> {
    use phrase::PhraseError::WordCount;
    match phrase::parse(&text) {
        Ok(words) => Ok(phrase::from_words(&words).map_err(words_err)?.to_vec()),
        Err(WordCount(phrase::WORDS_12)) => {
            Ok(phrase::to_seed_12(&text).map_err(words_err)?.to_vec())
        }
        Err(WordCount(got)) => Err(InputError::Words(format!("{LENGTHS}; this has {got}"))),
        Err(e) => Err(words_err(e)),
    }
}

/// Whether `answer` is word `position` (from 1) of `words`, as typed: the backup check.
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

/// The bytes of a CompactSeedQR for 24 or 12 words: the code's byte-mode data itself.
#[uniffi::export]
pub fn seed_of_compact_seed_qr(data: Vec<u8>) -> Result<Vec<u8>, InputError> {
    if !matches!(data.len(), 16 | 32) {
        return Err(InputError::Words(format!(
            "a CompactSeedQR holds 32 bytes for 24 words or 16 for 12; this one holds {}",
            data.len()
        )));
    }
    Ok(data)
}

/// The seed of a standard SeedQR of 24 or 12 words: 96 or 48 digits, each word's number in the
/// list in four.
#[uniffi::export]
pub fn seed_of_seed_qr(digits: String) -> Result<Vec<u8>, InputError> {
    let d = digits.trim();
    if !matches!(d.len(), 48 | 96) || !d.bytes().all(|b| b.is_ascii_digit()) {
        return Err(InputError::Words(
            "a SeedQR holds 96 digits for 24 words or 48 for 12".into(),
        ));
    }
    let list = phrase::wordlist();
    let mut words = vec![""; d.len() / 4];
    for (i, w) in words.iter_mut().enumerate() {
        let n: usize = d[4 * i..4 * i + 4].parse().expect("four digits");
        *w = list.get(n).ok_or_else(|| {
            InputError::Words(format!(
                "word {} of this SeedQR is number {n}; the list has 2048",
                i + 1
            ))
        })?;
    }
    if let Ok(words) = words.as_slice().try_into() {
        Ok(phrase::from_words(words).map_err(words_err)?.to_vec())
    } else {
        let words = words.as_slice().try_into().expect("12 words");
        Ok(phrase::from_words_12(words).map_err(words_err)?.to_vec())
    }
}

/// A fixed public sample. The app can check the native bridge and display
/// a code without accessing private state or accepting external input.
#[uniffi::export]
pub fn diagnostic_code() -> String {
    let mut sample = vec![0x58, 0x80]; // CBOR byte string, 128 bytes
    sample.extend(0..128);
    ur::ur::encode(&sample, &ur::Type::Bytes).to_uppercase()
}

/// A message as an animated QR code. Codes carry no authority.
#[derive(uniffi::Object)]
pub struct QrParts(Mutex<Sender>);

#[uniffi::export]
impl QrParts {
    #[uniffi::constructor]
    pub fn new(message: Vec<u8>) -> Result<Arc<Self>, InputError> {
        let sender = Sender::new(&message).map_err(InputError::Payload)?;
        Ok(Arc::new(Self(Mutex::new(sender))))
    }

    /// The number of fragments before fountain-code redundancy.
    pub fn fragments(&self) -> u32 {
        self.0.lock().unwrap().parts() as u32
    }

    /// The next part's text, in capitals (a QR code's alphanumeric mode).
    pub fn next_part(&self) -> String {
        self.0.lock().unwrap().next_part().expect("a part of an encoder that was made")
    }
}

/// How far an animated code has been read. `of` is 0 before the first part.
#[derive(Clone, Debug, PartialEq, Eq, uniffi::Record)]
pub struct Progress {
    pub have: u32,
    pub of: u32,
    pub done: bool,
}

/// Reads one code after another, in any order, until an animated code is whole.
#[derive(Default, uniffi::Object)]
pub struct Collector(Mutex<winterlock_parts::Collector>);

#[uniffi::export]
impl Collector {
    #[uniffi::constructor]
    pub fn new() -> Arc<Self> {
        Arc::default()
    }

    /// Takes one code's text. Parts of another message start over with it.
    pub fn take(&self, text: String) -> Result<Progress, InputError> {
        let p = self.0.lock().unwrap().take(&text).map_err(InputError::Payload)?;
        Ok(Progress { have: p.have as u32, of: p.of as u32, done: p.done })
    }

    /// The message, once every part is in.
    pub fn message(&self) -> Option<Vec<u8>> {
        self.0.lock().unwrap().message().ok().map(<[u8]>::to_vec)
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
        let long = words_of_seed(vec![0x9e; 32]).unwrap();
        assert_eq!(long.len(), 24);
        assert_eq!(seed_of_words(long.join(" ")).unwrap(), vec![0x9e; 32]);
        assert!(word_matches(long.clone(), 24, long[23].clone()));
        // a changed word fails the checksum at either length, and nothing else is a phrase
        for mut words in [words, long] {
            words[0] = if words[0] == "zoo" { "abandon" } else { "zoo" }.into();
            let swapped = seed_of_words(words.join(" "));
            assert!(swapped.is_err() || swapped.unwrap() != vec![0x9e; words.len() * 4 / 3]);
        }
        for size in [0, 15, 17, 24, 31, 33] {
            assert!(words_of_seed(vec![0; size]).is_err());
        }
        assert!(seed_of_words("9e".repeat(32)).is_err());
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
        // 24 words of zeros end in "art", number 102
        assert_eq!(
            seed_of_seed_qr(format!("{}0102", "0000".repeat(23))).unwrap(),
            vec![0; 32]
        );
        assert!(seed_of_seed_qr("0000".repeat(24)).is_err());
        assert!(seed_of_seed_qr("0000".repeat(18)).is_err());
        // a CompactSeedQR is the bytes themselves
        for size in [16, 32] {
            assert_eq!(
                seed_of_compact_seed_qr(vec![7; size]).unwrap(),
                vec![7; size]
            );
        }
        assert!(seed_of_compact_seed_qr(vec![7; 24]).is_err());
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

    /// winterlock-parts tests the transport itself. This covers the phone's wrapper.
    #[test]
    fn multipart_transport_tolerates_missed_frames() {
        let sample: Vec<u8> = (0..=255).cycle().take(4096).collect();
        let parts = QrParts::new(sample.clone()).unwrap();
        let collector = Collector::new();
        assert!(collector.take("UR:OTHER/AEAE".into()).is_err());
        assert_eq!(collector.message(), None);
        for index in 0..parts.fragments() * 6 {
            let code = parts.next_part();
            assert!(single_part(&code, "bytes").is_err());
            if index % 3 != 0 && collector.take(code).unwrap().done {
                break;
            }
        }
        assert_eq!(collector.message(), Some(sample));
        assert!(QrParts::new(vec![0; request::MAX_BYTES + 1]).is_err());
    }
}
