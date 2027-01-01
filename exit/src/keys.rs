//! The recovery words, read from standard input, and the two keys they give: the ones that the
//! extension (core-wasm, `FlatManagerKey` with the derivation `winterlock.eth/safe-v1`, and
//! `FlatWordsKey`) and the phone (android/rust, `Manager::derive`) make from the same words.

use std::fs::File;
use std::io::{self, IsTerminal, Read, Write};
use std::process::{Command, Stdio};

use winterlock_core::{leansphincs_f, leansphincs160, phrase, slip28};
use winterlock_request::{member, solo_safe};

use crate::abi::{Address, Word};

/// The longest line read: 24 words have at most 8 letters each, and a typed line may carry numbering.
const MAX_LINE: usize = 1024;

/// Fills `bytes` with zeros. The compiler may not drop the write.
pub fn clear(bytes: &mut [u8]) {
    bytes.fill(0);
    core::hint::black_box(bytes);
}

/// The two keys of recovery words. Both clear their secrets when they are dropped.
pub struct Keys {
    /// The words' first key, of the leanSPHINCS-f type: a member is created with it, and it manages
    /// the member until the words are changed.
    pub manager: leansphincs_f::Key,
    /// The words' default key by ERC-8499, of the leanSPHINCS:160-v1 type (experimental: tested,
    /// not proved): the payment key.
    pub pays: leansphincs160::Key,
}

impl Keys {
    /// From one line of 12 or 24 words, typed as the core's phrase parser takes them. A refusal
    /// never repeats a word.
    pub fn from_line(line: &[u8]) -> Result<Keys, String> {
        let text = core::str::from_utf8(line).map_err(|_| "The words are not text.".to_string())?;
        let refused = |e: phrase::PhraseError| match e {
            phrase::PhraseError::WordCount(got) | phrase::PhraseError::WordCountOf { got, .. } => {
                format!("Recovery words are 12 or 24 words on one line. This line has {got}.")
            }
            phrase::PhraseError::UnknownWord { position, .. } => format!("Word {position} is not a word of the BIP-39 English list."),
            phrase::PhraseError::Checksum => "The words do not match their checksum: one of them is wrong, or two are swapped.".into(),
        };
        // as core-wasm's flat_manager_seed: 24 words, or 12
        let master = match phrase::parse(text) {
            Ok(words) => {
                let mut entropy = phrase::from_words(&words).map_err(refused)?;
                let master = slip28::phrase_master(&entropy);
                clear(&mut entropy);
                master
            }
            Err(phrase::PhraseError::WordCount(phrase::WORDS_12)) => {
                let mut entropy = phrase::parse_12(text).and_then(|words| phrase::from_words_12(&words)).map_err(refused)?;
                let master = slip28::phrase_master_12(&entropy);
                clear(&mut entropy);
                master
            }
            Err(e) => return Err(refused(e)),
        }
        .map_err(|e| e.to_string())?;
        Ok(Keys {
            manager: slip28::manager_key(&master, 0, 0).map_err(|e| e.to_string())?,
            pays: slip28::leansphincs160_key(&master, 0, 0).map_err(|e| e.to_string())?,
        })
    }

    /// What a member stores for the payment key: keccak256 of its 40-byte public key.
    pub fn material(&self) -> Word {
        leansphincs160::key_material(&self.pays.public_key())
    }

    /// The member that the first key creates, at the same address on every network.
    pub fn member(&self) -> Result<Address, String> {
        member(&self.manager.public_key()).map_err(Into::into)
    }
}

/// The Safe that a member's wallet sets up for it on the test networks: its own Safe.
pub fn own_safe(member: &Address) -> Address {
    solo_safe(member)
}

/// One line from `input`, without its end, read a byte at a time so that nothing of it stays in a
/// buffer of this program. The caller clears it.
fn line(input: &mut dyn Read) -> io::Result<Vec<u8>> {
    // Its full size from the start: a vector that grows leaves copies behind.
    let mut out = Vec::with_capacity(MAX_LINE);
    let mut byte = [0u8];
    loop {
        match input.read(&mut byte) {
            Ok(1) if byte[0] != b'\n' && out.len() < MAX_LINE => out.push(byte[0]),
            Ok(1) if byte[0] != b'\n' => {
                clear(&mut out);
                return Err(io::Error::other("the line is too long for recovery words"));
            }
            Ok(_) => break,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => (),
            Err(e) => {
                clear(&mut out);
                return Err(e);
            }
        }
    }
    clear(&mut byte);
    Ok(out)
}

/// `stty` on this terminal, best effort: it fails where there is no such program.
fn echo(on: bool) {
    let _ = Command::new("stty").arg(if on { "echo" } else { "-echo" }).stdin(Stdio::inherit()).stdout(Stdio::null()).stderr(Stdio::null()).status();
}

/// The line with the words from standard input. On a terminal it asks for them and switches the
/// echo off while they are typed. The caller clears the line.
pub fn read_words() -> Result<Vec<u8>, String> {
    let typed = io::stdin().is_terminal();
    if typed {
        eprint!("Recovery words (12 or 24, on one line; they are not shown): ");
        let _ = io::stderr().flush();
        echo(false);
    }
    // Standard input opened again as a file has no buffer of the standard library's in between.
    let read = match File::open("/dev/stdin") {
        Ok(mut file) => line(&mut file),
        Err(_) => line(&mut io::stdin().lock()),
    };
    if typed {
        echo(true);
        eprintln!();
    }
    let words = read.map_err(|e| format!("The words could not be read from standard input: {e}"))?;
    if words.iter().all(|b| b.is_ascii_whitespace()) {
        return Err("No recovery words came on standard input. Type them on one line, or pipe them in.".into());
    }
    Ok(words)
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use serde_json::Value;
    use winterlock_core::derive::STATELESS_F_B;
    use winterlock_core::hex::{encode, h32};

    pub const ABANDON_24: &str = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon \
                                  abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon art";
    pub const ABANDON_12: &str = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about";

    /// The key of a seed of the first key's type, made as the core makes it.
    fn first_key(seed: &str) -> [u8; 32] {
        leansphincs_f::Key::new(&h32(seed), STATELESS_F_B, leansphincs_f::DEFAULT_KEPT_LEVEL).unwrap().public_key()
    }

    /// The first key's seeds are the ones core/tests/slip28.rs holds for these two phrases (a few
    /// lines of Python over `hmac` and `hashlib` made them). The payment key of the 24 words is
    /// the ERC's own vector for them (core/tests/vectors/slip28_leansphincs160.json, made by
    /// upstream's reference signer).
    #[test]
    fn the_keys_of_known_words() {
        let long = Keys::from_line(ABANDON_24.as_bytes()).unwrap();
        assert_eq!(long.manager.public_key(), first_key("d5c5e3074ec68edce7987905c7dd27140319a0f693a7825a113da63656759769"));
        let vectors: Value = serde_json::from_str(include_str!("../../core/tests/vectors/slip28_leansphincs160.json")).unwrap();
        let entry = vectors["vectors"].as_array().unwrap().iter().find(|v| v["mnemonic"] == ABANDON_24).unwrap();
        let path = serde_json::json!(["SLIP-0028", "60", "0", "default", "leanSPHINCS:160-v1", "0"]);
        let case = entry["cases"].as_array().unwrap().iter().find(|c| c["path"] == path).unwrap();
        assert_eq!(encode(&long.pays.public_key()), case["public_key"].as_str().unwrap());
        assert_eq!(long.material(), winterlock_core::keccak::keccak256(&long.pays.public_key()));

        let short = Keys::from_line(ABANDON_12.as_bytes()).unwrap();
        assert_eq!(short.manager.public_key(), first_key("bb9cc1a3cb5c1c72fd996c6f077cdb9f3beb61cea81b04fed69d95e2e21ea5c5"));
        assert_ne!(short.material(), long.material());
        // the member and its Safe follow from the first key alone
        assert_eq!(long.member().unwrap(), member(&long.manager.public_key()).unwrap());
        assert_ne!(long.member().unwrap(), short.member().unwrap());
        assert_eq!(own_safe(&long.member().unwrap()), solo_safe(&long.member().unwrap()));
    }

    /// The same two keys as the extension's bindings give for a seed: `Derivation::Slip28` for the
    /// first key (core-wasm, `FlatManagerKey::from_seed_versioned`) and the default key of the
    /// master node (`FlatWordsKey::from_seed`).
    #[test]
    fn the_keys_are_the_extensions() {
        use winterlock_core::derive::erc8499::Derivation;
        let entropy = [7u8; 16];
        let words = phrase::to_phrase_12(&entropy).join(" ");
        let keys = Keys::from_line(words.as_bytes()).unwrap();
        let derivation = Derivation::from_id("erc8499:899c3000c277870836e9985f36102da250c09cb4:winterlock.eth/safe-v1").unwrap();
        assert_eq!(keys.manager.public_key(), derivation.phrase_key_12(&entropy).unwrap().public_key());
        let master = slip28::phrase_master_12(&entropy).unwrap();
        assert_eq!(keys.pays.public_key(), slip28::leansphincs160_key(&master, 0, 0).unwrap().public_key());
    }

    #[test]
    fn words_as_typed() {
        let keys = Keys::from_line(ABANDON_12.as_bytes()).unwrap();
        let typed = " 1. Abandon 2. abandon, abandon;abandon  abandon abandon abandon abandon abandon abandon abandon ABOUT \r";
        assert_eq!(Keys::from_line(typed.as_bytes()).unwrap().manager.public_key(), keys.manager.public_key());
    }

    /// A refusal names the problem and the place, never a word.
    #[test]
    fn refusals_repeat_no_word() {
        let refusal = |line: &str| Keys::from_line(line.as_bytes()).err().unwrap();
        assert_eq!(refusal("abandon abandon"), "Recovery words are 12 or 24 words on one line. This line has 2.");
        assert_eq!(refusal(""), "Recovery words are 12 or 24 words on one line. This line has 0.");
        let wrong = ABANDON_12.replacen("abandon", "secretword", 1);
        assert_eq!(refusal(&wrong), "Word 1 is not a word of the BIP-39 English list.");
        let swapped = ABANDON_12.replace("about", "abandon");
        assert!(refusal(&swapped).starts_with("The words do not match their checksum"));
        assert!(refusal(&ABANDON_24.replace("art", "abandon")).starts_with("The words do not match their checksum"));
        assert_eq!(Keys::from_line(&[0xff, 0xfe]).err().unwrap(), "The words are not text.");
    }

    #[test]
    fn one_line_is_read() {
        let mut input: &[u8] = b"one two three\nfour";
        assert_eq!(line(&mut input).unwrap(), b"one two three");
        let mut input: &[u8] = b"no end";
        assert_eq!(line(&mut input).unwrap(), b"no end");
        let mut input: &[u8] = &[b'a'; MAX_LINE + 1];
        assert!(line(&mut input).is_err());
        let mut long = vec![b'a'; MAX_LINE];
        long.push(b'\n');
        assert_eq!(line(&mut long.as_slice()).unwrap().len(), MAX_LINE);
    }

    #[test]
    fn clearing() {
        let mut secret = [7u8; 16];
        clear(&mut secret);
        assert_eq!(secret, [0; 16]);
    }
}
