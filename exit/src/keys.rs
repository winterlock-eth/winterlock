//! The recovery words, read from standard input, and the two keys they give: the ones that the
//! extension (core-wasm, `FlatManagerKey` with the derivation `winterlock.eth/safe-v1`, and
//! `FlatWordsKey`) and the phone (android/rust, `Manager::derive`) make from the same words.

use std::fs::{File, OpenOptions};
use std::io::{self, IsTerminal, Read, Write};
use std::process::{Command, Stdio};

use winterlock_core::{leansphincs_f, leansphincs160, phrase, slip28};
use winterlock_request::{member, solo_safe};

use crate::abi::{Address, Word};

/// The most bytes that are kept as recovery words: 24 words have at most 8 letters each, and a
/// typed text may carry numbering, commas and line ends.
const MAX_TEXT: usize = 1024;
/// The most bytes that are taken from a terminal after the first line before the tool gives up.
const MAX_WAITING: usize = 1 << 20;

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
    /// From all the text that came as recovery words: exactly one phrase of 12 or 24 words, on
    /// one line or on several, typed as the core's phrase parser takes them. More words than
    /// one phrase are refused: the first 12 of them are never taken alone. A refusal never
    /// repeats a word.
    pub fn from_text(text: &[u8]) -> Result<Keys, String> {
        let text = core::str::from_utf8(text).map_err(|_| "The words are not text.".to_string())?;
        let refused = |e: phrase::PhraseError| match e {
            phrase::PhraseError::WordCount(got) | phrase::PhraseError::WordCountOf { got, .. } => {
                format!("Recovery words are 12 or 24 words. {got} came, on all lines together. None of them is used.")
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

/// Takes bytes from `input` into `text`, a byte at a time so that nothing of them stays in a
/// buffer of this program: up to the end of a line if `line`, else up to the end of the input (on
/// a terminal that does not wait: until nothing is waiting). Whether all of it fitted: bytes past
/// `MAX_TEXT` are dropped, and after `most` bytes the reading stops. The caller clears `text`.
fn take(input: &mut dyn Read, text: &mut Vec<u8>, line: bool, most: usize) -> io::Result<bool> {
    let mut byte = [0u8];
    let mut taken = 0usize;
    let mut fitted = true;
    while taken < most {
        match input.read(&mut byte) {
            Ok(0) => break,
            Ok(_) => {
                taken += 1;
                if text.len() < MAX_TEXT {
                    text.push(byte[0]);
                } else {
                    fitted = false;
                }
                if line && byte[0] == b'\n' {
                    break;
                }
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => (),
            Err(e) => {
                clear(&mut byte);
                return Err(e);
            }
        }
    }
    clear(&mut byte);
    Ok(fitted && taken < most)
}

/// Standard input, opened again as a file where that works: such a file has no buffer of the
/// standard library's in between.
fn input() -> Box<dyn Read> {
    match File::open("/dev/stdin") {
        Ok(file) => Box::new(file),
        Err(_) => Box::new(io::stdin()),
    }
}

/// `stty` on a terminal: what it printed, if it ran and succeeded. The terminal is the one of
/// standard input, or the one given.
fn stty(terminal: Option<&File>, args: &[&str]) -> Option<String> {
    let input = match terminal {
        Some(terminal) => Stdio::from(terminal.try_clone().ok()?),
        None => Stdio::inherit(),
    };
    let output = Command::new("stty").args(args).stdin(input).stderr(Stdio::null()).output().ok()?;
    output.status.success().then(|| String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Whether `stty -a` says that a setting is off: it lists it as `-name` then, and as `name` when
/// it is on.
fn is_off(settings: &str, name: &str) -> bool {
    let names = || settings.split(|c: char| c.is_whitespace() || c == ';');
    names().any(|listed| listed.strip_prefix('-') == Some(name)) && !names().any(|listed| listed == name)
}

/// Sets a terminal to give what is waiting in it without a wait for the end of a line, and for
/// no longer than `tenths` of a second without a key. The keys that stop a program are plain
/// bytes meanwhile: a stop in this state would leave the terminal in it. Whether the terminal
/// says that it is so now.
fn no_line_mode(terminal: Option<&File>, tenths: &str) -> bool {
    stty(terminal, &["-icanon", "-isig", "min", "0", "time", tenths]).is_some() && stty(terminal, &["-a"]).is_some_and(|settings| is_off(&settings, "icanon"))
}

const NO_ECHO_OFF: &str = "The terminal's echo could not be switched off, so the recovery words would show on the screen while you type them. \
                           No words were read. The tool switches the echo off with the program stty, which is missing or failed here. \
                           Install stty, or give the words from a file: winterlock-exit COMMAND < FILE";
const NOT_TAKEN: &str = "The terminal could not be set to give what was typed after the first line, so text may be left waiting in it. \
                         The words that were read are not used. Give the words from a file instead: winterlock-exit COMMAND < FILE";

/// A pasted text may come between these marks (a terminal's "bracketed paste"). They are no words.
const PASTE_MARKS: [&[u8]; 2] = [b"\x1b[200~", b"\x1b[201~"];

fn without_paste_marks(text: &mut [u8]) {
    for mark in PASTE_MARKS {
        let mut at = 0;
        while at + mark.len() <= text.len() {
            if &text[at..at + mark.len()] == mark {
                text[at..at + mark.len()].fill(b' ');
            }
            at += 1;
        }
    }
}

/// The words as typed or pasted on a terminal. The echo is off while they come, and that is
/// checked: without it nothing is read. After the first line, everything that is still waiting in
/// the terminal is taken too, before the echo comes back: a text pasted with a line break in it
/// would otherwise go on to the shell, which shows it, runs it as a command and keeps it in its
/// history.
fn typed() -> Result<Vec<u8>, String> {
    // The settings as they are, to put back afterwards.
    let saved = stty(None, &["-g"]).map(|settings| settings.trim().to_string()).filter(|settings| !settings.is_empty()).ok_or(NO_ECHO_OFF)?;
    let restore = || drop(stty(None, &[&saved]));
    if stty(None, &["-echo"]).is_none() || !stty(None, &["-a"]).is_some_and(|settings| is_off(&settings, "echo")) {
        restore();
        return Err(NO_ECHO_OFF.into());
    }
    eprint!("Recovery words (12 or 24, then Enter; they are not shown): ");
    let _ = io::stderr().flush();
    let mut input = input();
    let mut text = Vec::with_capacity(MAX_TEXT);
    let first = take(&mut *input, &mut text, true, MAX_WAITING);
    // No waiting for a whole line from here on: a read gives what is there, or nothing after a
    // fifth of a second without a key.
    let taking = no_line_mode(None, "2");
    let rest = if taking { take(&mut *input, &mut text, false, MAX_WAITING) } else { Ok(true) };
    restore();
    eprintln!();
    let fitted = match (first, rest) {
        (Ok(first), Ok(rest)) if taking => first && rest,
        (Ok(_), Ok(_)) => {
            clear(&mut text);
            return Err(NOT_TAKEN.into());
        }
        (Err(e), _) | (_, Err(e)) => {
            clear(&mut text);
            return Err(format!("The words could not be read from the terminal: {e}"));
        }
    };
    if !fitted {
        clear(&mut text);
        return Err(TOO_MUCH.into());
    }
    without_paste_marks(&mut text);
    Ok(text)
}

const TOO_MUCH: &str = "More text came than recovery words have. None of it is used.";

/// The words from a file or a pipe: all of standard input.
fn piped() -> Result<Vec<u8>, String> {
    let mut text = Vec::with_capacity(MAX_TEXT);
    match take(&mut *input(), &mut text, false, MAX_TEXT + 1) {
        Ok(true) => Ok(text),
        Ok(false) => {
            clear(&mut text);
            Err(TOO_MUCH.into())
        }
        Err(e) => {
            clear(&mut text);
            Err(format!("The words could not be read from standard input: {e}"))
        }
    }
}

/// All the text with the words from standard input: every line of it, for `Keys::from_text`. On a
/// terminal the tool asks for them and the echo is off while they are typed. The caller clears
/// the text.
pub fn read_words() -> Result<Vec<u8>, String> {
    let mut text = if io::stdin().is_terminal() { typed()? } else { piped()? };
    if text.iter().all(|b| b.is_ascii_whitespace()) {
        clear(&mut text);
        return Err("No recovery words came on standard input. Type them when the tool asks, or give them from a file.".into());
    }
    Ok(text)
}

const NO_TERMINAL: &str = "There is no terminal to ask on before signing. Read the plan above. If it is what you want, run the command again with --yes. Nothing is signed.";

const NOT_EMPTIED: &str = "The tool could not throw away what was typed before the question, so an answer from before the plan was shown could count. \
                           Nothing is signed. The tool does this with the program stty, which is missing or failed here. \
                           Install stty, or run the command again with --yes when the plan above is what you want.";

/// Throws away what is waiting in the terminal's input. Whether anything was.
fn discard(terminal: &mut File) -> Result<bool, String> {
    let saved = stty(Some(terminal), &["-g"]).map(|settings| settings.trim().to_string()).filter(|settings| !settings.is_empty()).ok_or(NOT_EMPTIED)?;
    let mut any = None;
    // A read gives what is there, or nothing at once.
    if no_line_mode(Some(terminal), "0") {
        let mut byte = [0u8];
        let mut taken = 0usize;
        any = loop {
            match terminal.read(&mut byte) {
                Ok(0) => break Some(taken > 0),
                Ok(_) if taken < MAX_WAITING => taken += 1,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => (),
                _ => break None,
            }
        };
        // It may have been a word that came late.
        clear(&mut byte);
    }
    drop(stty(Some(terminal), &[&saved]));
    any.ok_or_else(|| NOT_EMPTIED.into())
}

/// Asks on the terminal whether to sign, and reads the answer there: not from standard input,
/// which may hold the words. `plan` is what was just printed on standard error. Only an answer
/// that is typed after the question counts: what waits in the terminal when the question comes
/// was typed before the plan could be read, and it is thrown away. An error where there is no
/// terminal to ask on.
pub fn ask_to_sign(plan: &str) -> Result<bool, String> {
    let mut terminal = OpenOptions::new().read(true).write(true).open("/dev/tty").map_err(|_| NO_TERMINAL)?;
    let asked = |e: io::Error| format!("The question before signing could not be asked on the terminal: {e}. Nothing is signed.");
    // Where standard error goes elsewhere, the one who answers has not seen the plan yet.
    if !io::stderr().is_terminal() {
        writeln!(terminal, "{plan}").map_err(asked)?;
    }
    if discard(&mut terminal)? {
        writeln!(terminal, "What was typed before the question is not taken.").map_err(asked)?;
    }
    write!(terminal, "Sign this? Type yes and press Enter. Anything else stops here, and nothing is signed: ").and_then(|()| terminal.flush()).map_err(asked)?;
    let mut answer = Vec::new();
    take(&mut terminal, &mut answer, true, MAX_TEXT).map_err(asked)?;
    Ok(String::from_utf8_lossy(&answer).trim() == "yes")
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
        let long = Keys::from_text(ABANDON_24.as_bytes()).unwrap();
        assert_eq!(long.manager.public_key(), first_key("d5c5e3074ec68edce7987905c7dd27140319a0f693a7825a113da63656759769"));
        let vectors: Value = serde_json::from_str(include_str!("../../core/tests/vectors/slip28_leansphincs160.json")).unwrap();
        let entry = vectors["vectors"].as_array().unwrap().iter().find(|v| v["mnemonic"] == ABANDON_24).unwrap();
        let path = serde_json::json!(["SLIP-0028", "60", "0", "default", "leanSPHINCS:160-v1", "0"]);
        let case = entry["cases"].as_array().unwrap().iter().find(|c| c["path"] == path).unwrap();
        assert_eq!(encode(&long.pays.public_key()), case["public_key"].as_str().unwrap());
        assert_eq!(long.material(), winterlock_core::keccak::keccak256(&long.pays.public_key()));

        let short = Keys::from_text(ABANDON_12.as_bytes()).unwrap();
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
        let keys = Keys::from_text(words.as_bytes()).unwrap();
        let derivation = Derivation::from_id("erc8499:899c3000c277870836e9985f36102da250c09cb4:winterlock.eth/safe-v1").unwrap();
        assert_eq!(keys.manager.public_key(), derivation.phrase_key_12(&entropy).unwrap().public_key());
        let master = slip28::phrase_master_12(&entropy).unwrap();
        assert_eq!(keys.pays.public_key(), slip28::leansphincs160_key(&master, 0, 0).unwrap().public_key());
    }

    #[test]
    fn words_as_typed() {
        let keys = Keys::from_text(ABANDON_12.as_bytes()).unwrap();
        let typed = " 1. Abandon 2. abandon, abandon;abandon  abandon abandon abandon abandon abandon abandon abandon ABOUT \r";
        assert_eq!(Keys::from_text(typed.as_bytes()).unwrap().manager.public_key(), keys.manager.public_key());
    }

    /// A refusal names the problem and the place, never a word.
    #[test]
    fn refusals_repeat_no_word() {
        let refusal = |text: &str| Keys::from_text(text.as_bytes()).err().unwrap();
        assert_eq!(refusal("abandon abandon"), "Recovery words are 12 or 24 words. 2 came, on all lines together. None of them is used.");
        assert!(refusal("").contains("0 came"));
        let wrong = ABANDON_12.replacen("abandon", "secretword", 1);
        assert_eq!(refusal(&wrong), "Word 1 is not a word of the BIP-39 English list.");
        let swapped = ABANDON_12.replace("about", "abandon");
        assert!(refusal(&swapped).starts_with("The words do not match their checksum"));
        assert!(refusal(&ABANDON_24.replace("art", "abandon")).starts_with("The words do not match their checksum"));
        assert_eq!(Keys::from_text(&[0xff, 0xfe]).err().unwrap(), "The words are not text.");
    }

    /// 24 words whose first 12 are a phrase of their own: the 12 test words, then the 12 that
    /// their bits and zeros give.
    pub fn starts_with_a_phrase() -> String {
        let short = phrase::from_words_12(&phrase::parse_12(ABANDON_12).unwrap()).unwrap();
        let mut entropy = [0u8; 32];
        entropy[..16].copy_from_slice(&short);
        // The 12 words are these 128 bits and 4 bits of their checksum: the first 132 bits of the 24.
        let long = (0..16u8).find_map(|check| {
            entropy[16] = check << 4;
            let long = phrase::to_phrase(&entropy);
            (long[..12].join(" ") == ABANDON_12).then_some(long)
        });
        long.unwrap().join(" ")
    }

    /// Words on several lines are one phrase, and never more than one: 24 words pasted as two
    /// lines of 12 give the keys of the 24, also where the first line is a phrase of its own.
    #[test]
    fn all_lines_are_one_phrase() {
        let keys = |text: &str| Keys::from_text(text.as_bytes()).map(|keys| keys.manager.public_key());
        let short = keys(ABANDON_12).unwrap();
        // 12 words broken in two, with an empty line first and a line end after them
        let (first, second) = ABANDON_12.split_at(ABANDON_12.match_indices(' ').nth(5).unwrap().0);
        assert_eq!(keys(&format!("\n{first}\n{second}\n")).unwrap(), short);
        assert_eq!(keys(&format!("{first}\r\n{second}\r\n")).unwrap(), short);

        let long = starts_with_a_phrase();
        let words: Vec<&str> = long.split(' ').collect();
        let lines = format!("{}\n{}\n", words[..12].join(" "), words[12..].join(" "));
        // the first line alone would pass as 12 words
        assert_eq!(keys(lines.lines().next().unwrap()).unwrap(), short);
        assert_eq!(keys(&lines).unwrap(), keys(&long).unwrap());
        assert_ne!(keys(&lines).unwrap(), short);

        // 12 good words and anything after them: refused, with the count and no word
        for more in ["\nabandon", "\necho leaked", " zoo"] {
            let refused = keys(&format!("{ABANDON_12}{more}")).unwrap_err();
            assert!(refused.starts_with("Recovery words are 12 or 24 words. 1"), "{refused}");
            assert!(!refused.contains("abandon") && !refused.contains("leaked") && !refused.contains("zoo"), "{refused}");
        }
        // two phrases of 12 are 24 words, and not a phrase of 24
        assert!(keys(&format!("{ABANDON_12}\n{ABANDON_12}")).unwrap_err().contains("checksum"));
    }

    /// Reading takes a line or everything, keeps at most `MAX_TEXT` bytes and says when more came.
    #[test]
    fn text_is_taken_by_the_line_or_whole() {
        let mut input: &[u8] = b"one two three\nfour\nfive";
        let mut text = Vec::new();
        assert!(take(&mut input, &mut text, true, MAX_WAITING).unwrap());
        assert_eq!(text, b"one two three\n");
        // the rest of the input, with its line ends
        assert!(take(&mut input, &mut text, false, MAX_WAITING).unwrap());
        assert_eq!(text, b"one two three\nfour\nfive");

        let mut text = Vec::new();
        assert!(take(&mut &[b'a'; MAX_TEXT][..], &mut text, false, MAX_TEXT + 1).unwrap());
        assert_eq!(text.len(), MAX_TEXT);
        // one byte more: not all of it fitted, and reading stopped there
        let long = [b'a'; MAX_TEXT + 500];
        let mut input = &long[..];
        let mut text = Vec::new();
        assert!(!take(&mut input, &mut text, false, MAX_TEXT + 1).unwrap());
        assert_eq!((text.len(), input.len()), (MAX_TEXT, 499));
        // from a terminal everything that waits is taken, and only the start is kept
        let mut input = &long[..];
        let mut text = Vec::new();
        assert!(!take(&mut input, &mut text, false, MAX_WAITING).unwrap());
        assert_eq!((text.len(), input.len()), (MAX_TEXT, 0));
    }

    /// `stty -a` as GNU and BSD print it, with the echo off and on.
    #[test]
    fn the_echo_setting_is_read_from_stty() {
        let gnu = "speed 38400 baud; rows 24; columns 80; line = 0;\nisig icanon iexten -echo echoe echok -echonl -noflsh -xcase -tostop -echoprt echoctl echoke -flusho -extproc";
        let bsd = "speed 9600 baud; 24 rows; 80 columns;\nlflags: icanon isig iexten -echo echoe -echok echoke -echonl echoctl\n\t-echoprt -altwerase";
        let echo_is_off = |settings: &str| is_off(settings, "echo");
        assert!(echo_is_off(gnu) && echo_is_off(bsd));
        assert!(!echo_is_off(&gnu.replace("-echo echoe", "echo echoe")) && !echo_is_off(&bsd.replace("-echo echoe", "echo echoe")));
        assert!(!echo_is_off("") && !echo_is_off("stty: standard input: Inappropriate ioctl for device"));
        // and the same for the mode that waits for the end of a line
        assert!(!is_off(gnu, "icanon") && !is_off(bsd, "icanon") && !is_off(gnu, "isig"));
        assert!(is_off(&gnu.replace("isig icanon", "-isig -icanon"), "icanon") && is_off(&bsd.replace("icanon isig", "-icanon -isig"), "icanon"));
        // a name is the whole name: -echonl says nothing about echo
        assert!(!is_off("icanon echo -echonl -echoprt", "echo"));
    }

    #[test]
    fn paste_marks_are_no_words() {
        let mut text = format!("\x1b[200~{ABANDON_12}\x1b[201~\n").into_bytes();
        without_paste_marks(&mut text);
        assert!(!text.contains(&0x1b));
        let keys = Keys::from_text(&text).unwrap();
        assert_eq!(keys.manager.public_key(), Keys::from_text(ABANDON_12.as_bytes()).unwrap().manager.public_key());
    }

    #[test]
    fn clearing() {
        let mut secret = [7u8; 16];
        clear(&mut secret);
        assert_eq!(secret, [0; 16]);
    }
}
