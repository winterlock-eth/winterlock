//! Signer requests and replies as animated `ur:bytes` QR codes (docs/signer-protocol.md,
//! Transport). A code carries a CBOR byte string, in parts of a fountain code. Reading one back
//! says nothing about who made it.

pub type R<T> = Result<T, String>;

/// Payload bytes in each part: about 470 characters, a QR code of version 13 to 15.
pub const FRAGMENT_BYTES: usize = 200;
/// The longest message either way. A test compares it with the vectors file.
pub const MAX_BYTES: usize = 24_576;
/// The byte string's header at that length: 0x59 and two length bytes.
const HEADER: usize = 3;
const MAX_PARTS: usize = (MAX_BYTES + HEADER).div_ceil(FRAGMENT_BYTES);
/// A part's own CBOR around its payload: an array of four numbers and a byte string.
const PART_HEADER: usize = 1 + 4 * 5 + 2;
/// Different codes one scan takes, over 40 minutes at four a second.
const MAX_CODES: usize = 10_000;
const CHECKSUM: usize = 4;

fn wrap(message: &[u8]) -> Vec<u8> {
    let n = message.len();
    let mut out = match n {
        0..=23 => vec![0x40 | n as u8],
        24..=255 => vec![0x58, n as u8],
        _ => vec![0x59, (n >> 8) as u8, n as u8],
    };
    out.extend_from_slice(message);
    out
}

/// The contents of exactly one byte string with the shortest header.
fn unwrap(cbor: &[u8]) -> Option<Vec<u8>> {
    let header = match *cbor.first()? {
        0x40..=0x57 => 1,
        0x58 => 2,
        0x59 => 3,
        _ => return None,
    };
    let message = cbor.get(header..)?;
    (message.len() <= MAX_BYTES && wrap(message) == cbor).then(|| message.to_vec())
}

/// A message as an endless run of parts. Any few more than [`Sender::parts`] of them are enough.
pub struct Sender(ur::Encoder<'static>);

impl Sender {
    pub fn new(message: &[u8]) -> R<Self> {
        if message.is_empty() || message.len() > MAX_BYTES {
            return Err(format!("a message has 1 to {MAX_BYTES} bytes"));
        }
        ur::Encoder::new(&wrap(message), FRAGMENT_BYTES, "bytes").map(Self).map_err(|e| e.to_string())
    }

    /// The number of parts before the fountain code repeats them mixed.
    pub fn parts(&self) -> usize {
        self.0.fragment_count()
    }

    /// The next part's text, in capitals (a QR code's alphanumeric mode).
    pub fn next_part(&mut self) -> R<String> {
        Ok(self.0.next_part().map_err(|e| e.to_string())?.to_uppercase())
    }
}

/// How much of a message is in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Progress {
    pub have: usize,
    pub of: usize,
    pub done: bool,
}

/// A message, put back together from the parts of its animated QR code.
#[derive(Default)]
pub struct Collector {
    decoder: ur::Decoder,
    whole: Option<Vec<u8>>,
    of: usize,
    codes: usize,
    last: String,
}

impl Collector {
    /// Takes one code's text. Parts of another message than the ones before start over with it.
    pub fn take(&mut self, text: &str) -> R<Progress> {
        let t = text.trim();
        if self.whole.is_some() || (!t.is_empty() && t == self.last) {
            return Ok(self.progress());
        }
        // two letters a byte: the longest single code, before any of it is decoded or kept
        if !t.is_ascii() || t.len() > 2 * (MAX_BYTES + HEADER + CHECKSUM) + "ur:bytes/".len() {
            return Err("not a code of the signer app, or too long".into());
        }
        let lower = t.to_ascii_lowercase();
        let Some(rest) = lower.strip_prefix("ur:bytes/") else {
            return Err("not a code of the signer app".into());
        };
        if self.codes == MAX_CODES {
            return Err("too many codes without a complete reply: start again".into());
        }
        let (kind, data) = ur::ur::decode(&lower).map_err(|e| format!("damaged: {e}"))?;
        match kind {
            ur::ur::Kind::SinglePart => {
                self.whole = Some(unwrap(&data).ok_or("not one byte string")?);
                self.of = 1;
            }
            ur::ur::Kind::MultiPart => {
                // seq-count/body
                let of: usize = rest
                    .split('/')
                    .next()
                    .and_then(|s| s.split_once('-'))
                    .and_then(|(_, n)| n.parse().ok())
                    .ok_or("damaged: no part number")?;
                if of > MAX_PARTS || data.len() > PART_HEADER + FRAGMENT_BYTES {
                    return Err("this code belongs to a message that is too long".into());
                }
                if let Err(e) = self.decoder.receive(&lower) {
                    if self.codes == 0 {
                        return Err(format!("damaged: {e}"));
                    }
                    let mut fresh = ur::Decoder::default();
                    fresh.receive(&lower).map_err(|e| format!("damaged: {e}"))?;
                    self.decoder = fresh;
                }
                self.of = of;
                if self.decoder.complete() {
                    let whole = self.decoder.message().map_err(|e| e.to_string());
                    match whole.map(|w| w.as_deref().and_then(unwrap)) {
                        Ok(Some(message)) => self.whole = Some(message),
                        bad => {
                            *self = Self::default();
                            return Err(match bad {
                                Err(e) => format!("the parts don't fit together: {e}"),
                                Ok(_) => "not one byte string".into(),
                            });
                        }
                    }
                }
            }
        }
        self.codes += 1;
        self.last = t.to_owned();
        Ok(self.progress())
    }

    fn progress(&self) -> Progress {
        let done = self.whole.is_some();
        let have = if done { self.of } else { self.decoder.resolved_fragment_count().unwrap_or(0) };
        Progress { have, of: self.of, done }
    }

    /// The message. An error until every part is in.
    pub fn message(&self) -> R<&[u8]> {
        self.whole.as_deref().ok_or_else(|| "not every part is in yet".into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample(n: usize) -> Vec<u8> {
        (0..=255).cycle().take(n).collect()
    }

    #[test]
    fn the_limit_is_the_vectors_files() {
        let f: serde_json::Value =
            serde_json::from_str(include_str!("../../../rust/fixtures/signer_requests.json")).unwrap();
        assert_eq!(f["maxBytes"], MAX_BYTES as u64);
        assert!(Sender::new(&[]).is_err() && Sender::new(&sample(MAX_BYTES + 1)).is_err());
    }

    /// Each length's header, and a message with every third part missed.
    #[test]
    fn a_message_comes_back_whole() {
        for n in [1, 23, 24, 255, 256, 4_697, 14_049, MAX_BYTES] {
            let message = sample(n);
            let mut s = Sender::new(&message).unwrap();
            assert!(s.parts() <= MAX_PARTS);
            let mut c = Collector::default();
            assert!(c.message().is_err());
            let mut sent = 0;
            loop {
                let part = s.next_part().unwrap();
                sent += 1;
                if sent % 3 == 0 {
                    continue;
                }
                let p = c.take(&part).unwrap();
                assert_eq!(p, c.take(&part).unwrap(), "a repeated code changes nothing");
                if p.done {
                    assert_eq!((p.have, p.of), (s.parts(), s.parts()));
                    break;
                }
                assert!(sent < 10 * MAX_PARTS);
            }
            assert_eq!(c.message().unwrap(), message);
        }
    }

    #[test]
    fn one_code_may_hold_it_all() {
        let mut c = Collector::default();
        let text = ur::ur::encode(&wrap(b"WLA1"), &ur::Type::Bytes);
        assert!(c.take(&format!(" {text}\n")).unwrap().done);
        assert_eq!(c.message().unwrap(), b"WLA1");
    }

    #[test]
    fn another_message_starts_over() {
        let (one, two) = (sample(1_000), vec![7; 2_000]);
        let mut c = Collector::default();
        c.take(&Sender::new(&one).unwrap().next_part().unwrap()).unwrap();
        let mut s = Sender::new(&two).unwrap();
        while !c.take(&s.next_part().unwrap()).unwrap().done {}
        assert_eq!(c.message().unwrap(), two);
    }

    #[test]
    fn refuses_other_and_oversized_codes() {
        let bytes = |b: &[u8]| ur::ur::encode(b, &ur::Type::Bytes);
        let mut long = ur::Encoder::new(&sample(MAX_BYTES + 400), FRAGMENT_BYTES, "bytes").unwrap();
        let mut wide = ur::Encoder::new(&sample(2_000), 2 * FRAGMENT_BYTES, "bytes").unwrap();
        let mut other = ur::Encoder::new(&sample(2_000), FRAGMENT_BYTES, "winterlock-admin-signature").unwrap();
        for text in [
            String::new(),
            "https://example.org".into(),
            "ur:bytes/\u{e9}".into(),
            "ur:bytes/1-2/3/aeae".into(),
            long.next_part().unwrap(),
            wide.next_part().unwrap(),
            other.next_part().unwrap(),
            bytes(&sample(MAX_BYTES + 400)),
            bytes(&[]),
            bytes(&[0x42, 1]),             // cut short
            bytes(&[0x41, 1, 2]),          // more after it
            bytes(&[0x58, 1, 9]),          // a longer header than it needs
            bytes(&[0x5a, 0, 0, 0, 1, 9]), // a u32 length
            bytes(&[0x61, 0x61]),          // text
        ] {
            let mut c = Collector::default();
            assert!(c.take(&text).is_err(), "{text:.60}");
            assert!(c.message().is_err());
        }
    }

    #[test]
    fn a_whole_message_that_is_no_byte_string_starts_over() {
        let mut e = ur::Encoder::new(&[0x61; 500], FRAGMENT_BYTES, "bytes").unwrap();
        let mut c = Collector::default();
        while c.take(&e.next_part().unwrap()).is_ok() {}
        let mut s = Sender::new(&sample(500)).unwrap();
        while !c.take(&s.next_part().unwrap()).unwrap().done {}
        assert_eq!(c.message().unwrap(), sample(500));
    }

    #[test]
    fn a_scan_that_never_ends_stops() {
        let mut s = Sender::new(&sample(MAX_BYTES)).unwrap();
        let mut c = Collector::default();
        // the first part alone, then mixed parts too few to finish: the codes still count
        let first = s.next_part().unwrap();
        c.take(&first).unwrap();
        c.codes = MAX_CODES;
        assert!(c.take(&s.next_part().unwrap()).unwrap_err().contains("start again"));
    }
}
