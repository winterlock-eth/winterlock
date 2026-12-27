//! The pages that say what a request asks for, before the board signs it.
//!
//! Everything on them comes from the bytes whose digest is signed, except the site's name, which is
//! labelled as the computer's claim. Nothing that changes the digest is left out: a field is shown,
//! or it is one that the key's binding fixes (chain, owner, plan, row, stamp: a vote must match the
//! key), or it has the one value that this file checks. A request with anything else is refused.
//!
//! The rules for what may be signed at all are the request crate's (`winterlock_request`), and so is
//! the list of known tokens. The sentences are the phone's where it has one
//! (android/signer, CompanionDetails.kt), over as many pages as they need.

use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use winterlock_core::flat_owner::{Address, Word};
use winterlock_core::keccak::keccak256;
use winterlock_core::safe::{Operation, SafeTx};
use winterlock_core::{U256, hex};
use winterlock_request::{
    Body, Content, Grant, Management, Refusal, Request, is_cancel, refund, token_transfer,
    tokens::token,
};

use crate::ui::{COLS, ROWS, address_lines, wrap};

/// A page of a review: a title and up to four lines, kept as one text. The board adds the page's
/// number and what the buttons do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Page {
    pub title: &'static str,
    text: String,
    /// Both buttons, held, lead on: a first approval before the one that signs.
    pub gate: bool,
}

pub const UNSHOWN: Refusal = "The board can't show all of this request, so it doesn't sign it.";
pub const NO_TYPED_DATA: Refusal = "This board can't show typed data, so it doesn't sign it.";

/// The networks the board names. All of them are test networks, and the amounts say so.
pub fn network(chain: u64) -> Result<&'static str, Refusal> {
    match chain {
        11_155_111 => Ok("Sepolia"),
        421_614 => Ok("Arbitrum Sepolia"),
        84_532 => Ok("Base Sepolia"),
        _ => Err(UNSHOWN),
    }
}

impl Page {
    pub fn lines(&self) -> impl Iterator<Item = &str> {
        self.text.split('\n')
    }
}

fn page(title: &'static str, lines: Vec<String>) -> Page {
    Page {
        title,
        text: lines.join("\n"),
        gate: false,
    }
}

/// A sentence over as many pages as it needs.
fn say(title: &'static str, text: &str) -> Vec<Page> {
    spread(title, "", &wrap(text, COLS))
}

/// Lines over as many pages as they need, each with `top` as its first line if it isn't empty.
fn spread(title: &'static str, top: &str, lines: &[String]) -> Vec<Page> {
    let head: Vec<String> = [top]
        .iter()
        .filter(|t| !t.is_empty())
        .map(|t| t.to_string())
        .collect();
    lines
        .chunks(ROWS - head.len())
        .map(|part| page(title, [&head[..], part].concat()))
        .collect()
}

/// A full address in three lines, and a note.
fn address(title: &'static str, a: &Address, note: &str) -> Page {
    let mut lines = address_lines(a).to_vec();
    if !note.is_empty() {
        lines.push(note.to_string());
    }
    page(title, lines)
}

/// A number with its unit: on one line, or on as many as it needs.
fn amount(number: &str, unit: &str) -> Vec<String> {
    let whole = format!("{number} {unit}");
    let line = |c: &[u8]| {
        c.iter()
            .map(|&b| b as char)
            .collect::<String>()
            .trim()
            .to_string()
    };
    whole.as_bytes().chunks(COLS).map(line).collect()
}

/// The payment's number. Its label is short if the number fills the line.
fn nonce_line(nonce: u64) -> String {
    let line = format!("Nonce {nonce}");
    if line.len() <= COLS {
        line
    } else {
        format!("#{nonce}")
    }
}

/// Bytes as hex, eight a line, in groups of two.
fn hex_lines(bytes: &[u8]) -> Vec<String> {
    let groups = |eight: &[u8]| {
        eight
            .chunks(2)
            .map(hex::encode)
            .collect::<Vec<_>>()
            .join(" ")
    };
    bytes.chunks(8).map(groups).collect()
}

/// A text as the display can show it, so that no two texts look the same.
///
/// - A printable ASCII character is itself, and a backslash is two.
/// - A line's end is `\n` at the end of a line.
/// - Any other character is its number, `\u{...}`. So is a space that nobody could see: at the start
///   or the end of a line, or after another space.
///
/// The returned text has a real line end after each `\n`. [`text_pages`] breaks longer lines.
fn visible(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    // the start of a line, or after a space
    let mut bare = true;
    while let Some(c) = chars.next() {
        match c {
            '\n' => out.push_str("\\n\n"),
            ' ' if !bare && !matches!(chars.peek(), None | Some('\n')) => out.push(' '),
            '!'..='[' | ']'..='~' => out.push(c),
            '\\' => out.push_str("\\\\"),
            c => out.push_str(&format!("{}", c.escape_unicode())),
        }
        bare = matches!(c, ' ' | '\n');
    }
    out
}

/// The bytes of the character that a visible text starts with: a code counts as one.
fn first_len(text: &str) -> usize {
    match text.as_bytes() {
        [b'\\', b'u', ..] => text.find('}').map_or(text.len(), |i| i + 1),
        [b'\\', _, ..] => 2,
        _ => 1,
    }
}

/// What of a line fits the display, and what is left. A line breaks at a space, which isn't shown:
/// a line without a mark at its end goes on after one space. A word that is longer than a line
/// breaks between two characters, and a `\` at the end joins the two parts.
fn break_line(line: &str) -> (&str, &'static str, &str) {
    if line.len() <= COLS {
        return (line, "", "");
    }
    if let Some(at) = line[..=COLS].rfind(' ') {
        return (&line[..at], "", &line[at + 1..]);
    }
    let mut at = 0;
    loop {
        let next = at + first_len(&line[at..]);
        if next >= COLS {
            return (&line[..at], "\\", &line[at..]);
        }
        at = next;
    }
}

/// A visible text over as many pages as it needs, each with `top` as its first line if it isn't
/// empty.
fn text_pages(title: &'static str, top: &str, text: &str) -> Vec<Page> {
    let mut out: Vec<Page> = Vec::new();
    let mut rows = ROWS;
    for line in text.split_terminator('\n') {
        let mut rest = line;
        loop {
            let (shown, joined, next) = break_line(rest);
            if rows == ROWS {
                rows = !top.is_empty() as usize;
                let text = top.to_string();
                out.push(Page {
                    title,
                    text,
                    gate: false,
                });
            }
            let page = &mut out.last_mut().expect("a page was begun").text;
            if rows > 0 {
                page.push('\n');
            }
            page.push_str(shown);
            page.push_str(joined);
            rows += 1;
            rest = next;
            if rest.is_empty() {
                break;
            }
        }
    }
    out
}

/// Unix seconds as a date and a time in UTC, up to the year 9999.
fn date(seconds: u64) -> Option<[String; 2]> {
    let days = seconds / 86_400;
    if days >= 2_932_897 {
        return None; // 10000-01-01
    }
    // Howard Hinnant's civil_from_days, for days since 1970-01-01
    let z = days + 719_468;
    let (era, doe) = (z / 146_097, z % 146_097);
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = yoe + era * 400 + (month <= 2) as u64;
    let (hour, minute, second) = (seconds % 86_400 / 3_600, seconds % 3_600 / 60, seconds % 60);
    Some([
        format!("{year:04}-{month:02}-{day:02}"),
        format!("{hour:02}:{minute:02}:{second:02} UTC"),
    ])
}

/// Whose Safe it is: the wallet's own one, which the request crate derives, or a shared one.
fn whose(r: &Request, safe: &Address) -> &'static str {
    if r.own_safe == Some(*safe) {
        "Your own Safe"
    } else {
        "A shared Safe"
    }
}

// --- enrolment ---

/// The digest that a new key signs to prove that this board has it, by the core's rule.
pub fn possession(r: &Request, material: Word) -> Result<Word, Refusal> {
    match &r.statements(Some(material))?[..] {
        [s] if s.op == 2 => Ok(s.digest),
        _ => Err(UNSHOWN),
    }
}

/// Where a requested key is or would be among the board's.
pub struct Place {
    /// Its number, counted from 1, and how many keys the board can hold.
    pub number: usize,
    pub of: usize,
    /// The board has made it already.
    pub known: bool,
    /// The board has another key for the same Safe on the same network.
    pub another: bool,
}

/// A request to make a payment key here.
pub fn enrolment(r: &Request, place: &Place) -> Result<Vec<Page>, Refusal> {
    let Body::Management {
        action: Management::Enrol(g),
        deadline,
        ..
    } = &r.body
    else {
        return Err(UNSHOWN);
    };
    let Grant { scope, rights, .. } = g;
    let (does, may) = match rights {
        24 => (
            "Makes a key on this board that approves payments and messages for your Safe.",
            "Approve payments, calls, cancellations and messages.",
        ),
        8 => (
            "Makes a key on this board that approves payments of this shared Safe. It counts as one of its approvals.",
            "Approve payments, calls and cancellations. No messages.",
        ),
        _ => return Err(UNSHOWN),
    };
    let mut out = if place.known {
        let text = "The board has made this key already. It proves it for the new date.";
        say("Same key again", text)
    } else {
        say("New payment key", does)
    };
    if place.another {
        out.extend(say(
            "One more key",
            "This board already has a key for this Safe.",
        ));
    }
    out.push(address("For Safe", scope, whose(r, scope)));
    if r.own_safe != Some(*scope) {
        // the key belongs to one wallet's place in that Safe: named by the wallet's own Safe
        out.push(address(
            "Wallet",
            &r.own_safe.ok_or(UNSHOWN)?,
            "The wallet's Safe",
        ));
    }
    out.extend(say("The key may", may));
    let kind = "leanSPHINCS:160-v1 Experimental: tested, not proved.";
    out.extend(say("Key type", kind));
    let [day, time] = date(*deadline).ok_or(UNSHOWN)?;
    let mut until = vec![day, time];
    until.extend(wrap("The board can't check it: it has no clock.", COLS));
    out.push(page("Valid until", until));
    let mut last = vec![
        format!("Key {} of {}", place.number, place.of),
        network(r.chain)?.to_string(),
    ];
    let title = if place.known {
        "Prove it again?"
    } else {
        last.push("Takes about 30 s.".into());
        "Make the key?"
    };
    out.push(page(title, last));
    Ok(out)
}

// --- votes ---

/// A payment, a call, a cancellation or a message.
pub fn vote(r: &Request) -> Result<Vec<Page>, Refusal> {
    let Body::Vote {
        safe,
        site,
        content,
        ..
    } = &r.body
    else {
        return Err(UNSHOWN);
    };
    let network = network(r.chain)?;
    // the wildcard is for typed data, which the request crate has only with a feature that the
    // board doesn't use
    #[allow(unreachable_patterns)]
    let Shown {
        pages,
        unsure,
        last,
    } = match content {
        Content::Transaction(tx) => transaction(r.chain, safe, tx)?,
        Content::Personal(bytes) => personal(bytes),
        _ => return Err(NO_TYPED_DATA),
    };
    let mut out = pages;
    let from = match content {
        Content::Transaction(_) => "From Safe",
        _ => "For Safe",
    };
    out.push(address(from, safe, whose(r, safe)));
    if r.own_safe != Some(*safe) {
        out.extend(say(
            "One approval",
            "One of this Safe's approvals. The board can't see the others or how many it needs.",
        ));
    }
    if !site.is_empty() {
        out.extend(text_pages("Site", "The computer says:", &visible(site)));
    }
    if let Some((title, why)) = unsure {
        out.extend(say(title, why));
        out.last_mut().expect("the page of the first approval").gate = true;
    }
    // the page that is held repeats what is signed: the user may have seen the first page long ago
    let (title, mut lines, fee) = last;
    lines.push(network.to_string());
    lines.extend(fee.filter(|_| lines.len() < ROWS).map(String::from));
    if lines.len() > ROWS {
        return Err(UNSHOWN); // an amount of more than 42 characters
    }
    out.push(page(title, lines));
    Ok(out)
}

/// What a vote's content gives the review.
struct Shown {
    /// The first pages.
    pages: Vec<Page>,
    /// Why a second approval is needed: a title and a sentence.
    unsure: Option<(&'static str, &'static str)>,
    /// The last page's title and lines, and what it says of the fee if there is room.
    last: (&'static str, Vec<String>, Option<&'static str>),
}

fn transaction(chain: u64, safe: &Address, tx: &SafeTx) -> Result<Shown, Refusal> {
    let fee = !tx.gas_price.is_zero();
    // The fields without a page have one value each. The request crate refuses any other; this
    // makes sure that a change there can't sign something that isn't shown here.
    let constant = tx.operation == Operation::Call
        && tx.gas_token == [0; 20]
        && if fee {
            tx.gas_price == U256::from_u128(1)
        } else {
            tx.safe_tx_gas.is_zero() && tx.base_gas.is_zero() && tx.refund_receiver == [0; 20]
        };
    let nonce = tx.nonce.to_u64().filter(|_| constant).ok_or(UNSHOWN)?;
    let sent = token_transfer(tx);
    let listed = token(chain, &tx.to);
    let number = nonce_line(nonce);
    let eth = amount(&tx.value.format_units(18), "ETH");
    // the amount's page: with the payment's number, and that an approval doesn't end
    let pay = |title, amount: &[String]| {
        let mut lines = [amount, core::slice::from_ref(&number)].concat();
        if lines.len() + 2 <= ROWS {
            lines.extend(["Approved payments".to_string(), "stay valid.".to_string()]);
        }
        spread(title, "", &lines)
    };
    let mut unsure = None;
    let (mut out, title, what) = match (sent, listed) {
        _ if is_cancel(tx, safe) => {
            let text = "A zero-value call to the Safe can replace a pending transaction at this nonce. The network decides which executes.";
            let mut lines = wrap(text, COLS);
            lines.push(number.clone());
            (
                spread("Cancel", "", &lines),
                "Cancel it?",
                vec!["No amount".to_string()],
            )
        }
        (Some((to, units)), Some(t)) if tx.value.is_zero() => {
            let sum = amount(&units.format_units(t.decimals), t.symbol);
            let mut out = pay("Send test token", &sum);
            out.push(address("To", &to, ""));
            out.push(address("Token", &tx.to, "On this board's list"));
            (out, "Send it?", sum)
        }
        _ if tx.data.is_empty() => {
            let mut out = pay("Send test ETH", &eth);
            out.push(address("To", &tx.to, ""));
            (out, "Send it?", eth)
        }
        _ => {
            unsure = Some((
                "Unverified call",
                "Sign only if you verified the target and the calldata hash independently.",
            ));
            let sends = pay("Sends test ETH", &eth);
            let what = if tx.value.is_zero() {
                vec!["Contract call".to_string()]
            } else {
                eth
            };
            (call(tx, sent, sends), "Sign the call?", what)
        }
    };
    if fee {
        let refund = refund(tx).ok_or(UNSHOWN)?;
        out.push(page(
            "Network fee",
            vec![
                "About".into(),
                refund.format_units(18),
                "test ETH at most,".into(),
                "paid from the Safe.".into(),
            ],
        ));
        let differs = "The final fee can differ. A failed payment can still cost a fee.";
        out.extend(say("Network fee", differs));
        let gas = |g: &U256| g.to_u64().map(|g| g.to_string()).ok_or(UNSHOWN);
        out.push(page(
            "Gas, 1 wei each",
            vec![
                "Call gas".into(),
                gas(&tx.safe_tx_gas)?,
                "Base gas".into(),
                gas(&tx.base_gas)?,
            ],
        ));
        out.push(address("Fee receiver", &tx.refund_receiver, ""));
    }
    let last = [what, vec![number]].concat();
    let says = if fee {
        "With a network fee"
    } else {
        "No network fee"
    };
    Ok(Shown {
        pages: out,
        unsure,
        last: (title, last, Some(says)),
    })
}

/// A call whose effect the board can't tell. One that looks like a token transfer is of a contract
/// that isn't on the list: its amount is in the token's own units, and the contract is named in
/// full.
fn call(tx: &SafeTx, sent: Option<(Address, U256)>, sends: Vec<Page>) -> Vec<Page> {
    let mut out = Vec::new();
    if let Some((to, units)) = sent {
        out.extend(say(
            "Unknown token",
            "These bytes match a token transfer. Another contract can use the same selector for a different action. Token identity and decimals are unknown.",
        ));
        out.push(address("Token contract", &tx.to, ""));
        out.push(address("Token recipient", &to, ""));
        out.push(page("Raw token units", amount(&units.to_dec_string(), "")));
    } else {
        out.extend(say(
            "Contract call",
            "The board can't tell what this call does. An unverified call can move assets or grant access, even if it sends zero ETH.",
        ));
        out.push(address("Call target", &tx.to, ""));
    }
    out.extend(sends);
    let selector = tx.data.first_chunk::<4>();
    out.push(page(
        "Selector",
        vec![
            selector.map_or("Fewer than four bytes".into(), |s| hex::encode0x(s)),
            "Calldata:".into(),
            format!("{} bytes", tx.data.len()),
        ],
    ));
    match selector {
        Some([0x09, 0x5e, 0xa7, 0xb3] | [0xa2, 0x2c, 0xb4, 0x65]) => out.extend(say(
            "Careful",
            "This selector can grant permission to move your assets. Verify the spender and limits independently.",
        )),
        Some([0x23, 0xb8, 0x72, 0xdd]) => out.extend(say(
            "Careful",
            "This selector can transfer assets from another address. Check the source, recipient and amount or token ID.",
        )),
        _ => {}
    }
    out.push(page("Calldata hash", hex_lines(&keccak256(&tx.data))));
    out
}

/// The whole message: as text, or as hex if it isn't text.
fn personal(bytes: &[u8]) -> Shown {
    let n = bytes.len();
    let last = ("Sign message?", vec![format!("Message, {n} bytes")], None);
    let Ok(text) = core::str::from_utf8(bytes) else {
        let first = format!("{n} bytes that aren't readable text, shown as hex.");
        let mut pages = say("Sign message", &first);
        pages.extend(spread("Message, hex", "", &hex_lines(bytes)));
        let why = "This message isn't readable text. Sign only if you know what it is.";
        return Shown {
            pages,
            unsure: Some(("Not readable", why)),
            last,
        };
    };
    let shown = visible(text);
    let message = text_pages("Message", "", &shown);
    // the marks that this message has
    let mut first = vec![format!("{n} bytes of text.")];
    let mut mark = |is: bool, lines: &[&str]| {
        if is {
            first.extend(lines.iter().map(|l| l.to_string()));
        }
    };
    mark(text.contains('\n'), &["\\n ends a line."]);
    let joined = |l: &str| (l.len() - l.trim_end_matches('\\').len()) % 2 == 1;
    mark(
        message.iter().any(|p| p.lines().any(joined)),
        &["\\ joins two lines."],
    );
    mark(
        shown.contains("\\u{"),
        &["\\u{..} is a character", "by its number."],
    );
    let mut pages = spread("Sign message", "", &first);
    pages.extend(message);
    Shown {
        pages,
        unsure: None,
        last,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dates() {
        for (seconds, text) in [
            (0, "1970-01-01 00:00:00 UTC"),
            (951_782_399, "2000-02-28 23:59:59 UTC"),
            (951_782_400, "2000-02-29 00:00:00 UTC"),
            (951_868_800, "2000-03-01 00:00:00 UTC"),
            (1_800_003_601, "2027-01-15 09:00:01 UTC"),
            (4_107_542_400, "2100-03-01 00:00:00 UTC"),
            (253_402_300_799, "9999-12-31 23:59:59 UTC"),
        ] {
            assert_eq!(date(seconds).unwrap().join(" "), text);
        }
        assert_eq!((date(253_402_300_800), date(u64::MAX)), (None, None));
    }

    /// The text that the shown lines stand for, read back by the rules of [`visible`] and
    /// [`break_line`].
    fn read_back(pages: &[Page]) -> String {
        let lines: Vec<&str> = pages.iter().flat_map(Page::lines).collect();
        let (mut out, mut code) = (String::new(), String::new());
        for (i, line) in lines.iter().enumerate() {
            let mut rest = *line;
            let mut ended = false;
            while !rest.is_empty() {
                let (c, next) = rest.split_at(first_len(rest).min(rest.len()));
                rest = next;
                match c {
                    "\\" => ended = true, // joined with the next line
                    "\\n" => {
                        code.push('\n');
                        ended = true;
                    }
                    "\\\\" => code.push('\\'),
                    c if c.starts_with("\\u{") => {
                        let n = u32::from_str_radix(&c[3..c.len() - 1], 16).unwrap();
                        code.push(char::from_u32(n).unwrap());
                    }
                    c => code.push_str(c),
                }
                assert!(
                    !ended || rest.is_empty(),
                    "a mark is at the end of its line"
                );
            }
            if !ended && i + 1 < lines.len() {
                code.push(' ');
            }
            out.push_str(&code);
            code.clear();
        }
        out
    }

    /// Different texts never give the same pages: the text can be read back from them. And nothing
    /// on a line is invisible: no space at its ends and no two in a row.
    #[test]
    fn a_text_can_be_read_back_from_its_pages() {
        let check = |text: &str| {
            let pages = text_pages("", "", &visible(text));
            for line in pages.iter().flat_map(Page::lines) {
                assert!(
                    line.len() <= COLS && !line.is_empty(),
                    "{line:?} of {text:?}"
                );
                assert!(
                    line.trim() == line && !line.contains("  "),
                    "{line:?} of {text:?}"
                );
                assert!(line.bytes().all(|b| (b' '..=b'~').contains(&b)), "{line:?}");
            }
            assert!(pages.iter().all(|p| p.lines().count() <= ROWS));
            assert_eq!(read_back(&pages), text);
        };
        for text in [
            "Sign in to example.org",
            "Sign in to\nexample.org",
            "a \nb",
            "a\n b",
            "pay 1  000",
            "pay 1 000 ",
            " ",
            "\n",
            "\n\n",
            "\\",
            "\\n",
            "\\\n",
            "12345678901234567890\\\\ x",
            "123456789012345678901 2",
            "1234567890123456789012 3",
            "\u{fc}",
            "\\u{fc}",
            "\u{202e}\u{200b}\r\n\0\u{7f}",
        ] {
            check(text);
        }
        // random texts of the characters that could be confused
        let parts = [
            " ",
            " ",
            "\n",
            "\\",
            "n",
            "u{20}",
            "a",
            "word",
            "}",
            "{",
            "\u{20ac}",
            "\u{10ffff}",
            "123456789",
        ];
        let mut state = 0x2545_F491_4F6C_DD1Du64;
        for _ in 0..20_000 {
            let mut text = String::new();
            let mut next = |n: usize| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                (state >> 32) as usize % n
            };
            for _ in 0..=next(40) {
                text.push_str(parts[next(parts.len())]);
            }
            check(&text);
        }
    }

    /// The request crate refuses these transactions. If it ever took one, the pages would leave out
    /// what is special about it, so the board refuses it too.
    #[test]
    fn a_field_without_a_page_has_one_value() {
        let one = U256::from_u128(1);
        let plain = SafeTx {
            to: [0x11; 20],
            value: one,
            ..Default::default()
        };
        let fee = SafeTx {
            gas_price: one,
            base_gas: one,
            refund_receiver: [0x22; 20],
            ..plain.clone()
        };
        let shown = |tx: &SafeTx| transaction(11_155_111, &[0x33; 20], tx).is_ok();
        assert!(shown(&plain) && shown(&fee));
        for tx in [
            SafeTx {
                operation: Operation::DelegateCall,
                ..plain.clone()
            },
            SafeTx {
                gas_token: [1; 20],
                ..plain.clone()
            },
            SafeTx {
                safe_tx_gas: one,
                ..plain.clone()
            },
            SafeTx {
                base_gas: one,
                ..plain.clone()
            },
            SafeTx {
                refund_receiver: [1; 20],
                ..plain.clone()
            },
            SafeTx {
                nonce: U256([1; 32]),
                ..plain.clone()
            },
            SafeTx {
                gas_price: U256::from_u128(2),
                ..fee.clone()
            },
            SafeTx {
                gas_token: [1; 20],
                ..fee.clone()
            },
            SafeTx {
                base_gas: U256([1; 32]),
                ..fee.clone()
            },
        ] {
            assert!(!shown(&tx), "{tx:?}");
        }
    }

    #[test]
    fn long_amounts_stay_whole() {
        let max = U256([0xFF; 32]);
        for (number, unit) in [
            (max.format_units(18), "ETH"),
            (max.format_units(6), "USDC"),
            (max.to_dec_string(), ""),
            ("0.123456789012345678".into(), "ETH"),
            ("123456789012345678901".into(), "ETH"),
        ] {
            let lines = amount(&number, unit);
            assert_eq!(lines.concat().replace(' ', ""), format!("{number}{unit}"));
            assert!(lines.len() <= ROWS && lines.iter().all(|l| l.len() <= COLS && l.trim() == l));
        }
        assert_eq!(amount("0.01", "ETH"), ["0.01 ETH"]);
        assert_eq!(
            (nonce_line(7), nonce_line(u64::MAX)),
            ("Nonce 7".into(), "#18446744073709551615".into())
        );
    }
}
