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

/// A page of a review: a title and up to four lines. The board adds the page's number and what the
/// buttons do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Page {
    pub title: &'static str,
    pub lines: Vec<String>,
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

fn page(title: &'static str, lines: Vec<String>) -> Page {
    Page {
        title,
        lines,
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

/// A number with its unit. One too long for a line continues on the next, with its unit after it.
fn amount(title: &'static str, number: &str, unit: &str) -> Page {
    let whole = format!("{number} {unit}");
    if whole.len() <= COLS {
        return page(title, vec![whole]);
    }
    let mut lines = cut(number);
    if lines.len() < ROWS {
        lines.push(unit.to_string()); // the longest ones leave no line; ETH is in the title
    }
    page(title, lines)
}

/// Cuts a text without spaces into lines.
fn cut(text: &str) -> Vec<String> {
    text.as_bytes()
        .chunks(COLS)
        .map(|c| c.iter().map(|&b| b as char).collect())
        .collect()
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

fn text_line(label: &str, value: u64) -> Vec<String> {
    let one = format!("{label} {value}");
    if one.len() <= COLS {
        vec![one]
    } else {
        vec![label.to_string(), value.to_string()]
    }
}

/// A text as the display can show it. Printable ASCII stays. A backslash becomes two, and any other
/// character `\u{...}`, so no two texts look the same. Line ends stay.
fn visible(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\n' | ' '..='[' | ']'..='~' => out.push(c),
            '\\' => out.push_str("\\\\"),
            c => out.push_str(&format!("{}", c.escape_unicode())),
        }
    }
    out
}

/// The lines of a visible text: at its line ends, and else at a space or inside a word that is
/// longer than a line. The space at such a cut isn't shown.
fn text_lines(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in text.split('\n') {
        let mut rest = line;
        while rest.len() > COLS {
            let (shown, next) = match rest[..=COLS].rfind(' ') {
                Some(at) if at > 0 => (at, at + 1),
                _ => (COLS, COLS),
            };
            out.push(rest[..shown].to_string());
            rest = &rest[next..];
        }
        out.push(rest.to_string());
    }
    out
}

/// Unix seconds as a date and time in UTC, up to the year 9999.
fn date(seconds: u64) -> Option<String> {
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
    let (hour, minute) = (seconds % 86_400 / 3_600, seconds % 3_600 / 60);
    Some(format!(
        "{year:04}-{month:02}-{day:02} {hour:02}:{minute:02} UTC"
    ))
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

/// A request to make a payment key here. `known`: the board has made it already.
pub fn enrolment(r: &Request, known: bool) -> Result<Vec<Page>, Refusal> {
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
    let mut out = if known {
        let text = "The board has made this key already. It proves it for the new date.";
        say("Same key again", text)
    } else {
        say("New payment key", does)
    };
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
    let mut until = vec![date(*deadline).ok_or(UNSHOWN)?];
    until.extend(wrap(
        "This board has no clock and can't check the date.",
        COLS,
    ));
    out.push(page("Valid until", until));
    let mut last = vec![network(r.chain)?.to_string()];
    if !known {
        last.push("Takes about 30 s.".into());
    }
    out.push(page("Go on?", last));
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
    let (mut out, unsure, last) = match content {
        Content::Transaction(tx) => transaction(r.chain, safe, tx)?,
        Content::Personal(bytes) => personal(bytes),
        _ => return Err(NO_TYPED_DATA),
    };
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
        out.extend(spread(
            "Site",
            "The computer says:",
            &text_lines(&visible(site)),
        ));
    }
    if let Some((title, why)) = unsure {
        out.extend(say(title, why));
        out.last_mut().expect("the page of the first approval").gate = true;
    }
    out.push(page("Sign it?", [vec![network.to_string()], last].concat()));
    Ok(out)
}

/// The first pages, why a second approval is needed (a title and a sentence), and the last page's
/// lines.
type Shown = (Vec<Page>, Option<(&'static str, &'static str)>, Vec<String>);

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
    let mut unsure = None;
    let mut out = match (sent, listed) {
        _ if is_cancel(tx, safe) => say(
            "Cancel",
            "A zero-value call to the Safe can replace a pending transaction at this nonce. The network decides which executes.",
        ),
        (Some((to, units)), Some(t)) if tx.value.is_zero() => vec![
            amount("Send test token", &units.format_units(t.decimals), t.symbol),
            address("To", &to, ""),
            address("Token", &tx.to, "On this board's list"),
        ],
        _ if tx.data.is_empty() => vec![
            amount("Send test ETH", &tx.value.format_units(18), "ETH"),
            address("To", &tx.to, ""),
        ],
        _ => {
            unsure = Some((
                "Unverified call",
                "Sign only if you verified the target and the calldata hash independently.",
            ));
            call(tx, sent)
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
    let mut last = text_line("Nonce", nonce);
    last.push(
        if fee {
            "With a network fee"
        } else {
            "No network fee"
        }
        .into(),
    );
    Ok((out, unsure, last))
}

/// A call whose effect the board can't tell. One that looks like a token transfer is of a contract
/// that isn't on the list: its amount is in the token's own units, and the contract is named in
/// full.
fn call(tx: &SafeTx, sent: Option<(Address, U256)>) -> Vec<Page> {
    let mut out = Vec::new();
    if let Some((to, units)) = sent {
        out.extend(say(
            "Unknown token",
            "These bytes match a token transfer. Another contract can use the same selector for a different action. Token identity and decimals are unknown.",
        ));
        out.push(address("Token contract", &tx.to, ""));
        out.push(address("Token recipient", &to, ""));
        out.push(page("Raw token units", cut(&units.to_dec_string())));
    } else {
        out.extend(say(
            "Contract call",
            "The board can't tell what this call does. An unverified call can move assets or grant access, even if it sends zero ETH.",
        ));
        out.push(address("Call target", &tx.to, ""));
    }
    out.push(amount("Sends test ETH", &tx.value.format_units(18), "ETH"));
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

/// The whole message: as text, with a code for each character that the display doesn't have, or as
/// hex if it isn't text.
fn personal(bytes: &[u8]) -> Shown {
    let n = bytes.len();
    let last = vec![format!("Message, {n} bytes")];
    let Ok(text) = core::str::from_utf8(bytes) else {
        let first = format!("{n} bytes that aren't readable text, shown as hex.");
        let mut out = say("Sign message", &first);
        out.extend(spread("Message, hex", "", &hex_lines(bytes)));
        let why = "This message isn't readable text. Sign only if you know what it is.";
        return (out, Some(("Not readable", why)), last);
    };
    let shown = visible(text);
    let mut first = vec![format!("{n} bytes of text.")];
    if shown != text {
        let codes = "Some characters are shown as codes, like \\u{fc}.";
        first.extend(wrap(codes, COLS));
    }
    let mut out = vec![page("Sign message", first)];
    out.extend(spread("Message", "", &text_lines(&shown)));
    (out, None, last)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dates() {
        for (seconds, text) in [
            (0, "1970-01-01 00:00 UTC"),
            (951_782_399, "2000-02-28 23:59 UTC"),
            (951_782_400, "2000-02-29 00:00 UTC"),
            (951_868_800, "2000-03-01 00:00 UTC"),
            (1_800_003_600, "2027-01-15 09:00 UTC"),
            (4_107_542_400, "2100-03-01 00:00 UTC"),
            (253_402_300_799, "9999-12-31 23:59 UTC"),
        ] {
            assert_eq!(date(seconds).as_deref(), Some(text));
        }
        assert_eq!((date(253_402_300_800), date(u64::MAX)), (None, None));
    }

    #[test]
    fn no_two_texts_look_the_same() {
        assert_eq!(
            visible("a\\b \u{fc}\r\n~\u{7f}\0"),
            "a\\\\b \\u{fc}\\u{d}\n~\\u{7f}\\u{0}"
        );
        assert_ne!(visible("\u{fc}"), visible("\\u{fc}"));
        // right-to-left marks and spaces of no width can't hide
        assert_eq!(visible("\u{202e}\u{200b}"), "\\u{202e}\\u{200b}");
    }

    #[test]
    fn text_is_cut_into_whole_lines() {
        let lines = |t: &str| text_lines(t);
        assert_eq!(
            lines("Sign in to example.org\nNonce: 1"),
            ["Sign in to", "example.org", "Nonce: 1"]
        );
        assert_eq!(
            lines("123456789012345678901 2"),
            ["123456789012345678901", "2"]
        );
        assert_eq!(
            lines("1234567890123456789012 3"),
            ["123456789012345678901", "2 3"]
        );
        assert_eq!(lines("\n\na\n"), ["", "", "a", ""]);
        for text in [
            "word ".repeat(300),
            "x".repeat(500),
            " ".repeat(50),
            "ab cd\n".repeat(90),
        ] {
            let shown = lines(&text);
            assert!(shown.iter().all(|l| l.len() <= COLS));
            let bare = |t: &str| t.replace([' ', '\n'], "");
            assert_eq!(
                bare(&shown.concat()),
                bare(&text),
                "nothing but spaces is left out"
            );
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
        let p = amount("Send test ETH", &max.format_units(18), "ETH");
        assert_eq!(p.lines.concat(), max.format_units(18));
        assert!(p.lines.len() == ROWS && p.lines.iter().all(|l| l.len() <= COLS));
        assert_eq!(amount("", "0.01", "ETH").lines, ["0.01 ETH"]);
        assert_eq!(cut(&max.to_dec_string()).len(), 4);
    }
}
