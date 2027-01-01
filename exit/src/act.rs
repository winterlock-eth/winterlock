//! What each command signs, and the checks that come before a key signs: the Safe transaction of
//! an action, the member and the row through which the recovery words approve it, the registration
//! of their payment key, and the Safe's signature bytes. Nothing here reads a network or a file.

use winterlock_core::abi::{word_address, word_u64};
use winterlock_core::flat_owner::Context;
use winterlock_core::hex::{checksum, encode0x};
use winterlock_core::safe::{Operation, SafeTx};
use winterlock_core::U256;
use winterlock_request::{Profile, WORDS, token_transfer};

use crate::abi::{self, Address, Key, Row, SENTINEL, Word};
use crate::state::{MemberState, SafeState, State, WORDS_ROWS, network};

/// The rights of a key (FlatOwner.sol).
const MANAGE: u8 = 1;
const TX: u8 = 8;
/// A registration may land until this many seconds after the latest block, as the extension's.
pub const DEADLINE_WINDOW: u64 = 3_600;
const NONE: Address = [0; 20];

/// What a command asks the Safe to do.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum What {
    AddOwner { owner: Address },
    RemoveOwner { owner: Address },
    SwapOwner { new_owner: Address },
    Pay { to: Address, value: U256, data: Vec<u8> },
}

/// How many of a Safe's owners must approve after a transaction, as far as the transaction says.
/// The numbers before it come from an endpoint or a state file, so this tool never calls them
/// "as now": it says what the transaction sets, and what was read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum After {
    /// The transaction sets the threshold itself: this many of this many owners.
    Sets { threshold: u64, owners: usize },
    /// The transaction changes neither the number of owners nor the threshold.
    Keeps,
    /// A call to the Safe itself, which this tool does not read: it can change both.
    Unknown,
}

/// A Safe transaction, what it does in one sentence, and what the user should know before it is
/// signed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Planned {
    pub tx: SafeTx,
    pub does: String,
    pub after: After,
    pub notes: Vec<String>,
}

/// Whether a Safe of this version asks a member in a way that the member answers
/// (FlatSafeOwner._safeFrom14): 1.4 or later.
fn from_14(version: &str) -> bool {
    !["0.", "1.0.", "1.1.", "1.2.", "1.3."].iter().any(|old| version.starts_with(old))
}

/// The owner before `owner` in the Safe's list, which the Safe asks for to take an owner out.
fn previous(safe: &SafeState, owner: &Address) -> Option<Address> {
    let at = safe.owners.iter().position(|o| o == owner)?;
    Some(if at == 0 { SENTINEL } else { safe.owners[at - 1] })
}

/// Why `owner` can't become an owner of the Safe, as the Safe itself would refuse it.
fn check_new_owner(safe: &SafeState, owner: &Address) -> Result<(), String> {
    let name = checksum(owner);
    if *owner == NONE || *owner == SENTINEL {
        return Err(format!("{name} can't be an owner of a Safe."));
    }
    if *owner == safe.address {
        return Err("A Safe can't be its own owner.".into());
    }
    if safe.owners.contains(owner) {
        return Err(format!("{name} is an owner of this Safe already."));
    }
    Ok(())
}

/// The Safe transaction of `what`, signed through `member`: no fee, and the Safe's current nonce.
pub fn plan(what: &What, safe: &SafeState, member: &Address) -> Result<Planned, String> {
    if !from_14(&safe.version) {
        return Err(format!("This Safe has version {}. A Winterlock member approves only for a Safe of version 1.4.0 or later.", safe.version));
    }
    if !safe.owners.contains(member) {
        return Err(format!(
            "The member {} is not an owner of the Safe {}, so its approval does not count there.",
            checksum(member),
            checksum(&safe.address)
        ));
    }
    let (n, threshold) = (safe.owners.len(), safe.threshold);
    let mut notes = Vec::new();
    let locks = "If nobody holds the key of that address, or the address is wrong, the Safe is locked for good.";
    let (to, value, data, does, after) = match what {
        What::AddOwner { owner } => {
            check_new_owner(safe, owner)?;
            notes.push(format!("Check the address {}. To leave Winterlock step by step: add the new owner, send a test transaction that the new owner approves, and only then remove this member with remove-owner.", checksum(owner)));
            let does = format!("The Safe adds the owner {}.", checksum(owner));
            (safe.address, U256::ZERO, abi::add_owner(owner, threshold), does, After::Sets { threshold, owners: n + 1 })
        }
        What::RemoveOwner { owner } => {
            let prev = previous(safe, owner).ok_or_else(|| format!("{} is not an owner of this Safe.", checksum(owner)))?;
            if n == 1 {
                return Err("This is the Safe's only owner. A Safe can't be left without an owner: use swap-owner, or add-owner first.".into());
            }
            let next = threshold.min((n - 1) as u64);
            if next != threshold {
                notes.push(format!("The threshold goes down from {threshold} to {next}, because fewer owners are left."));
            }
            if owner == member {
                notes.push("This removes the Winterlock member itself. After this transaction your recovery words approve nothing for this Safe.".into());
                notes.push("Only the owners that are left can approve then. Remove the member only after one of them has approved a transaction of this Safe. If their keys are lost or their addresses are wrong, the Safe is locked for good.".into());
            }
            let does = format!("The Safe removes its owner {}.", checksum(owner));
            (safe.address, U256::ZERO, abi::remove_owner(&prev, owner, next), does, After::Sets { threshold: next, owners: n - 1 })
        }
        What::SwapOwner { new_owner } => {
            check_new_owner(safe, new_owner)?;
            let prev = previous(safe, member).expect("the member is an owner");
            notes.push("After this transaction your recovery words approve nothing for this Safe.".into());
            notes.push(format!("{} takes the member's place at once. {locks}", checksum(new_owner)));
            notes.push("The safer way has three steps: add-owner, then a test transaction that the new owner approves, then remove-owner.".into());
            let does = format!("The Safe replaces its owner {} (the Winterlock member) with {}.", checksum(member), checksum(new_owner));
            (safe.address, U256::ZERO, abi::swap_owner(&prev, member, new_owner), does, After::Keeps)
        }
        What::Pay { to, value, data } => {
            if *to == NONE {
                return Err("--to is the zero address. A payment to it is lost.".into());
            }
            let sends = if value.is_zero() { "sends no ETH".to_string() } else { format!("sends {}", value.fmt_eth()) };
            let tx = SafeTx { to: *to, value: *value, data: data.clone(), ..Default::default() };
            let does = if let (Some((receiver, amount)), true) = (token_transfer(&tx), value.is_zero()) {
                format!(
                    "The Safe asks the token contract {} to transfer {amount} of the token's smallest units to {}.",
                    checksum(to),
                    checksum(&receiver)
                )
            } else if data.is_empty() {
                format!("The Safe {sends} to {}, without data.", checksum(to))
            } else {
                let function = data.get(..4).map_or("none".into(), encode0x);
                format!("The Safe calls {} with {} bytes of data (function {function}) and {sends}.", checksum(to), data.len())
            };
            let itself = *to == safe.address;
            if itself && data.is_empty() {
                notes.push(format!(
                    "The Safe sends this to itself, which changes nothing. It uses up the Safe's nonce {}: any other transaction signed for that nonce can't be carried out afterwards.",
                    safe.nonce
                ));
            } else if itself {
                notes.push("This is a call to the Safe itself. Such a call can change its owners, its threshold, its modules or its guard.".into());
            }
            (*to, *value, data.clone(), does, if itself && !data.is_empty() { After::Unknown } else { After::Keeps })
        }
    };
    let tx = SafeTx { to, value, data, operation: Operation::Call, nonce: U256::from_u64(safe.nonce), ..Default::default() };
    Ok(Planned { tx, does, after, notes })
}

// --- the member and the row that sign ---

/// The public parts of the recovery words' two keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Public {
    /// The first key's public key.
    pub first: Word,
    /// The payment key's material.
    pub pays: Word,
}

/// Whether the words' first key is the member's manager now.
fn manages(member: &MemberState, first: &Word) -> bool {
    let key = &member.manager.key;
    !member.manager.is_empty() && key.material == *first && key.profile == Profile::LeanSphincsF.id() && key.rights & MANAGE != 0
}

/// The row through which the words' payment key approves transactions of `safe`: a live key of
/// theirs with the right to approve transactions, for any Safe or for this one.
fn paying_row(member: &MemberState, pays: &Word, safe: &Address) -> Option<(u8, Row)> {
    member.rows.iter().copied().find(|(_, row)| {
        let key = &row.key;
        key.profile == Profile::LeanSphincs160.id()
            && key.material == *pays
            && key.height == 0
            && key.rights & TX != 0
            && (key.scope == NONE || key.scope == *safe)
    })
}

const TYPE_ENDED: &str = "no longer accepts keys of the type leanSPHINCS:160-v1 on this network. The recovery words' payment key approves nothing there";

/// A member of the state by its address, as `--member` names it.
fn named<'a>(state: &'a State, address: &Address) -> Result<&'a MemberState, String> {
    state.member(address).ok_or_else(|| format!("The state that was read has nothing about the member {}. Read it with --member.", checksum(address)))
}

/// What to say when the words have no key in any of `members`.
fn not_these_words(members: &[&MemberState]) -> String {
    let list: Vec<String> = members.iter().map(|m| checksum(&m.address)).collect();
    format!(
        "These recovery words have no key in the member {}: they are not its manager's words, and no payment key of theirs is there. \
         If the wallet's words were changed, use the newest ones. If these words belong to another wallet, give that wallet's Safe with --safe or its member with --member.",
        list.join(" or ")
    )
}

/// The member and the row through which these words approve a transaction of the Safe. `wanted`:
/// the member that `--member` names. Otherwise every owner of the Safe that is a member is looked at.
pub fn voter<'a>(state: &'a State, safe: &SafeState, words: &Public, wanted: Option<&Address>, own_safe: impl Fn(&Address) -> Option<Address>) -> Result<(&'a MemberState, u8, Row), String> {
    let candidates: Vec<&MemberState> = match wanted {
        Some(address) => vec![named(state, address)?],
        None => state.members.iter().filter(|m| safe.owners.contains(&m.address)).collect(),
    };
    let here = format!("the Safe {}", checksum(&safe.address));
    if candidates.is_empty() {
        return Err(format!("No owner of {here} is a Winterlock member on {}. This tool has nothing to sign for it.", network(state.chain)?));
    }
    let mut found: Vec<(&MemberState, u8, Row)> =
        candidates.iter().filter_map(|m| paying_row(m, &words.pays, &safe.address).map(|(at, row)| (*m, at, row))).collect();
    match found.len() {
        1 => {
            let (member, at, row) = found.remove(0);
            if !member.lean160 {
                return Err(format!("The member {} {TYPE_ENDED}.", checksum(&member.address)));
            }
            Ok((member, at, row))
        }
        0 => Err(match candidates.iter().find(|m| manages(m, &words.first)) {
            Some(member) => {
                let shared = if own_safe(&member.address) == Some(safe.address) { String::new() } else { format!(" --safe {}", checksum(&safe.address)) };
                format!(
                    "The recovery words manage the member {}, but their payment key is not registered there for {here}. \
                     Run the register command{shared} first and send its transaction. Then run this command again.",
                    checksum(&member.address)
                )
            }
            None => not_these_words(&candidates),
        }),
        _ => Err(format!("More than one member of {here} has a payment key of these words. Name the one to sign through with --member.")),
    }
}

/// The context in which the payment key at the row `at` rows after `WORDS` signs a vote.
pub fn vote_context(chain: u64, member: &MemberState, at: u8, row: &Row) -> Context {
    Context { chain, owner: member.address, plan: member.plan, row: WORDS + u128::from(at), stamp: row.stamp }
}

// --- registering the payment key ---

/// The registration of the words' payment key at a member: the statement that its manager's key
/// and the payment key itself sign, and the key it writes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Registration {
    pub member: Address,
    pub target: u128,
    /// The row's number among the words' rows, and the key that it holds now, if any.
    pub at: u8,
    pub replaces: Option<Word>,
    pub key: Key,
    pub deadline: u64,
    /// The body of the grant and of the possession: abi.encode(target, head, key, deadline).
    pub body: Vec<u8>,
    /// The manager's context: both statements are signed in it.
    pub context: Context,
    pub does: String,
    pub notes: Vec<String>,
}

/// The member that these words manage: the one that `--member` names, or the only one of the state.
pub fn managed<'a>(state: &'a State, words: &Public, wanted: Option<&Address>) -> Result<&'a MemberState, String> {
    let candidates: Vec<&MemberState> = match wanted {
        Some(address) => vec![named(state, address)?],
        None => state.members.iter().collect(),
    };
    let managed: Vec<&&MemberState> = candidates.iter().filter(|m| manages(m, &words.first)).collect();
    match managed.as_slice() {
        [member] => Ok(member),
        [] if candidates.is_empty() => Err("The state that was read holds no Winterlock member. Read it with --member or --safe.".into()),
        [] => Err(format!(
            "These recovery words do not manage the member {}. Only the words that manage a member can register a payment key there. \
             If the wallet's words were changed, use the newest ones.",
            candidates.iter().map(|m| checksum(&m.address)).collect::<Vec<_>>().join(" or ")
        )),
        _ => Err("These recovery words manage more than one member here. Name one with --member.".into()),
    }
}

/// The registration of the words' payment key for `safe`: at the row `WORDS` for the wallet's own
/// Safe, at the first empty row after it for a shared one. `replace`: put it in the own Safe's row
/// also where that holds another key.
pub fn registration(state: &State, member: &MemberState, words: &Public, safe: &Address, own: bool, replace: bool) -> Result<Registration, String> {
    let name = checksum(&member.address);
    if !manages(member, &words.first) {
        return Err(format!("These recovery words do not manage the member {name}."));
    }
    if !member.lean160 {
        return Err(format!("The member {name} {TYPE_ENDED}, and it takes no new key of that type."));
    }
    if *safe == NONE || *safe == member.address {
        return Err("The payment key needs the address of the Safe that it pays from.".into());
    }
    if let Some((at, _)) = paying_row(member, &words.pays, safe) {
        return Err(format!(
            "The recovery words' payment key is registered for the Safe {} already (row {at} of the words' rows). There is nothing to register.",
            checksum(safe)
        ));
    }
    let mut notes = Vec::new();
    let mut replaces = None;
    let at = if own {
        let held = member.row(0);
        if !held.is_empty() && !replace {
            return Err(format!(
                "The row of the words' payment key holds another key ({}), most likely that of recovery words that were replaced. \
                 Run register with --replace to put these words' key in its place.",
                encode0x(&held.key.material)
            ));
        }
        if !held.is_empty() {
            notes.push(format!("This replaces the key that the row holds now ({}). That key approves nothing afterwards.", encode0x(&held.key.material)));
            replaces = Some(held.key.material);
        }
        0
    } else {
        (1..WORDS_ROWS as u8)
            .find(|at| member.row(*at).is_empty())
            .ok_or_else(|| format!("All {} rows for shared Safes hold a key in the member {name}.", WORDS_ROWS - 1))?
    };
    let target = WORDS + u128::from(at);
    let key = Key { profile: Profile::LeanSphincs160.id(), material: words.pays, scope: *safe, start: 0, height: 0, rights: TX };
    let deadline = state.time.checked_add(DEADLINE_WINDOW).ok_or("The block's time is out of range.")?;
    if !own {
        notes.push("The wallet's extension does not know this row. It counts it as a key that it did not set up.".into());
    }
    Ok(Registration {
        member: member.address,
        target,
        at,
        replaces,
        key,
        deadline,
        body: abi::edit_body(target, &member.head, &key, deadline),
        context: Context { chain: state.chain, owner: member.address, plan: member.plan, row: 0, stamp: member.manager.stamp },
        does: format!(
            "The member {name} takes the recovery words' payment key for the Safe {}, at row {at} of the words' rows. \
             The key can then approve transactions of this Safe, and nothing else.",
            checksum(safe)
        ),
        notes,
    })
}

// --- the Safe's signatures ---

/// One owner's part of a Safe's signatures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    /// A contract owner's signature: for a member, the envelope of its vote.
    Contract { owner: Address, data: Vec<u8> },
    /// An owner that sends the transaction itself, and so approves it.
    Sender(Address),
    /// An ECDSA signature of the SafeTx hash: r, s and v.
    Ecdsa { owner: Address, signature: [u8; 65] },
}

impl Part {
    pub fn owner(&self) -> &Address {
        match self {
            Part::Contract { owner, .. } | Part::Sender(owner) | Part::Ecdsa { owner, .. } => owner,
        }
    }
}

/// Whether a member's envelope is a vote on this transaction of this Safe: its second and third
/// words name a transaction and the Safe, and the ten words after them are the transaction's. Its
/// proof is not checked here: the member does that.
pub fn is_vote_on(envelope: &[u8], safe: &Address, tx: &SafeTx) -> bool {
    envelope.len() >= 448
        && envelope[32..64] == word_u64(0)
        && envelope[64..96] == word_address(safe)
        && envelope[96..416] == tx.encode()
        && envelope[416..448] == word_u64((envelope.len() - 448) as u64)
}

/// Checks the parts of the other owners before this member signs its own: each is of another
/// owner of the Safe, each member's part is for this transaction, and with this member's part
/// they are exactly as many as the Safe's threshold. `complete`: false for `--export`, which
/// gives one part and leaves the count to the one who puts the transaction together.
pub fn check_parts(member: &Address, others: &[Part], safe: &SafeState, tx: &SafeTx, complete: bool) -> Result<(), String> {
    for (n, part) in others.iter().enumerate() {
        let name = checksum(part.owner());
        if part.owner() == member {
            return Err(format!("{name} is the member that these recovery words sign through. Its part is made here: give only the other owners' parts."));
        }
        if !safe.owners.contains(part.owner()) {
            return Err(format!("{name} is not an owner of the Safe {}, so its approval does not count.", checksum(&safe.address)));
        }
        if others[..n].iter().any(|before| before.owner() == part.owner()) {
            return Err(format!("{name} approves twice. Each owner gives one part."));
        }
        if let Part::Contract { data, .. } = part
            && !is_vote_on(data, &safe.address, tx)
        {
            return Err(format!("The part of {name} is not for this transaction of this Safe. All parts must be made for the same transaction, with the same nonce."));
        }
    }
    let (have, need) = (1 + others.len() as u64, safe.threshold);
    if complete && have < need {
        return Err(format!(
            "This Safe needs the approval of {need} owners, and this gives {have}. Add the others with --sender, --with or --with-signature, or print this member's part with --export."
        ));
    }
    if complete && have > need {
        return Err(format!("This Safe needs the approval of {need} owners, and this gives {have}. Give exactly {need}: the Safe reads no more."));
    }
    Ok(())
}

/// The Safe's signatures: one part of 65 bytes for each owner, in the order of the owners'
/// addresses, then the data of the contract owners' parts, each with its length before it.
pub fn pack(parts: &[Part]) -> Vec<u8> {
    let mut sorted: Vec<&Part> = parts.iter().collect();
    sorted.sort_by_key(|part| *part.owner());
    let mut out = Vec::new();
    let mut data_at = 65 * sorted.len() as u64;
    for part in &sorted {
        match part {
            Part::Contract { owner, data } => {
                out.extend_from_slice(&word_address(owner));
                out.extend_from_slice(&word_u64(data_at));
                out.push(0);
                data_at += 32 + data.len() as u64;
            }
            Part::Sender(owner) => {
                out.extend_from_slice(&word_address(owner));
                out.extend_from_slice(&[0; 32]);
                out.push(1);
            }
            Part::Ecdsa { signature, .. } => out.extend_from_slice(signature),
        }
    }
    for part in &sorted {
        if let Part::Contract { data, .. } = part {
            out.extend_from_slice(&word_u64(data.len() as u64));
            out.extend_from_slice(data);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi::word_u128;
    use crate::state::tests::{EOA, SAFE, member_state, payment_key, safe_state, state};
    use winterlock_core::hex::{decode, encode, h20};
    use winterlock_request::member;

    const NEW: Address = h20("00000000000000000000000000000000000000f1");
    const OTHER: Address = h20("00000000000000000000000000000000000000f2");
    const FIRST: Word = [0x11; 32];
    const PAYS: Word = [0x21; 32];
    const WORDS_KEYS: Public = Public { first: FIRST, pays: PAYS };

    fn me() -> Address {
        member(&FIRST).unwrap()
    }

    fn own(_: &Address) -> Option<Address> {
        Some(SAFE)
    }

    #[test]
    fn every_transaction_has_no_fee_and_the_safes_nonce() {
        let safe = safe_state(vec![me()], 1);
        for what in [
            What::AddOwner { owner: NEW },
            What::SwapOwner { new_owner: NEW },
            What::Pay { to: NEW, value: U256::from_u64(5), data: vec![1, 2, 3, 4, 5] },
        ] {
            let tx = plan(&what, &safe, &me()).unwrap().tx;
            assert_eq!(tx.operation, Operation::Call, "{what:?}");
            assert_eq!((tx.safe_tx_gas, tx.base_gas, tx.gas_price), (U256::ZERO, U256::ZERO, U256::ZERO));
            assert_eq!((tx.gas_token, tx.refund_receiver, tx.nonce), (NONE, NONE, U256::from_u64(5)));
        }
    }

    /// `addOwnerWithThreshold` sets the threshold again. The tool gives it the number that was
    /// read, says that the transaction sets it, and never calls it "as now": the number read
    /// may be wrong.
    #[test]
    fn add_owner_sets_the_threshold_that_was_read_and_says_so() {
        let safe = safe_state(vec![me(), EOA], 2);
        let planned = plan(&What::AddOwner { owner: NEW }, &safe, &me()).unwrap();
        assert_eq!((planned.tx.to, planned.tx.value), (SAFE, U256::ZERO));
        assert_eq!(planned.tx.data, abi::add_owner(&NEW, 2));
        assert_eq!(planned.does, format!("The Safe adds the owner {}.", checksum(&NEW)));
        assert_eq!(planned.after, After::Sets { threshold: 2, owners: 3 });
        // a Safe that really needs 1 of 2, read as 2 of 2: the plan shows the 2 that it would set
        let claimed = safe_state(vec![me(), EOA], 2);
        assert_eq!(plan(&What::AddOwner { owner: NEW }, &claimed, &me()).unwrap().after, After::Sets { threshold: 2, owners: 3 });
        for what in [What::AddOwner { owner: NEW }, What::RemoveOwner { owner: EOA }, What::SwapOwner { new_owner: NEW }] {
            let planned = plan(&what, &safe_state(vec![me(), EOA, OTHER], 2), &me()).unwrap();
            assert!(!planned.does.contains("as now") && planned.notes.iter().all(|note| !note.contains("as now")), "{planned:?}");
        }
        for (bad, why) in [(NONE, "can't be an owner"), (SENTINEL, "can't be an owner"), (SAFE, "its own owner"), (EOA, "already"), (me(), "already")] {
            let refused = plan(&What::AddOwner { owner: bad }, &safe, &me()).unwrap_err();
            assert!(refused.contains(why), "{refused}");
        }
    }

    #[test]
    fn remove_owner_names_the_owner_before_and_lowers_the_threshold_only_if_it_must() {
        // getOwners' order is the list's: the owner before the first is the sentinel
        let safe = safe_state(vec![NEW, me(), EOA], 2);
        let first = plan(&What::RemoveOwner { owner: NEW }, &safe, &me()).unwrap();
        assert_eq!(first.tx.data, abi::remove_owner(&SENTINEL, &NEW, 2));
        assert_eq!(first.does, format!("The Safe removes its owner {}.", checksum(&NEW)));
        assert_eq!(first.after, After::Sets { threshold: 2, owners: 2 });
        assert!(first.notes.is_empty());
        let last = plan(&What::RemoveOwner { owner: EOA }, &safe, &me()).unwrap();
        assert_eq!(last.tx.data, abi::remove_owner(&me(), &EOA, 2));
        // two owners that both approve: one is left, so the threshold must go to 1
        let pair = safe_state(vec![EOA, me()], 2);
        let itself = plan(&What::RemoveOwner { owner: me() }, &pair, &me()).unwrap();
        assert_eq!(itself.tx.data, abi::remove_owner(&EOA, &me(), 1));
        assert_eq!(itself.after, After::Sets { threshold: 1, owners: 1 });
        assert!(itself.notes[0].contains("The threshold goes down from 2 to 1"), "{:?}", itself.notes);
        assert!(itself.notes.iter().any(|n| n.contains("your recovery words approve nothing")));
        assert!(itself.notes.iter().any(|n| n.contains("locked for good")));

        assert!(plan(&What::RemoveOwner { owner: OTHER }, &safe, &me()).unwrap_err().contains("is not an owner"));
        let alone = safe_state(vec![me()], 1);
        assert!(plan(&What::RemoveOwner { owner: me() }, &alone, &me()).unwrap_err().contains("only owner"));
    }

    #[test]
    fn swap_owner_replaces_the_member_and_warns() {
        let safe = safe_state(vec![EOA, me()], 1);
        let planned = plan(&What::SwapOwner { new_owner: NEW }, &safe, &me()).unwrap();
        assert_eq!(planned.tx.data, abi::swap_owner(&EOA, &me(), &NEW));
        assert_eq!((planned.tx.to, &planned.after), (SAFE, &After::Keeps));
        assert!(planned.notes.iter().any(|n| n.contains("locked for good")));
        assert!(planned.notes.iter().any(|n| n.contains("add-owner, then a test transaction")));
        for bad in [NONE, SENTINEL, SAFE, EOA, me()] {
            assert!(plan(&What::SwapOwner { new_owner: bad }, &safe, &me()).is_err(), "{}", encode(&bad));
        }
    }

    #[test]
    fn a_payment_is_any_call() {
        let safe = safe_state(vec![me()], 1);
        let pay = |to, value: u64, data: &str| plan(&What::Pay { to, value: U256::from_u64(value), data: decode(data).unwrap() }, &safe, &me());
        let eth = pay(NEW, 1_000_000_000_000_000, "").unwrap();
        assert_eq!((eth.tx.to, eth.tx.value, eth.tx.data.len()), (NEW, U256::from_u64(1_000_000_000_000_000), 0));
        assert_eq!(eth.does, format!("The Safe sends 0.001 ETH (1,000,000,000,000,000 wei) to {}, without data.", checksum(&NEW)));
        let call = pay(NEW, 0, "0x12345678aa").unwrap();
        assert!(call.does.contains("with 5 bytes of data (function 0x12345678) and sends no ETH"), "{}", call.does);
        let transfer = format!("0xa9059cbb{}{:064x}", encode(&word_address(&OTHER)), 2500);
        let token = pay(NEW, 0, &transfer).unwrap();
        assert!(token.does.contains(&format!("to transfer 2500 of the token's smallest units to {}", checksum(&OTHER))), "{}", token.does);
        assert_eq!((&eth.after, &call.after, &token.after), (&After::Keeps, &After::Keeps, &After::Keeps));
        // a call to the Safe itself is allowed, and said: the tool does not know what it sets
        let itself = pay(SAFE, 0, "0x694e80c30000000000000000000000000000000000000000000000000000000000000002").unwrap();
        assert!(itself.notes[0].contains("a call to the Safe itself"));
        assert_eq!(itself.after, After::Unknown);
        // nothing to itself: the way to use up a nonce, which cancels what was signed for it
        let cancel = pay(SAFE, 0, "").unwrap();
        assert_eq!((cancel.tx.to, cancel.tx.value, cancel.tx.data.len(), &cancel.after), (SAFE, U256::ZERO, 0, &After::Keeps));
        assert!(cancel.notes[0].contains("uses up the Safe's nonce 5"), "{:?}", cancel.notes);
        assert!(pay(NEW, 0, "0x01").unwrap().notes.is_empty());
        assert!(pay(NONE, 1, "").unwrap_err().contains("zero address"));
    }

    #[test]
    fn refuses_an_old_safe_and_a_member_that_is_no_owner() {
        let mut safe = safe_state(vec![me()], 1);
        assert!(plan(&What::AddOwner { owner: NEW }, &safe, &OTHER).unwrap_err().contains("is not an owner of the Safe"));
        // as FlatSafeOwner._safeFrom14: every version but those that start with 0., 1.0., 1.1., 1.2. and 1.3.
        for (version, ok) in [("1.3.0", false), ("1.2.0", false), ("0.1.0", false), ("1.0.0", false), ("1.1.1", false), ("1.4.0", true), ("1.4.1", true), ("1.5.0", true), ("1.4.1+L2", true), ("2.0.0", true)] {
            safe.version = version.into();
            assert_eq!(plan(&What::AddOwner { owner: NEW }, &safe, &me()).is_ok(), ok, "{version}");
        }
    }

    #[test]
    fn the_words_key_approves_through_its_row() {
        let safe = safe_state(vec![me(), EOA], 1);
        // a key of other words at the first row, then theirs for another Safe, then theirs for this one
        let member = member_state(FIRST, vec![(0, payment_key([0x99; 32], SAFE)), (2, payment_key(PAYS, OTHER)), (7, payment_key(PAYS, SAFE))]);
        let held = state(Some(safe.clone()), vec![member.clone()]);
        let (found, at, row) = voter(&held, &safe, &WORDS_KEYS, None, own).unwrap();
        assert_eq!((found.address, at, row.key.scope), (me(), 7, SAFE));
        let context = vote_context(held.chain, found, at, &row);
        assert_eq!((context.chain, context.owner, context.plan), (11_155_111, me(), member.plan));
        assert_eq!((context.row, context.stamp), (WORDS + 7, row.stamp));
        // a key for any Safe counts, one without the right to approve transactions does not
        let mut any = payment_key(PAYS, NONE);
        let anywhere = state(Some(safe.clone()), vec![member_state(FIRST, vec![(3, any)])]);
        assert_eq!(voter(&anywhere, &safe, &WORDS_KEYS, None, own).unwrap().1, 3);
        any.rights = 16;
        let messages = state(Some(safe.clone()), vec![member_state(FIRST, vec![(3, any)])]);
        assert!(voter(&messages, &safe, &WORDS_KEYS, None, own).unwrap_err().contains("Run the register command first"));
    }

    #[test]
    fn says_why_the_words_cannot_approve() {
        let safe = safe_state(vec![me(), EOA], 1);
        // their first key manages the member, but no payment key of theirs is there: register helps
        let unregistered = state(Some(safe.clone()), vec![member_state(FIRST, vec![])]);
        let register = voter(&unregistered, &safe, &WORDS_KEYS, None, own).unwrap_err();
        assert!(register.contains("Run the register command first"), "{register}");
        // for a Safe that is not the member's own, with its address
        let shared = voter(&unregistered, &safe, &WORDS_KEYS, None, |_| Some(OTHER)).unwrap_err();
        assert!(shared.contains(&format!("Run the register command --safe {} first", checksum(&SAFE))), "{shared}");
        // other words: neither key is theirs
        let stranger = Public { first: [0x77; 32], pays: [0x78; 32] };
        let not_theirs = voter(&unregistered, &safe, &stranger, None, own).unwrap_err();
        assert!(not_theirs.contains("have no key in the member") && not_theirs.contains("--member"), "{not_theirs}");
        // a Safe without any member
        let plain = safe_state(vec![EOA], 1);
        let none = voter(&state(Some(plain.clone()), vec![member_state(FIRST, vec![])]), &plain, &WORDS_KEYS, None, own).unwrap_err();
        assert!(none.contains("No owner of the Safe") && none.contains("on Sepolia"), "{none}");
        // a member that the state does not hold
        let missing = voter(&unregistered, &safe, &WORDS_KEYS, Some(&OTHER), own).unwrap_err();
        assert!(missing.contains("has nothing about the member"), "{missing}");
        // the key type ended at the member
        let mut ended = member_state(FIRST, vec![(0, payment_key(PAYS, SAFE))]);
        ended.lean160 = false;
        let refused = voter(&state(Some(safe.clone()), vec![ended]), &safe, &WORDS_KEYS, None, own).unwrap_err();
        assert!(refused.contains("no longer accepts keys of the type leanSPHINCS:160-v1"), "{refused}");
    }

    #[test]
    fn two_members_with_the_words_key_need_a_name() {
        let other = member_state([0x12; 32], vec![(1, payment_key(PAYS, SAFE))]);
        let mine = member_state(FIRST, vec![(0, payment_key(PAYS, SAFE))]);
        let safe = safe_state(vec![mine.address, other.address], 2);
        let held = state(Some(safe.clone()), vec![mine.clone(), other.clone()]);
        assert!(voter(&held, &safe, &WORDS_KEYS, None, own).unwrap_err().contains("--member"));
        assert_eq!(voter(&held, &safe, &WORDS_KEYS, Some(&other.address), own).unwrap().0.address, other.address);
    }

    #[test]
    fn registers_at_the_own_row_or_the_first_empty_one() {
        let member = member_state(FIRST, vec![]);
        let held = state(None, vec![member.clone()]);
        let own_row = registration(&held, &member, &WORDS_KEYS, &SAFE, true, false).unwrap();
        assert_eq!((own_row.member, own_row.target, own_row.deadline), (me(), WORDS, held.time + 3_600));
        assert_eq!((own_row.at, own_row.replaces), (0, None));
        assert_eq!(own_row.key, Key { profile: Profile::LeanSphincs160.id(), material: PAYS, scope: SAFE, start: 0, height: 0, rights: 8 });
        assert_eq!(own_row.body, abi::edit_body(WORDS, &member.head, &own_row.key, held.time + 3_600));
        assert_eq!(own_row.context, Context { chain: held.chain, owner: me(), plan: member.plan, row: 0, stamp: member.manager.stamp });
        assert!(own_row.notes.is_empty());
        // both statements have a digest that the core takes: a grant and a possession of this key
        assert!(own_row.context.operation_digest(1, &own_row.body).is_ok() && own_row.context.operation_digest(2, &own_row.body).is_ok());

        // a shared Safe: the first empty row after the own Safe's
        let busy = member_state(FIRST, vec![(0, payment_key(PAYS, SAFE)), (1, payment_key([0x99; 32], EOA)), (3, payment_key(PAYS, EOA))]);
        let shared = registration(&state(None, vec![busy.clone()]), &busy, &WORDS_KEYS, &OTHER, false, false).unwrap();
        assert_eq!((shared.target, shared.at, shared.replaces, shared.key.scope), (WORDS + 2, 2, None, OTHER));
        assert!(shared.notes[0].contains("extension does not know this row"));
        // registered already, for this Safe or for any
        for safe in [SAFE, EOA] {
            let again = registration(&state(None, vec![busy.clone()]), &busy, &WORDS_KEYS, &safe, safe == SAFE, false).unwrap_err();
            assert!(again.contains("registered for the Safe") && again.contains("nothing to register"), "{again}");
        }
        let full = member_state(FIRST, (1..32).map(|at| (at, payment_key([0x99; 32], EOA))).collect());
        assert!(registration(&state(None, vec![full.clone()]), &full, &WORDS_KEYS, &OTHER, false, false).unwrap_err().contains("All 31 rows"));
    }

    #[test]
    fn replaces_the_own_row_only_when_asked() {
        // after a change of words that stopped half way: the manager is new, the payment key is the old words'
        let half = member_state(FIRST, vec![(0, payment_key([0x99; 32], SAFE))]);
        let held = state(None, vec![half.clone()]);
        let refused = registration(&held, &half, &WORDS_KEYS, &SAFE, true, false).unwrap_err();
        assert!(refused.contains("--replace") && refused.contains(&encode0x(&[0x99; 32])), "{refused}");
        let replaced = registration(&held, &half, &WORDS_KEYS, &SAFE, true, true).unwrap();
        assert_eq!((replaced.target, replaced.replaces), (WORDS, Some([0x99; 32])));
        assert!(replaced.notes[0].contains("replaces the key"));
    }

    #[test]
    fn only_the_managers_words_register() {
        let member = member_state(FIRST, vec![]);
        let held = state(None, vec![member.clone(), member_state([0x12; 32], vec![])]);
        assert_eq!(managed(&held, &WORDS_KEYS, None).unwrap().address, me());
        let stranger = Public { first: [0x77; 32], pays: PAYS };
        assert!(managed(&held, &stranger, None).unwrap_err().contains("do not manage the member"));
        assert!(managed(&held, &WORDS_KEYS, Some(&member_state([0x12; 32], vec![]).address)).unwrap_err().contains("do not manage"));
        assert!(managed(&state(None, vec![]), &WORDS_KEYS, None).unwrap_err().contains("holds no Winterlock member"));
        assert!(registration(&held, &member, &stranger, &SAFE, true, false).unwrap_err().contains("do not manage"));
        // a manager's key of another type, or without the right to manage, is not theirs to use
        let mut weak = member.clone();
        weak.manager.key.rights = 2;
        assert!(managed(&state(None, vec![weak]), &WORDS_KEYS, None).is_err());
        let mut ended = member.clone();
        ended.lean160 = false;
        assert!(registration(&held, &ended, &WORDS_KEYS, &SAFE, true, false).unwrap_err().contains("takes no new key"));
        for bad in [NONE, me()] {
            assert!(registration(&held, &member, &WORDS_KEYS, &bad, true, false).is_err());
        }
    }

    fn envelope(safe: &Address, tx: &SafeTx, proof: &[u8]) -> Vec<u8> {
        [&word_u128(WORDS)[..], &word_u64(0), &word_address(safe), &tx.encode(), &word_u64(proof.len() as u64), proof].concat()
    }

    /// One member's part is the app's `contractSignature` (app/src/lib/safe.ts): the owner, the
    /// place 65, a zero byte, the length and the envelope.
    #[test]
    fn one_members_signature() {
        let data = vec![0xee; 70];
        let packed = pack(&[Part::Contract { owner: NEW, data: data.clone() }]);
        assert_eq!(packed, [&word_address(&NEW)[..], &word_u64(65), &[0], &word_u64(70), &data].concat());
    }

    /// Several parts are the app's `pack`: by address, the 65-byte parts first, and each contract
    /// part's place counted from the start.
    #[test]
    fn parts_go_in_the_order_of_the_owners_addresses() {
        let (low, mid, high, top) = (h20("0000000000000000000000000000000000000a01"), h20("0000000000000000000000000000000000000b02"), h20("0000000000000000000000000000000000000c03"), h20("ff00000000000000000000000000000000000000"));
        let mut signature = [0x5a; 65];
        signature[64] = 27;
        let parts = [
            Part::Contract { owner: top, data: vec![0x11; 40] },
            Part::Sender(mid),
            Part::Contract { owner: low, data: vec![0x22; 33] },
            Part::Ecdsa { owner: high, signature },
        ];
        let packed = pack(&parts);
        let expected = [
            // low: a contract part, its data right after the four parts
            &word_address(&low)[..], &word_u64(4 * 65), &[0],
            // mid: the sender
            &word_address(&mid), &[0; 32], &[1],
            // high: r, s, v
            &signature,
            // top: its data after low's 32 + 33 bytes
            &word_address(&top), &word_u64(4 * 65 + 65), &[0],
            &word_u64(33), &[0x22; 33],
            &word_u64(40), &[0x11; 40],
        ]
        .concat();
        assert_eq!(packed, expected);
        // the order given does not matter
        let mut reversed = parts.to_vec();
        reversed.reverse();
        assert_eq!(pack(&reversed), expected);
    }

    #[test]
    fn parts_must_be_the_owners_and_as_many_as_the_threshold() {
        let safe = safe_state(vec![me(), EOA, NEW], 2);
        let tx = plan(&What::Pay { to: OTHER, value: U256::from_u64(1), data: vec![] }, &safe, &me()).unwrap().tx;
        let check = |others: &[Part]| check_parts(&me(), others, &safe, &tx, true);
        assert!(check(&[Part::Sender(EOA)]).is_ok());
        assert!(check(&[Part::Ecdsa { owner: NEW, signature: [1; 65] }]).is_ok());
        let few = check(&[]).unwrap_err();
        assert!(few.contains("needs the approval of 2 owners, and this gives 1") && few.contains("--export"), "{few}");
        let many = check(&[Part::Sender(EOA), Part::Ecdsa { owner: NEW, signature: [1; 65] }]).unwrap_err();
        assert!(many.contains("Give exactly 2"), "{many}");
        assert!(check(&[Part::Sender(OTHER)]).unwrap_err().contains("is not an owner"));
        assert!(check(&[Part::Sender(me())]).unwrap_err().contains("give only the other owners' parts"));
        let three = safe_state(vec![me(), EOA, NEW], 3);
        let twice = check_parts(&me(), &[Part::Sender(EOA), Part::Ecdsa { owner: EOA, signature: [1; 65] }], &three, &tx, true).unwrap_err();
        assert!(twice.contains("approves twice"), "{twice}");
        // one part for another to put together: the count is theirs
        assert!(check_parts(&me(), &[], &safe, &tx, false).is_ok());
        // a Safe that needs one approval takes the member's part alone
        let alone = safe_state(vec![me(), EOA], 1);
        assert!(check_parts(&me(), &[], &alone, &tx, true).is_ok());
        assert!(check_parts(&me(), &[Part::Sender(EOA)], &alone, &tx, true).unwrap_err().contains("Give exactly 1"));
    }

    #[test]
    fn another_members_part_must_be_for_the_same_transaction() {
        let other = member(&[0x12; 32]).unwrap();
        let safe = safe_state(vec![me(), other], 2);
        let tx = plan(&What::Pay { to: OTHER, value: U256::from_u64(1), data: vec![] }, &safe, &me()).unwrap().tx;
        let theirs = |data: Vec<u8>| check_parts(&me(), &[Part::Contract { owner: other, data }], &safe, &tx, true);
        assert!(theirs(envelope(&SAFE, &tx, &[8; 64])).is_ok());
        // another nonce, another amount, another Safe, a message, a cut proof
        let later = SafeTx { nonce: U256::from_u64(6), ..tx.clone() };
        let more = SafeTx { value: U256::from_u64(2), ..tx.clone() };
        for bad in [envelope(&SAFE, &later, &[8; 64]), envelope(&SAFE, &more, &[8; 64]), envelope(&OTHER, &tx, &[8; 64])] {
            assert!(theirs(bad).unwrap_err().contains("not for this transaction"));
        }
        let mut message = envelope(&SAFE, &tx, &[8; 64]);
        message[63] = 2;
        assert!(theirs(message).is_err());
        let mut cut = envelope(&SAFE, &tx, &[8; 64]);
        cut.pop();
        assert!(theirs(cut).is_err());
        assert!(theirs(vec![]).is_err());
    }
}
