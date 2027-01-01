//! winterlock-exit: recovery words in, a signed Safe transaction out. For the case that
//! Winterlock's relayer and extension are not available. Test networks only, unaudited.
//!
//! The tool sends nothing. It prints `to` and `data` of a transaction, which the user sends from
//! any account. It reads a network only through a `curl` child process, and only with `--rpc`.
//! The recovery words come on standard input and are never printed or written to a file.

mod abi;
mod act;
mod args;
mod chain;
mod keys;
mod records;
mod sign;
mod state;

use std::io::Write;
use std::path::Path;
use std::process::ExitCode;
use std::time::{SystemTime, UNIX_EPOCH};

use winterlock_core::hex::{checksum, encode0x};

use abi::{Address, Word};
use act::{Part, Public, What};
use args::{Action, Command, Source, Task};
use chain::Rpc;
use keys::Keys;
use records::Records;
use state::{ReadError, State, network};

/// How a run ends without a transaction to send.
#[derive(Debug, PartialEq, Eq)]
enum Failure {
    /// The command line is wrong: exit code 2.
    Usage(String),
    /// Refused, with the reason: exit code 1. Nothing was printed to send.
    Refused(String),
}

impl From<String> for Failure {
    fn from(why: String) -> Failure {
        Failure::Refused(why)
    }
}

impl From<&str> for Failure {
    fn from(why: &str) -> Failure {
        Failure::Refused(why.into())
    }
}

/// How a run ends otherwise.
#[derive(Debug, PartialEq, Eq)]
enum Done {
    /// Exit code 0.
    Ok,
    /// The transaction was printed, but the test on the network says it would fail: exit code 3.
    WouldFail,
}

/// The endpoint at a URL.
type Endpoint<'a> = dyn Fn(&str) -> Result<Box<dyn Rpc + 'a>, String> + 'a;

/// What a run needs from outside: the words, the endpoints, the clock and where to print.
struct Env<'a> {
    words: &'a mut dyn FnMut() -> Result<Vec<u8>, String>,
    endpoint: &'a Endpoint<'a>,
    /// This computer's clock, in Unix seconds.
    now: u64,
    out: &'a mut dyn Write,
    err: &'a mut dyn Write,
}

fn main() -> ExitCode {
    let mut args = Vec::new();
    for arg in std::env::args_os().skip(1) {
        match arg.into_string() {
            Ok(arg) => args.push(arg),
            Err(_) => {
                eprintln!("An argument is not text.");
                return ExitCode::from(2);
            }
        }
    }
    let (mut out, mut err) = (std::io::stdout(), std::io::stderr());
    let mut env = Env {
        words: &mut keys::read_words,
        endpoint: &|url| Ok(Box::new(chain::Curl::new(url)?) as Box<dyn Rpc>),
        now: SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs()),
        out: &mut out,
        err: &mut err,
    };
    match run(&args, &mut env) {
        Ok(Done::Ok) => ExitCode::SUCCESS,
        Ok(Done::WouldFail) => ExitCode::from(3),
        Err(Failure::Usage(why)) => {
            eprintln!("{why}");
            ExitCode::from(2)
        }
        Err(Failure::Refused(why)) => {
            eprintln!("{why}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[String], env: &mut Env) -> Result<Done, Failure> {
    match args::parse(args).map_err(Failure::Usage)? {
        Command::Help => print(env.out, args::USAGE.trim_end()),
        Command::Version => print(env.out, &format!("winterlock-exit {}", env!("CARGO_PKG_VERSION"))),
        Command::Addresses => addresses(env),
        Command::Read { rpc, safe, member, out } => read(env, &rpc, safe, member, &out),
        Command::Act(action) => {
            let keys = read_keys(env)?;
            match action.task.clone() {
                Task::Safe(what) => transact(env, &action, &what, keys),
                Task::Register { replace } => register(env, &action, replace, keys),
            }
        }
    }
}

fn print(to: &mut dyn Write, text: &str) -> Result<Done, Failure> {
    writeln!(to, "{text}").map_err(|e| format!("Could not print: {e}"))?;
    Ok(Done::Ok)
}

/// The keys of the words on standard input. The line is cleared before anything else happens.
fn read_keys(env: &mut Env) -> Result<Keys, Failure> {
    let mut line = (env.words)()?;
    let keys = Keys::from_line(&line);
    keys::clear(&mut line);
    Ok(keys?)
}

/// A time in Unix seconds as a date and a time of day, UTC.
fn utc(time: u64) -> String {
    // Days to a date, by Howard Hinnant's `civil_from_days`.
    let (days, second) = ((time / 86_400) as i64, time % 86_400);
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let (day, month) = (doy - (153 * mp + 2) / 5 + 1, if mp < 10 { mp + 3 } else { mp - 9 });
    let year = yoe + era * 400 + i64::from(month <= 2);
    format!("{year:04}-{month:02}-{day:02} {:02}:{:02}:{:02} UTC", second / 3_600, second % 3_600 / 60, second % 60)
}

fn write_file(path: &Path, text: &str) -> Result<(), Failure> {
    std::fs::write(path, text).map_err(|e| Failure::Refused(format!("Could not write {}: {e}", path.display())))
}

// --- addresses ---

fn addresses(env: &mut Env) -> Result<Done, Failure> {
    let keys = read_keys(env)?;
    let member = keys.member()?;
    let first = keys.manager.public_key();
    let pays = keys.pays.public_key();
    let material = keys.material();
    drop(keys);
    let text = format!(
        "\
These addresses and keys are public. They follow from the recovery words alone, on every network.

Member:       {member}
              The Safe's owner, if these are the wallet's first recovery words.
Own Safe:     {safe}
              The Safe that the wallet sets up for this member on the test networks.

First key:    {first}
              Type leanSPHINCS-f. It creates the member, and it manages the member
              until the recovery words are changed.

Payment key:  {pays}
              Type leanSPHINCS:160-v1 (experimental: tested, not proved). 40 bytes:
  first half:   {seed}
  second half:  {root}
  material:     {material}
              The material is keccak256 of the 40 bytes. A member stores it.",
        member = checksum(&member),
        safe = checksum(&keys::own_safe(&member)),
        first = encode0x(&first),
        pays = encode0x(&pays),
        seed = encode0x(&pays[..20]),
        root = encode0x(&pays[20..]),
        material = encode0x(&material),
    );
    print(env.out, &text)
}

// --- read ---

/// What was read, for a person.
fn summary(state: &State) -> Result<String, String> {
    let mut text = format!("Network:  {} (chain id {}), block {} of {}\n", network(state.chain)?, state.chain, state.block, utc(state.time));
    if let Some(safe) = &state.safe {
        text += &format!("Safe:     {} (version {}), nonce {}\n", checksum(&safe.address), safe.version, safe.nonce);
        text += &format!("Owners:   {}, and {} of them must approve a transaction\n", safe.owners.len(), safe.threshold);
        for owner in &safe.owners {
            let kind = if state.member(owner).is_some() { "a Winterlock member" } else { "another kind of owner" };
            text += &format!("          {} ({kind})\n", checksum(owner));
        }
    }
    for member in &state.members {
        text += &format!("Member:   {}, {} live keys\n", checksum(&member.address), member.row_count);
        text += &format!("          manager's key {}\n", encode0x(&member.manager.key.material));
        for (at, row) in &member.rows {
            let scope = if row.key.scope == [0; 20] { "any Safe".into() } else { format!("the Safe {}", checksum(&row.key.scope)) };
            text += &format!("          words' row {at}: key {} for {scope}\n", encode0x(&row.key.material));
        }
        if member.rows.is_empty() {
            text += "          no key in the words' rows\n";
        }
    }
    Ok(text)
}

fn read(env: &mut Env, url: &str, safe: Option<Address>, member: Option<Address>, out: &Path) -> Result<Done, Failure> {
    let rpc = (env.endpoint)(url)?;
    let asked: Vec<Address> = member.into_iter().collect();
    let mut note = "";
    let state = match (safe, member) {
        (Some(safe), _) => state::read(&*rpc, Some(safe), &asked),
        // The member alone: with its own Safe, where there is one.
        (None, Some(member)) => match state::read(&*rpc, Some(keys::own_safe(&member)), &asked) {
            Err(ReadError::NoSafe(_)) => {
                note = "The member's own Safe is not on this network, so the file holds no Safe. Name a Safe with --safe to act on it.\n";
                state::read(&*rpc, None, &asked)
            }
            other => other,
        },
        (None, None) => unreachable!("the arguments name one of them"),
    }
    .map_err(|e| e.to_string())?;
    write_file(out, &format!("{}\n", serde_json::to_string_pretty(&state.to_json()).expect("JSON")))?;
    print(env.out, &format!("{}{note}Wrote {}. An action takes it with --state.", summary(&state)?, out.display()))
}

// --- actions ---

/// The test of a transaction on the network.
#[derive(Debug, PartialEq, Eq)]
enum Test {
    /// No endpoint: the state came from a file.
    None,
    Pass { gas: u64 },
    Fail(String),
}

/// What an action prints.
struct Report<'a> {
    state: &'a State,
    safe: Option<Address>,
    /// The member and the row that sign.
    signer: String,
    does: &'a str,
    notes: Vec<String>,
    safe_tx: Option<(Word, u64)>,
    to: Address,
    data: &'a [u8],
    /// The account that sends: the one that must, or the one the test was made from.
    from: Option<(Address, bool)>,
    test: Test,
}

impl Report<'_> {
    /// The lines before the transaction itself: what it is and what it does.
    fn head(&self) -> Result<String, String> {
        let state = self.state;
        let mut text = format!("Network:      {} (chain id {})\n", network(state.chain)?, state.chain);
        if let Some(safe) = &self.safe {
            text += &format!("Safe:         {}\n", checksum(safe));
        }
        text += &format!("Signed by:    {}\n", self.signer);
        text += &format!("What it does: {}\n", self.does);
        for note in &self.notes {
            text += &format!("Note:         {note}\n");
        }
        if let Some((hash, nonce)) = &self.safe_tx {
            text += &format!("SafeTx hash:  {}\nSafe nonce:   {nonce}\n", encode0x(hash));
        }
        Ok(text)
    }

    fn text(&self) -> Result<String, String> {
        let state = self.state;
        let name = network(state.chain)?;
        let mut text = self.head()?;
        text += &match (&self.test, &self.from) {
            (Test::None, _) => format!(
                "Test:         Not tested: no --rpc was given. The state is that of block {} ({}).\n",
                state.block,
                utc(state.time)
            ),
            (Test::Pass { gas }, Some((from, _))) => format!("Test:         It would pass on the latest block, sent from {} (about {gas} gas).\n", checksum(from)),
            (Test::Pass { gas }, None) => format!("Test:         It would pass on the latest block (about {gas} gas).\n"),
            (Test::Fail(why), _) => format!("Test:         It would FAIL on the latest block: {why}\n              Do not send it as it is.\n"),
        };
        text += "\nThe transaction to send";
        text += &match &self.from {
            Some((from, true)) => format!(", from {} only (this owner approves by sending it):\n", checksum(from)),
            _ => ", from any account:\n".into(),
        };
        text += &format!("  to:     {}\n  value:  0\n  data:   {}\n\n", checksum(&self.to), encode0x(self.data));
        text += &format!("The same as one line of text, for a page or a tool that takes it so:\n{}\n\n", self.line());
        text += "Send it with any wallet or tool that can send a transaction with data. One such tool is Foundry's cast.\n";
        text += "Put the data above in the place of DATA and your endpoint in the place of URL, and add the option that names your sending account:\n";
        text += &format!("  cast send {} DATA --rpc-url URL\n\n", checksum(&self.to));
        text += &format!("This transaction acts on {name} only. If the Safe exists on other networks, run the command again for each of them.");
        Ok(text)
    }

    /// The transaction as one line of JSON, the content of the file of `--out`: the chain id as a
    /// number, then `to`, `value` (always "0": the Safe pays from its own balance) and `data`.
    fn line(&self) -> String {
        format!(r#"{{"chainId": {}, "to": "{}", "value": "0", "data": "{}"}}"#, self.state.chain, checksum(&self.to), encode0x(self.data))
    }
}

/// The state an action works on, and the endpoint it came from if it was read now.
/// `guessed`: the addresses among them that were not given but follow from the words.
fn load<'a>(env: &Env<'a>, action: &Action, safe: Option<Address>, members: &[Address], guessed: &[Address]) -> Result<(State, Option<Box<dyn Rpc + 'a>>), Failure> {
    match &action.source {
        Source::Rpc(url) => {
            let rpc = (env.endpoint)(url)?;
            let state = state::read(&*rpc, safe, members).map_err(|e| match e {
                ReadError::NoSafe(address) | ReadError::NoMember(address, _) if guessed.contains(&address) => format!(
                    "{e}\nThis address follows from the recovery words. If the wallet's recovery words were changed, its member kept the address \
                     that the first words gave: give it with --member, or give the Safe with --safe. If the wallet is on another network, use an endpoint of that network."
                ),
                e => e.to_string(),
            })?;
            Ok((state, Some(rpc)))
        }
        Source::State(path) => {
            let text = std::fs::read_to_string(path).map_err(|e| format!("Could not read {}: {e}", path.display()))?;
            let value = serde_json::from_str(&text).map_err(|_| format!("{} is not a JSON file.", path.display()))?;
            let state = State::from_json(&value)?;
            network(state.chain)?;
            Ok((state, None))
        }
    }
}

/// The wallet's own Safe of a member: what the wallet sets up on the test networks. A local test
/// chain has it elsewhere, and the command line says where.
fn own_safe(action: &Action, chain: u64, member: &Address) -> Option<Address> {
    action.own_safe.or_else(|| (!state::is_local(chain)).then(|| keys::own_safe(member)))
}

const LOCAL: &str = "On a local test chain the wallet's own Safe has another address: name it with --own-safe, or name the Safe with --safe.";

/// Compares what this tool computed with what the contracts compute for the same input. They
/// differ only if the contracts there are not the ones this tool was written for.
fn same(rpc: &dyn Rpc, block: u64, checks: &[(&str, Address, Vec<u8>, Word)]) -> Result<(), String> {
    let calls: Vec<(Address, Vec<u8>)> = checks.iter().map(|(_, to, data, _)| (*to, data.clone())).collect();
    for ((what, to, _, computed), answer) in checks.iter().zip(chain::calls(rpc, block, &calls)?) {
        let differs = || format!("{} computes another {what} than this tool. Nothing is signed.", checksum(to));
        let answer = answer.map_err(|why| format!("{} did not give its {what}: {why}. Nothing is signed.", checksum(to)))?;
        if abi::word(&answer).map_err(|_| differs())? != *computed {
            return Err(differs());
        }
    }
    Ok(())
}

/// Tests a transaction on the network. `expect`: what the call must return, if anything.
fn test(rpc: Option<&dyn Rpc>, from: Option<&Address>, to: &Address, data: &[u8], expect: Option<Word>) -> Result<Test, String> {
    let Some(rpc) = rpc else { return Ok(Test::None) };
    Ok(match chain::simulate(rpc, from, to, data)? {
        Ok((answer, _)) if expect.is_some_and(|word| answer != word) => Test::Fail("the Safe would not carry it out.".into()),
        Ok((_, gas)) => Test::Pass { gas },
        Err(why) => Test::Fail(why),
    })
}

/// Prints the report and writes the file of `--out`: never a transaction that failed its test, so
/// that whatever takes the file gets one that passed or could not be tested.
fn finish(env: &mut Env, action: &Action, report: &Report) -> Result<Done, Failure> {
    let failed = matches!(report.test, Test::Fail(_));
    let mut text = report.text()?;
    match &action.out {
        Some(path) if failed => text += &format!("\nNothing was written to {}, because the test failed.", path.display()),
        Some(path) => {
            write_file(path, &format!("{}\n", report.line()))?;
            text += &format!("\nWrote the transaction to {}.", path.display());
        }
        None => (),
    }
    print(env.out, &text)?;
    Ok(if failed { Done::WouldFail } else { Done::Ok })
}

/// A transaction of the Safe, approved through the member by the words' payment key.
fn transact(env: &mut Env, action: &Action, what: &What, keys: Keys) -> Result<Done, Failure> {
    let words = Public { first: keys.manager.public_key(), pays: keys.material() };
    // Without --safe and --member, the words are taken for the wallet's first: their member, its own Safe.
    let default_member = match action.member {
        Some(member) => member,
        None => keys.member()?,
    };
    let default_safe = action.safe.or(action.own_safe).unwrap_or_else(|| keys::own_safe(&default_member));
    let asked: Vec<Address> = if action.safe.is_some() { action.member.into_iter().collect() } else { vec![default_member] };
    let guessed = if action.safe.is_none() && action.member.is_none() { vec![default_member, default_safe] } else { Vec::new() };
    let (state, rpc) = load(env, action, Some(default_safe), &asked, &guessed)?;
    let rpc = rpc.as_deref();
    let safe = state.safe.as_ref().ok_or("The state file holds no Safe. Read the state again, with --safe.")?;
    if rpc.is_some() && action.safe.is_none() && action.own_safe.is_none() && state::is_local(state.chain) {
        return Err(LOCAL.into());
    }
    if let Some(wanted) = action.safe
        && wanted != safe.address
    {
        return Err(format!("The state file is about the Safe {}, not about the Safe that --safe names.", checksum(&safe.address)).into());
    }
    let (member, at, row) = act::voter(&state, safe, &words, action.member.as_ref(), |member| own_safe(action, state.chain, member))?;
    let planned = act::plan(what, safe, &member.address)?;
    let tx = &planned.tx;
    let context = act::vote_context(state.chain, member, at, &row);
    let hash = tx.hash(state.chain, &safe.address);
    let digest = sign::vote_digest(&context, &safe.address, tx)?;

    // The other owners' parts, checked before this member signs its own.
    let mut parts: Vec<Part> = action.sender.iter().map(|sender| Part::Sender(*sender)).collect();
    parts.extend(action.with.iter().map(|(owner, data)| Part::Contract { owner: *owner, data: data.clone() }));
    parts.extend(action.with_signature.iter().map(|(owner, signature)| Part::Ecdsa { owner: *owner, signature: *signature }));
    act::check_parts(&member.address, &parts, safe, tx, !action.export)?;
    for (owner, _) in &action.with {
        if state.member(owner).is_none() {
            return Err(format!("--with gives the part of a Winterlock member, and {} is not one. An ordinary owner approves with --sender or --with-signature.", checksum(owner)).into());
        }
    }
    if let Some(rpc) = rpc {
        same(
            rpc,
            state.block,
            &[
                ("hash of the transaction", safe.address, abi::get_transaction_hash(tx), hash),
                ("digest of the approval", member.address, abi::approval_digest(context.row, &safe.address, &hash, &tx.nonce), digest),
            ],
        )?;
    }

    let envelope = sign::vote(&keys, &Records::new(action.records.clone()), &context, &safe.address, tx)?;
    drop(keys);

    let mut notes = planned.notes.clone();
    let signer = format!("the member {}, with the key at row {} of the recovery words' rows", checksum(&member.address), at);
    if action.export {
        let report = Report { state: &state, safe: Some(safe.address), signer, does: &planned.does, notes, safe_tx: Some((hash, safe.nonce)), to: safe.address, data: &[], from: None, test: Test::None };
        let part = format!("{}:{}", checksum(&member.address), encode0x(&envelope));
        let needed = safe.threshold;
        let text = format!(
            "{}\nThis is the part of one owner. The Safe needs the approval of {needed}. The line below is this member's part.\n\
             The one who puts the transaction together gives it to the same command with --with, together with the other parts.",
            report.head()?
        );
        writeln!(env.err, "{text}").map_err(|e| format!("Could not print: {e}"))?;
        return print(env.out, &part);
    }
    parts.push(Part::Contract { owner: member.address, data: envelope });
    let data = abi::exec_transaction(tx, &act::pack(&parts));
    let from = action.sender.map(|sender| (sender, true)).or(action.from.map(|from| (from, false)));
    if !action.with_signature.is_empty() {
        notes.push("This tool does not check an ECDSA signature itself. The test on the network does, and the Safe does.".into());
    }
    let test = test(rpc, from.as_ref().map(|(from, _)| from), &safe.address, &data, Some(abi::word_u128(1)))?;
    let report = Report { state: &state, safe: Some(safe.address), signer, does: &planned.does, notes, safe_tx: Some((hash, safe.nonce)), to: safe.address, data: &data, from, test };
    finish(env, action, &report)
}

/// A transaction to the member: it takes the words' payment key, granted by the words' first key.
fn register(env: &mut Env, action: &Action, replace: bool, keys: Keys) -> Result<Done, Failure> {
    let words = Public { first: keys.manager.public_key(), pays: keys.material() };
    let default_member = match action.member {
        Some(member) => member,
        None => keys.member()?,
    };
    let guessed: Vec<Address> = if action.member.is_none() { vec![default_member] } else { Vec::new() };
    let (state, rpc) = load(env, action, action.safe, &[default_member], &guessed)?;
    let rpc = rpc.as_deref();
    let member = act::managed(&state, &words, action.member.as_ref())?;
    let own = own_safe(action, state.chain, &member.address);
    let (safe, is_own) = match (action.safe, own) {
        (Some(safe), own) => (safe, own == Some(safe)),
        (None, Some(own)) => (own, true),
        (None, None) => return Err(LOCAL.into()),
    };
    let planned = act::registration(&state, member, &words, &safe, is_own, replace)?;
    let ends = format!("{} (Unix time {})", utc(planned.deadline), planned.deadline);
    if rpc.is_none() && env.now > planned.deadline {
        return Err(format!(
            "The state file is of {}. A registration made from it must be in a block by {ends}, and by this computer's clock that time is over. Read the state again.",
            utc(state.time)
        )
        .into());
    }
    let (grant, possession) = sign::registration_digests(&planned)?;
    if let Some(rpc) = rpc {
        let digest = |possession| abi::edit_digest(0, planned.target, &planned.key, possession, planned.deadline);
        same(
            rpc,
            state.block,
            &[("digest of the grant", member.address, digest(false), grant), ("digest of the key's own proof", member.address, digest(true), possession)],
        )?;
    }

    let data = sign::registration(&keys, &Records::new(action.records.clone()), &planned)?;
    drop(keys);

    let mut notes = planned.notes.clone();
    if let Some(held) = state.safe.as_ref().filter(|held| held.address == safe && !held.owners.contains(&member.address)) {
        notes.push(format!(
            "The member is not an owner of the Safe {} now. The key approves there only after the Safe has added the member as an owner.",
            checksum(&held.address)
        ));
    }
    notes.push(format!("It must be in a block by {ends}: one hour after the block that was read. After that the member refuses it, and register must be run again."));
    let from = action.from.map(|from| (from, false));
    let test = test(rpc, action.from.as_ref(), &member.address, &data, None)?;
    let signer = format!("the member's manager key (the recovery words' first key) and the words' payment key, for the member {}", checksum(&member.address));
    let report = Report { state: &state, safe: None, signer, does: &planned.does, notes, safe_tx: None, to: member.address, data: &data, from, test };
    finish(env, action, &report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chain::tests::Fake;
    use crate::keys::tests::{ABANDON_12, ABANDON_24};
    use crate::records::tests::Folder;
    use crate::state::tests::{EOA, SAFE, endpoint, member_state, payment_key, safe_state, state};
    use crate::state::{MemberState, SafeState};
    use serde_json::{Value, json};
    use winterlock_core::U256;
    use winterlock_core::abi::word_u64;
    use winterlock_core::hex::{self, h20};
    use winterlock_core::leansphincs160;
    use winterlock_core::safe::SafeTx;

    const NEW: Address = h20("00000000000000000000000000000000000000f1");
    const NOW: u64 = 1_800_000_100;

    /// What a run printed, and how it ended.
    struct Ran {
        end: Result<Done, Failure>,
        out: String,
        err: String,
    }

    impl Ran {
        fn refusal(&self) -> &str {
            match &self.end {
                Err(Failure::Refused(why)) => why,
                other => panic!("not refused: {other:?}\n{}", self.out),
            }
        }

        /// The value of a line of the report, such as `to` or `data`.
        fn field(&self, name: &str) -> &str {
            let start = format!("{name}:");
            self.out.lines().find_map(|line| line.trim_start().strip_prefix(&start)).unwrap_or_else(|| panic!("no {name} in:\n{}", self.out)).trim()
        }

        fn data(&self) -> Vec<u8> {
            hex::decode(self.field("data")).unwrap()
        }
    }

    /// The keys of the test words, as the tool derives them.
    fn public(words: &str) -> (Public, Address) {
        let keys = Keys::from_line(words.as_bytes()).unwrap();
        (Public { first: keys.manager.public_key(), pays: keys.material() }, keys.member().unwrap())
    }

    /// A wallet as the extension sets it up: the words' first key manages the member, and their
    /// payment key is in the first of the words' rows, for the Safe.
    fn wallet(words: &str, safe: Address) -> MemberState {
        let (keys, _) = public(words);
        member_state(keys.first, vec![(0, payment_key(keys.pays, safe))])
    }

    /// An endpoint over `held` that also answers the checks and the test of a transaction: the
    /// digests as the core computes them, and a test that passes unless `fails` says why not.
    fn network_of(held: State, fails: Option<&'static str>) -> Fake<impl Fn(&str, &Value) -> chain::Answer> {
        let base = endpoint(held.clone());
        Fake::new(move |method, params| {
            if method == "eth_estimateGas" {
                return fails.map_or(Ok(json!("0x1e240")), |why| Err(why.into()));
            }
            if method == "eth_call" {
                let data = hex::decode(params[0]["data"].as_str().unwrap()).unwrap();
                let selector: [u8; 4] = data[..4].try_into().unwrap();
                let word = |w: Word| Ok(json!(encode0x(&w)));
                if selector == abi::selector("execTransaction(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,bytes)") {
                    return fails.map_or(word(word_u64(1)), |why| Err(why.into()));
                }
                if selector == abi::get_transaction_hash(&SafeTx::default())[..4] {
                    let safe = held.safe.as_ref().unwrap();
                    return word(tx_of_hash_call(&data).hash(held.chain, &safe.address));
                }
                if selector == abi::approval_digest(0, &SAFE, &[0; 32], &U256::ZERO)[..4] {
                    // statement(6, keccak(abi.encode(vote))) in the member's context: as the core's vote_digest
                    let to: Address = hex::decode_array(params[0]["to"].as_str().unwrap()).unwrap();
                    let member = held.member(&to).unwrap();
                    let row = u128::from_be_bytes(data[4 + 16..4 + 32].try_into().unwrap());
                    let at = (row - winterlock_request::WORDS) as u8;
                    let context = act::vote_context(held.chain, member, at, &member.row(at));
                    let body = winterlock_core::keccak::keccak256(&data[4..]);
                    return word(statement(&context, 6, &body));
                }
                if selector == abi::edit_digest(0, 0, &abi::Key::default(), false, 0)[..4] {
                    let to: Address = hex::decode_array(params[0]["to"].as_str().unwrap()).unwrap();
                    let member = held.member(&to).unwrap();
                    let w: [Word; 10] = abi::words(&data[4..]).unwrap();
                    let context = winterlock_core::flat_owner::Context { chain: held.chain, owner: to, plan: member.plan, row: 0, stamp: member.manager.stamp };
                    let head = [member.head.digest, word_u64(member.head.epoch), word_u64(member.head.writes)];
                    let body = [&w[1..2], &head[..], &w[2..8], &w[9..10]].concat();
                    let op = if w[8] == word_u64(1) { 2 } else { 1 };
                    return word(context.operation_digest(op, body.as_flattened()).unwrap());
                }
                if selector == abi::edit(0, 0, &abi::Key::default(), 0, &[], &[], 0)[..4] {
                    return fails.map_or(Ok(json!("0x")), |why| Err(why.into()));
                }
            }
            (base.answer)(method, params)
        })
    }

    /// The member's statement: keccak256(domain, op, row, stamp, body), with the domain that the
    /// core's context gives.
    fn statement(context: &winterlock_core::flat_owner::Context, op: u8, body: &Word) -> Word {
        winterlock_core::keccak::keccak256_parts(&[&context.domain(), &word_u64(op.into()), &abi::word_u128(context.row), &context.stamp, body])
    }

    /// The transaction in the data of a `getTransactionHash` call.
    fn tx_of_hash_call(data: &[u8]) -> SafeTx {
        let (w, _) = data[4..].as_chunks::<32>();
        let length = abi::as_u64(&w[10]).unwrap() as usize;
        SafeTx {
            to: abi::as_address(&w[0]).unwrap(),
            value: U256(w[1]),
            data: w[11..].as_flattened()[..length].to_vec(),
            operation: winterlock_core::safe::Operation::from_u8(w[3][31]).unwrap(),
            safe_tx_gas: U256(w[4]),
            base_gas: U256(w[5]),
            gas_price: U256(w[6]),
            gas_token: abi::as_address(&w[7]).unwrap(),
            refund_receiver: abi::as_address(&w[8]).unwrap(),
            nonce: U256(w[9]),
        }
    }

    /// Runs the tool with these arguments and words, against an endpoint or none.
    fn ran(line: &str, words: &str, rpc: Option<&dyn Rpc>) -> Ran {
        struct Borrowed<'a>(&'a dyn Rpc);
        impl Rpc for Borrowed<'_> {
            fn ask(&self, requests: &[chain::Request]) -> Result<Vec<chain::Answer>, String> {
                self.0.ask(requests)
            }
        }
        let args: Vec<String> = line.split_whitespace().map(String::from).collect();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let mut asked = 0;
        let mut give = || {
            asked += 1;
            Ok(words.as_bytes().to_vec())
        };
        let endpoint = |_: &str| -> Result<Box<dyn Rpc + '_>, String> {
            rpc.map(|rpc| Box::new(Borrowed(rpc)) as Box<dyn Rpc>).ok_or_else(|| "this run has no endpoint".to_string())
        };
        let end = run(&args, &mut Env { words: &mut give, endpoint: &endpoint, now: NOW, out: &mut out, err: &mut err });
        assert!(asked <= 1);
        let (out, err) = (String::from_utf8(out).unwrap(), String::from_utf8(err).unwrap());
        // Whatever happens, the words are not printed: "abandon" is most of both test phrases, and
        // in no text of the tool.
        for text in [&out, &err, &format!("{end:?}")] {
            assert!(!text.contains("abandon"), "{text}");
        }
        Ran { end, out, err }
    }

    /// The Safe's signatures in the data of an `execTransaction`, and its transaction with `nonce`.
    fn exec_parts(data: &[u8], nonce: u64) -> (SafeTx, Vec<u8>) {
        assert_eq!(data[..4], [0x6a, 0x76, 0x12, 0x02]);
        let (w, rest) = data[4..].as_chunks::<32>();
        assert!(rest.is_empty());
        let string = |place: &Word| {
            let at = abi::as_u64(place).unwrap() as usize / 32;
            let length = abi::as_u64(&w[at]).unwrap() as usize;
            w[at + 1..].as_flattened()[..length].to_vec()
        };
        let tx = SafeTx {
            to: abi::as_address(&w[0]).unwrap(),
            value: U256(w[1]),
            data: string(&w[2]),
            operation: winterlock_core::safe::Operation::from_u8(w[3][31]).unwrap(),
            safe_tx_gas: U256(w[4]),
            base_gas: U256(w[5]),
            gas_price: U256(w[6]),
            gas_token: abi::as_address(&w[7]).unwrap(),
            refund_receiver: abi::as_address(&w[8]).unwrap(),
            nonce: U256::from_u64(nonce),
        };
        (tx, string(&w[9]))
    }

    #[test]
    fn help_and_version() {
        let help = ran("help", "", None);
        assert_eq!(help.end, Ok(Done::Ok));
        assert!(help.out.starts_with("winterlock-exit: recovery words in, a signed Safe transaction out."));
        assert!(ran("version", "", None).out.starts_with("winterlock-exit 0."));
        assert!(matches!(ran("pay", "", None).end, Err(Failure::Usage(_))));
        assert!(matches!(ran("frobnicate", "", None).end, Err(Failure::Usage(_))));
    }

    #[test]
    fn utc_times() {
        assert_eq!(utc(0), "1970-01-01 00:00:00 UTC");
        assert_eq!(utc(951_782_399), "2000-02-28 23:59:59 UTC");
        assert_eq!(utc(951_782_400), "2000-02-29 00:00:00 UTC");
        assert_eq!(utc(1_800_000_000), "2027-01-15 08:00:00 UTC");
        assert_eq!(utc(4_102_444_799), "2099-12-31 23:59:59 UTC");
    }

    #[test]
    fn addresses_of_words() {
        let shown = ran("addresses", ABANDON_24, None);
        assert_eq!(shown.end, Ok(Done::Ok));
        let keys = Keys::from_line(ABANDON_24.as_bytes()).unwrap();
        let member = keys.member().unwrap();
        assert_eq!(shown.field("Member"), checksum(&member));
        assert_eq!(shown.field("Own Safe"), checksum(&winterlock_request::solo_safe(&member)));
        assert_eq!(shown.field("First key"), encode0x(&keys.manager.public_key()));
        let pays = keys.pays.public_key();
        assert_eq!(shown.field("Payment key"), encode0x(&pays));
        assert_eq!(format!("{}{}", shown.field("first half"), &shown.field("second half")[2..]), encode0x(&pays));
        assert_eq!(shown.field("material"), encode0x(&leansphincs160::key_material(&pays)));
        assert!(shown.out.contains("experimental: tested, not proved"));
        // wrong words: a refusal, and nothing on standard output
        let wrong = ran("addresses", &ABANDON_12.replace("about", "abandon"), None);
        assert!(wrong.refusal().contains("checksum") && wrong.out.is_empty());
    }

    #[test]
    fn read_writes_a_state_file() {
        let folder = Folder::new();
        let file = folder.0.join("state.json");
        let member = wallet(ABANDON_12, SAFE);
        let held = state(Some(safe_state(vec![member.address, EOA], 1)), vec![member.clone()]);
        let rpc = network_of(held.clone(), None);
        let read = ran(&format!("read --rpc http://x --safe {} --out {}", checksum(&SAFE), file.display()), "", Some(&rpc));
        assert_eq!(read.end, Ok(Done::Ok));
        let written: Value = serde_json::from_str(&std::fs::read_to_string(&file).unwrap()).unwrap();
        assert_eq!(State::from_json(&written).unwrap(), held);
        assert!(read.out.contains("Sepolia (chain id 11155111)") && read.out.contains("(a Winterlock member)") && read.out.contains("(another kind of owner)"));
        assert!(read.out.contains("2, and 1 of them must approve"));
        // the member alone, where its own Safe is not on the network
        let alone = ran(&format!("read --rpc http://x --member {} --out {}", checksum(&member.address), file.display()), "", Some(&rpc));
        assert!(alone.out.contains("the file holds no Safe"), "{}", alone.out);
        let written: Value = serde_json::from_str(&std::fs::read_to_string(&file).unwrap()).unwrap();
        assert_eq!(State::from_json(&written).unwrap(), State { safe: None, ..held });
        assert!(ran(&format!("read --rpc http://x --safe {} --out {}", checksum(&EOA), file.display()), "", Some(&rpc)).refusal().contains("does not answer as a Safe"));
    }

    /// A Safe with one owner, the member: each action gives an `execTransaction` whose only
    /// signature is the member's envelope, and the core's check accepts its proof for the member's digest.
    #[test]
    fn actions_of_a_wallet_with_one_owner() {
        let folder = Folder::new();
        let member = wallet(ABANDON_12, SAFE);
        let safe = safe_state(vec![member.address], 1);
        let held = state(Some(safe.clone()), vec![member.clone()]);
        let rpc = network_of(held.clone(), None);
        let keys = Keys::from_line(ABANDON_12.as_bytes()).unwrap();
        let common = format!("--rpc http://x --safe {} --records {}", checksum(&SAFE), folder.0.join("r").display());
        for (command, what) in [
            (format!("add-owner --owner {}", checksum(&NEW)), What::AddOwner { owner: NEW }),
            (format!("swap-owner --new-owner {}", checksum(&NEW)), What::SwapOwner { new_owner: NEW }),
            (format!("pay --to {} --value 1000", checksum(&NEW)), What::Pay { to: NEW, value: U256::from_u64(1000), data: vec![] }),
        ] {
            let done = ran(&format!("{command} {common}"), ABANDON_12, Some(&rpc));
            assert_eq!(done.end, Ok(Done::Ok), "{command}: {}", done.out);
            assert_eq!(done.field("to"), checksum(&SAFE));
            assert_eq!(done.field("value"), "0");
            assert_eq!(done.field("Safe"), checksum(&SAFE));
            let (tx, signatures) = exec_parts(&done.data(), safe.nonce);
            assert_eq!(tx, act::plan(&what, &safe, &member.address).unwrap().tx, "{command}");
            assert_eq!(done.field("SafeTx hash"), encode0x(&tx.hash(held.chain, &SAFE)));
            // one contract signature: the member, the place 65, a zero byte, then the envelope
            assert_eq!(signatures[..65], [&winterlock_core::abi::word_address(&member.address)[..], &word_u64(65), &[0]].concat()[..]);
            let envelope = &signatures[65 + 32..];
            assert_eq!(abi::as_u64(signatures[65..97].try_into().unwrap()).unwrap() as usize, envelope.len());
            assert!(act::is_vote_on(envelope, &SAFE, &tx));
            let context = act::vote_context(held.chain, &member, 0, &member.row(0));
            let digest = sign::vote_digest(&context, &SAFE, &tx).unwrap();
            assert!(leansphincs160::verify_proof(&keys.material(), &digest, &envelope[448..]), "{command}");
            assert!(done.out.contains("It would pass on the latest block (about 123456 gas)."), "{}", done.out);
            assert!(done.out.contains("acts on Sepolia only"));
            assert!(done.out.contains(&format!("cast send {} DATA --rpc-url URL", checksum(&SAFE))));
        }
        // three transactions, three records of the payment key
        assert_eq!(std::fs::read(folder.0.join("r").join(format!("{}.records", hex::encode(&keys.material())))).unwrap().len(), 96);
        // the only owner can't be removed
        let remove = ran(&format!("remove-owner --owner {} {common}", checksum(&member.address)), ABANDON_12, Some(&rpc));
        assert!(remove.refusal().contains("only owner"));
    }

    /// Without `--safe` and `--member` the words are taken for the wallet's first: their member
    /// and its own Safe on the test networks.
    #[test]
    fn the_wallets_own_safe_is_the_default() {
        if cfg!(feature = "local-chains") {
            return;
        }
        let folder = Folder::new();
        let (_, address) = public(ABANDON_12);
        let own = keys::own_safe(&address);
        let member = wallet(ABANDON_12, own);
        let held = state(Some(SafeState { address: own, ..safe_state(vec![member.address], 1) }), vec![member.clone()]);
        let rpc = network_of(held.clone(), None);
        let records = folder.0.display();
        let paid = ran(&format!("pay --to {} --value 1 --rpc http://x --records {records} --out {}", checksum(&NEW), folder.0.join("tx.json").display()), ABANDON_12, Some(&rpc));
        assert_eq!(paid.end, Ok(Done::Ok), "{}", paid.out);
        assert_eq!(paid.field("to"), checksum(&own));
        // the file of --out holds the same transaction, as one line of this shape, and the
        // same line is printed
        let file = std::fs::read_to_string(folder.0.join("tx.json")).unwrap();
        let line = format!(r#"{{"chainId": 11155111, "to": "{}", "value": "0", "data": "{}"}}"#, checksum(&own), paid.field("data"));
        assert_eq!(file, format!("{line}\n"));
        assert!(paid.out.lines().any(|printed| printed == line));
        let read: Value = serde_json::from_str(&file).unwrap();
        assert_eq!(read, json!({ "chainId": 11_155_111, "to": checksum(&own), "value": "0", "data": paid.field("data") }));
        assert!(read["chainId"].is_u64() && read["value"].is_string());
        // other words: their member is not on the network, and the refusal says what to give
        let other = ran(&format!("pay --to {} --value 1 --rpc http://x --records {records}", checksum(&NEW)), ABANDON_24, Some(&rpc));
        assert!(other.refusal().contains("--member") && other.refusal().contains("follows from the recovery words"), "{}", other.refusal());
        assert_eq!(std::fs::read_dir(&folder.0).unwrap().count(), 2);
    }

    /// Wrong words are refused before anything is signed: no record is written.
    #[test]
    fn wrong_words_sign_nothing() {
        let folder = Folder::new();
        let records = folder.0.join("r");
        let member = wallet(ABANDON_12, SAFE);
        let held = state(Some(safe_state(vec![member.address, EOA], 1)), vec![member.clone()]);
        let rpc = network_of(held, None);
        let line = format!("pay --to {} --value 1 --rpc http://x --safe {} --records {}", checksum(&NEW), checksum(&SAFE), records.display());
        let refused = ran(&line, ABANDON_24, Some(&rpc));
        assert!(refused.refusal().contains("have no key in the member"), "{}", refused.refusal());
        assert!(refused.out.is_empty() && !records.exists());
        // words with a wrong checksum never reach the network
        let typo = ran(&line, &ABANDON_12.replace("about", "abandon"), Some(&rpc));
        assert!(typo.refusal().contains("checksum"));
        assert!(!records.exists());
        // the right words, and a member that is named but is another one
        let named = ran(&format!("{line} --member {}", checksum(&EOA)), ABANDON_12, Some(&rpc));
        assert!(named.refusal().contains("is not a Winterlock member on Sepolia"), "{}", named.refusal());
        assert!(!records.exists());
    }

    /// The manager's words without a payment key in the member: `register` is the answer, and it
    /// gives the member's `edit` with both proofs.
    #[test]
    fn register_then_pay() {
        if cfg!(feature = "local-chains") {
            return;
        }
        let folder = Folder::new();
        let records = folder.0.join("r");
        let (keys, address) = public(ABANDON_24);
        let own = keys::own_safe(&address);
        let empty = member_state(keys.first, vec![]);
        let safe = SafeState { address: own, ..safe_state(vec![address], 1) };
        let held = state(Some(safe.clone()), vec![empty.clone()]);
        let rpc = network_of(held.clone(), None);
        let pay = format!("pay --to {} --value 1 --rpc http://x --records {}", checksum(&NEW), records.display());
        let before = ran(&pay, ABANDON_24, Some(&rpc));
        assert!(before.refusal().contains("Run the register command first"), "{}", before.refusal());
        assert!(!records.exists());

        let registered = ran(&format!("register --rpc http://x --records {}", records.display()), ABANDON_24, Some(&rpc));
        assert_eq!(registered.end, Ok(Done::Ok), "{}", registered.out);
        assert_eq!(registered.field("to"), checksum(&address));
        let planned = act::registration(&held, &empty, &keys, &own, true, false).unwrap();
        let (grant, possession) = sign::registration_digests(&planned).unwrap();
        let call = registered.data();
        let sig = winterlock_core::leansphincs_f::SIG_BYTES;
        let grant_at = 4 + 14 * 32;
        let proof_at = grant_at + sig.div_ceil(32) * 32 + 32;
        assert_eq!(call, abi::edit(0, planned.target, &planned.key, held.time + 3_600, &call[grant_at..grant_at + sig], &call[proof_at..proof_at + leansphincs160::PROOF_BYTES], 0));
        assert!(winterlock_core::stateless::KeyType::LeanSphincsF.verify(&keys.first, &grant, &call[grant_at..grant_at + sig]));
        assert!(leansphincs160::verify_proof(&keys.pays, &possession, &call[proof_at..proof_at + leansphincs160::PROOF_BYTES]));
        assert!(registered.out.contains("It must be in a block by 2027-01-15 09:00:00 UTC (Unix time 1800003600)"), "{}", registered.out);
        assert_eq!(std::fs::read_dir(&records).unwrap().count(), 2);

        // with the key in its row, the payment is signed
        let after = state(Some(safe), vec![member_state(keys.first, vec![(0, planned.key)])]);
        let rpc = network_of(after, None);
        assert_eq!(ran(&pay, ABANDON_24, Some(&rpc)).end, Ok(Done::Ok));
        // and there is nothing left to register
        assert!(ran(&format!("register --rpc http://x --records {}", records.display()), ABANDON_24, Some(&rpc)).refusal().contains("nothing to register"));
    }

    /// A shared Safe: the key goes to the first empty row after the own Safe's, for that Safe only.
    #[test]
    fn register_for_a_shared_safe() {
        let folder = Folder::new();
        let (keys, address) = public(ABANDON_12);
        let own = h20("00000000000000000000000000000000005afe02");
        let member = member_state(keys.first, vec![(0, payment_key(keys.pays, own))]);
        let held = state(Some(safe_state(vec![EOA], 1)), vec![member.clone()]);
        let rpc = network_of(held.clone(), None);
        let line = format!("register --rpc http://x --safe {} --member {} --records {}", checksum(&SAFE), checksum(&address), folder.0.display());
        let shared = ran(&line, ABANDON_12, Some(&rpc));
        assert_eq!(shared.end, Ok(Done::Ok), "{}", shared.out);
        let planned = act::registration(&held, &member, &keys, &SAFE, false, false).unwrap();
        assert_eq!(planned.target, winterlock_request::WORDS + 1);
        let call = shared.data();
        let (w, _) = call[4..].as_chunks::<32>();
        assert_eq!((w[0], w[1]), (abi::word_u128(0), abi::word_u128(planned.target)));
        assert_eq!(w[2..8], planned.key.words());
        assert!(shared.out.contains("is not an owner of the Safe") && shared.out.contains("at row 1 of the words' rows"), "{}", shared.out);
    }

    /// Offline: the state from a file, no endpoint. The same transaction as with the endpoint.
    #[test]
    fn an_action_from_a_state_file() {
        let folder = Folder::new();
        let file = folder.0.join("state.json");
        let member = wallet(ABANDON_12, SAFE);
        let held = state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]);
        let rpc = network_of(held.clone(), None);
        assert_eq!(ran(&format!("read --rpc http://x --safe {} --out {}", checksum(&SAFE), file.display()), "", Some(&rpc)).end, Ok(Done::Ok));
        let action = format!("add-owner --owner {} --records {}", checksum(&NEW), folder.0.join("r").display());
        let offline = ran(&format!("{action} --state {}", file.display()), ABANDON_12, None);
        assert_eq!(offline.end, Ok(Done::Ok), "{}", offline.out);
        assert!(offline.out.contains("Not tested: no --rpc was given. The state is that of block 100 (2027-01-15 08:00:00 UTC)."), "{}", offline.out);
        let online = ran(&format!("{action} --rpc http://x --safe {}", checksum(&SAFE)), ABANDON_12, Some(&rpc));
        assert_eq!(offline.data(), online.data());
        // the file is about one Safe, and says so when another is named
        let other = ran(&format!("{action} --state {} --safe {}", file.display(), checksum(&EOA)), ABANDON_12, None);
        assert!(other.refusal().contains("The state file is about the Safe"));
        // not a state file, and no file
        std::fs::write(&file, "{}").unwrap();
        assert!(ran(&format!("{action} --state {}", file.display()), ABANDON_12, None).refusal().contains("not a state file"));
        std::fs::write(&file, "words").unwrap();
        assert!(ran(&format!("{action} --state {}", file.display()), ABANDON_12, None).refusal().contains("is not a JSON file"));
        assert!(ran(&format!("{action} --state {}", folder.0.join("none").display()), ABANDON_12, None).refusal().contains("Could not read"));
    }

    /// A registration from a state file that is older than its deadline is refused by the clock.
    #[test]
    fn an_old_state_file_registers_nothing() {
        let folder = Folder::new();
        let file = folder.0.join("state.json");
        let (keys, _) = public(ABANDON_12);
        let member = member_state(keys.first, vec![]);
        let mut held = state(None, vec![member.clone()]);
        let line = format!("register --state {} --safe {} --records {}", file.display(), checksum(&SAFE), folder.0.join("r").display());
        std::fs::write(&file, held.to_json().to_string()).unwrap();
        assert_eq!(ran(&line, ABANDON_12, None).end, Ok(Done::Ok));
        held.time = NOW - 3_601;
        std::fs::write(&file, held.to_json().to_string()).unwrap();
        let old = ran(&line, ABANDON_12, None);
        assert!(old.refusal().contains("Read the state again"), "{}", old.refusal());
    }

    /// A Safe that needs two approvals: an ordinary owner sends, or signs, or another member
    /// gives its part. The parts go in the order of the owners' addresses.
    #[test]
    fn a_safe_with_two_approvals() {
        let folder = Folder::new();
        let records = folder.0.join("r");
        let mine = wallet(ABANDON_12, SAFE);
        let theirs = wallet(ABANDON_24, SAFE);
        let safe = safe_state(vec![mine.address, theirs.address, EOA], 2);
        let held = state(Some(safe.clone()), vec![mine.clone(), theirs.clone()]);
        let rpc = network_of(held.clone(), None);
        let pay = format!("pay --to {} --value 7 --rpc http://x --safe {} --records {}", checksum(&NEW), checksum(&SAFE), records.display());
        let tx = act::plan(&What::Pay { to: NEW, value: U256::from_u64(7), data: vec![] }, &safe, &mine.address).unwrap().tx;

        // alone: refused before anything is signed
        let alone = ran(&pay, ABANDON_12, Some(&rpc));
        assert!(alone.refusal().contains("needs the approval of 2 owners, and this gives 1"), "{}", alone.refusal());
        assert!(!records.exists());

        // the ordinary owner sends
        let sent = ran(&format!("{pay} --sender {}", checksum(&EOA)), ABANDON_12, Some(&rpc));
        assert_eq!(sent.end, Ok(Done::Ok), "{}", sent.out);
        assert!(sent.out.contains(&format!("from {} only (this owner approves by sending it)", checksum(&EOA))));
        let (_, signatures) = exec_parts(&sent.data(), safe.nonce);
        let sender = [&winterlock_core::abi::word_address(&EOA)[..], &[0; 32], &[1]].concat();
        let (first, second) = if EOA < mine.address { (0, 65) } else { (65, 0) };
        assert_eq!(signatures[first..first + 65], sender[..]);
        assert_eq!(signatures[second..second + 32], winterlock_core::abi::word_address(&mine.address));
        assert_eq!(signatures[second + 32..second + 65], [&word_u64(130)[..], &[0]].concat()[..]);
        // the test was made from the sender
        assert!(rpc.asked.borrow().iter().any(|(method, params)| method == "eth_estimateGas" && params[0]["from"] == encode0x(&EOA)));

        // the ordinary owner signs the SafeTx hash instead
        let signature = format!("{}:0x{}1c", checksum(&EOA), "5a".repeat(64));
        let signed = ran(&format!("{pay} --with-signature {signature}"), ABANDON_12, Some(&rpc));
        assert_eq!(signed.end, Ok(Done::Ok), "{}", signed.out);
        assert!(exec_parts(&signed.data(), safe.nonce).1.windows(65).any(|w| w[..64] == [0x5a; 64] && w[64] == 0x1c));
        assert!(signed.out.contains("does not check an ECDSA signature itself"));

        // two members: one exports its part, the other puts the transaction together
        let exported = ran(&format!("{pay} --export"), ABANDON_24, Some(&rpc));
        assert_eq!(exported.end, Ok(Done::Ok), "{}", exported.err);
        let part = exported.out.trim();
        assert!(part.starts_with(&format!("{}:0x", checksum(&theirs.address))) && !part.contains('\n'));
        assert!(exported.err.contains(&format!("SafeTx hash:  {}", encode0x(&tx.hash(held.chain, &SAFE)))));
        assert!(exported.err.contains("The Safe needs the approval of 2."));
        let both = ran(&format!("{pay} --with {part}"), ABANDON_12, Some(&rpc));
        assert_eq!(both.end, Ok(Done::Ok), "{}", both.out);
        let (_, signatures) = exec_parts(&both.data(), safe.nonce);
        let (low, high) = if mine.address < theirs.address { (mine.address, theirs.address) } else { (theirs.address, mine.address) };
        assert_eq!(signatures[..32], winterlock_core::abi::word_address(&low));
        assert_eq!(signatures[65..97], winterlock_core::abi::word_address(&high));
        let envelope = 448 + leansphincs160::PROOF_BYTES;
        assert_eq!(signatures.len(), 2 * 65 + 2 * (32 + envelope));
        assert_eq!(signatures[32..64], word_u64(130));
        assert_eq!(signatures[97..129], word_u64(130 + 32 + envelope as u64));
        // each envelope is at its owner's place
        let at = |place: usize| &signatures[place + 32..place + 32 + envelope];
        let accepted = |member: &MemberState, words: &str, envelope: &[u8]| {
            let context = act::vote_context(held.chain, member, 0, &member.row(0));
            let digest = sign::vote_digest(&context, &SAFE, &tx).unwrap();
            leansphincs160::verify_proof(&public(words).0.pays, &digest, &envelope[448..])
        };
        let (first, second) = if low == mine.address { ((&mine, ABANDON_12), (&theirs, ABANDON_24)) } else { ((&theirs, ABANDON_24), (&mine, ABANDON_12)) };
        assert!(accepted(first.0, first.1, at(130)) && accepted(second.0, second.1, at(130 + 32 + envelope)));

        // a part for another transaction, a part of this member itself, and three parts
        let other = ran(&format!("{} --with {part}", pay.replace("--value 7", "--value 8")), ABANDON_12, Some(&rpc));
        assert!(other.refusal().contains("not for this transaction"), "{}", other.refusal());
        let own = ran(&format!("{pay} --with {part}"), ABANDON_24, Some(&rpc));
        assert!(own.refusal().contains("give only the other owners' parts"), "{}", own.refusal());
        let three = ran(&format!("{pay} --with {part} --sender {}", checksum(&EOA)), ABANDON_12, Some(&rpc));
        assert!(three.refusal().contains("Give exactly 2"), "{}", three.refusal());
        let plain = ran(&format!("{pay} --with {}:0x01", checksum(&EOA)), ABANDON_12, Some(&rpc));
        assert!(plain.refusal().contains("not for this transaction") || plain.refusal().contains("is not one"), "{}", plain.refusal());
    }

    /// A transaction that the network says would fail is printed with that said, and the run ends
    /// with its own exit code.
    #[test]
    fn a_failing_test_is_said() {
        let folder = Folder::new();
        let member = wallet(ABANDON_12, SAFE);
        let held = state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]);
        let rpc = network_of(held, Some("execution reverted: GS013"));
        let out = folder.0.join("tx.json");
        let line = format!(
            "pay --to {} --value 1 --rpc http://x --safe {} --records {} --from {} --out {}",
            checksum(&NEW),
            checksum(&SAFE),
            folder.0.join("r").display(),
            checksum(&EOA),
            out.display()
        );
        let done = ran(&line, ABANDON_12, Some(&rpc));
        assert_eq!(done.end, Ok(Done::WouldFail));
        assert!(done.out.contains("It would FAIL on the latest block: execution reverted: GS013"), "{}", done.out);
        assert!(done.out.contains("Do not send it as it is."));
        // the file of --out never holds a transaction that failed its test
        assert!(done.out.contains("Nothing was written to") && !out.exists());
    }

    /// Contracts that compute another hash than this tool: nothing is signed.
    #[test]
    fn another_hash_on_the_network_signs_nothing() {
        let folder = Folder::new();
        let member = wallet(ABANDON_12, SAFE);
        let held = state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]);
        let honest = network_of(held, None);
        let rpc = Fake::new(|method, params| {
            let hash_call = method == "eth_call" && params[0]["data"].as_str().is_some_and(|data| data.starts_with("0xd8d11f78"));
            if hash_call { Ok(json!(encode0x(&[7; 32]))) } else { (honest.answer)(method, params) }
        });
        let line = format!("pay --to {} --value 1 --rpc http://x --safe {} --records {}", checksum(&NEW), checksum(&SAFE), folder.0.join("r").display());
        let done = ran(&line, ABANDON_12, Some(&rpc));
        assert!(done.refusal().contains("computes another hash of the transaction than this tool. Nothing is signed."), "{}", done.refusal());
        assert!(!folder.0.join("r").exists());
    }

    /// Mainnet and other networks are refused from a state file too.
    #[test]
    fn other_networks_are_refused() {
        let folder = Folder::new();
        let file = folder.0.join("state.json");
        let member = wallet(ABANDON_12, SAFE);
        let held = State { chain: 1, ..state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]) };
        std::fs::write(&file, held.to_json().to_string()).unwrap();
        let line = format!("pay --to {} --value 1 --state {} --records {}", checksum(&NEW), file.display(), folder.0.join("r").display());
        assert!(ran(&line, ABANDON_12, None).refusal().contains("chain id 1"));
        let rpc = network_of(held, None);
        let online = ran(&format!("pay --to {} --value 1 --rpc http://x --safe {}", checksum(&NEW), checksum(&SAFE)), ABANDON_12, Some(&rpc));
        assert!(online.refusal().contains("signs only for the test networks"));
        assert!(!folder.0.join("r").exists());
    }
}
