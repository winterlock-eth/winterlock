//! winterlock-exit: recovery words in, a signed Safe transaction out. For the case that
//! Winterlock's relayer and extension are not available. Test networks only, unaudited.
//!
//! The tool sends nothing. It prints `to` and `data` of a transaction, which the user sends from
//! any account. It reads a network only through a `curl` child process, and only with `--rpc`.
//! The recovery words come on standard input and are never printed or written to a file.
//!
//! An action reads, plans, shows the plan and asks. Only then it signs. What is signed is printed
//! before it is tested, so that no answer of an endpoint can end the run without it.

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
use act::{After, Part, Public, What};
use args::{Action, Command, Source, Task};
use chain::Rpc;
use keys::Keys;
use records::Records;
use state::{ReadError, SafeState, State, network};

/// How a run ends without a transaction to send.
#[derive(Debug, PartialEq, Eq)]
enum Failure {
    /// The command line is wrong: exit code 2.
    Usage(String),
    /// Refused, with the reason: exit code 1. No signature left the tool: nothing was printed to
    /// send, and nothing signed was sent to an endpoint.
    Refused(String),
    /// A signature was made, but it could not be printed or written: exit code 5.
    Undelivered(String),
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
    /// The transaction was printed, but the test on the network could not be done: exit code 4.
    Untested,
}

/// The endpoint at a URL.
type Endpoint<'a> = dyn Fn(&str) -> Result<Box<dyn Rpc + 'a>, String> + 'a;

/// What a run needs from outside: the words, the answer to the question before signing, the
/// endpoints, the clock and where to print.
struct Env<'a> {
    words: &'a mut dyn FnMut() -> Result<Vec<u8>, String>,
    /// Asks the user whether to sign the plan that was just printed. An error where nobody can
    /// be asked.
    confirm: &'a mut dyn FnMut(&str) -> Result<bool, String>,
    endpoint: &'a Endpoint<'a>,
    /// This computer's clock, in Unix seconds: read when a check needs the time, not at the
    /// start, which may be long before the words are typed.
    now: &'a dyn Fn() -> u64,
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
        confirm: &mut keys::ask_to_sign,
        endpoint: &|url| Ok(Box::new(chain::Curl::new(url)?) as Box<dyn Rpc>),
        now: &|| SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs()),
        out: &mut out,
        err: &mut err,
    };
    let end = run(&args, &mut env);
    if let Err(Failure::Refused(why) | Failure::Usage(why) | Failure::Undelivered(why)) = &end {
        eprintln!("{}", plain(why));
    }
    ExitCode::from(exit_code(&end))
}

/// The exit code of a run, as the README lists them.
fn exit_code(end: &Result<Done, Failure>) -> u8 {
    match end {
        Ok(Done::Ok) => 0,
        Err(Failure::Refused(_)) => 1,
        Err(Failure::Usage(_)) => 2,
        Ok(Done::WouldFail) => 3,
        Ok(Done::Untested) => 4,
        Err(Failure::Undelivered(_)) => 5,
    }
}

/// Refuses a file of `--out` that exists: the tool writes no file over another. So a file with
/// this name after a run is of this run, also for a script that does not look at the exit code.
fn not_there(out: Option<&Path>) -> Result<(), Failure> {
    match out {
        // Also a link that leads nowhere is there.
        Some(path) if path.symlink_metadata().is_ok() => Err(format!("{} exists already. Give another name, or remove it.", path.display()).into()),
        _ => Ok(()),
    }
}

fn run(args: &[String], env: &mut Env) -> Result<Done, Failure> {
    match args::parse(args).map_err(Failure::Usage)? {
        Command::Help => print(env.out, args::USAGE.trim_end())?,
        Command::Version => print(env.out, &format!("winterlock-exit {}", env!("CARGO_PKG_VERSION")))?,
        Command::Addresses => addresses(env)?,
        Command::Read { rpc, safe, member, out } => {
            not_there(Some(&out))?;
            read(env, &rpc, safe, member, &out)?;
        }
        Command::Act(action) => {
            // Before the words are read: nothing is typed for a run that can't end well.
            not_there(action.out.as_deref())?;
            let keys = read_keys(env)?;
            return match action.task.clone() {
                Task::Safe(what) => transact(env, &action, &what, keys),
                Task::Register { replace } => register(env, &action, replace, keys),
            };
        }
    }
    Ok(Done::Ok)
}

/// Text as a terminal may show it: no control character but the line end. Whatever came into a
/// message from outside, it can't move the cursor or clear the screen.
fn plain(text: &str) -> String {
    text.chars().map(|c| if c.is_control() && c != '\n' { '?' } else { c }).collect()
}

fn print(to: &mut dyn Write, text: &str) -> Result<(), String> {
    writeln!(to, "{}", plain(text)).and_then(|()| to.flush()).map_err(|e| format!("Could not print: {e}"))
}

/// The keys of the words on standard input. The text is cleared before anything else happens.
fn read_keys(env: &mut Env) -> Result<Keys, Failure> {
    let mut text = (env.words)()?;
    let keys = Keys::from_text(&text);
    keys::clear(&mut text);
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

/// Writes a new file. One that has appeared since the start of the run is not written over.
fn write_file(path: &Path, text: &str) -> Result<(), String> {
    let written = std::fs::OpenOptions::new().write(true).create_new(true).open(path).and_then(|mut file| file.write_all(text.as_bytes()));
    written.map_err(|e| format!("Could not write {}: {e}", path.display()))
}

// --- addresses ---

fn addresses(env: &mut Env) -> Result<(), Failure> {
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
    Ok(print(env.out, &text)?)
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

fn read(env: &mut Env, url: &str, safe: Option<Address>, member: Option<Address>, out: &Path) -> Result<(), Failure> {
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
    Ok(print(env.out, &format!("{}{note}Wrote {}. An action takes it with --state.", summary(&state)?, out.display()))?)
}

// --- actions ---

/// The test of a transaction on the network.
#[derive(Debug, PartialEq, Eq)]
enum Test {
    /// No endpoint: the state came from a file.
    None,
    Pass { gas: u64 },
    /// The network says that it would fail, and why.
    Fail(String),
    /// The endpoint gave no verdict, and why not.
    Unknown(String),
}

/// One line of a report: a name, and its value from the same column on every line.
fn line(name: &str, value: &str) -> String {
    format!("{:<14}{value}\n", format!("{name}:"))
}

/// What an action shows before it signs and prints after it.
struct Report<'a> {
    network: &'static str,
    chain: u64,
    /// The Safe of a Safe's transaction, or the member of a registration, with its name.
    about: (&'static str, Address),
    /// The member and the keys that sign.
    signer: String,
    does: &'a str,
    /// Lines with a name of their own: how many owners must approve after it, or a
    /// registration's row and deadline.
    facts: Vec<(&'static str, String)>,
    notes: Vec<String>,
    safe_tx: Option<(Word, u64)>,
    to: Address,
    /// The account that sends: the one that must, or the one the test is made from.
    from: Option<(Address, bool)>,
    /// How long what is signed stays valid, and how to cancel it.
    valid: String,
    /// The block that the state is of, for a run without a test.
    block: (u64, u64),
}

impl Report<'_> {
    /// What it is and what it does: the lines before the transaction itself.
    fn head(&self) -> String {
        let mut text = line("Network", &format!("{} (chain id {})", self.network, self.chain));
        text += &line(self.about.0, &checksum(&self.about.1));
        text += &line("Signed by", &self.signer);
        text += &line("What it does", self.does);
        for (name, fact) in &self.facts {
            text += &line(name, fact);
        }
        if let Some((hash, nonce)) = &self.safe_tx {
            text += &line("Safe nonce", &nonce.to_string());
            text += &line("SafeTx hash", &encode0x(hash));
        }
        for note in &self.notes {
            text += &line("Note", note);
        }
        text
    }

    /// The plan, shown before the question: nothing is signed or recorded yet. `seen`: who will
    /// see what is signed.
    fn plan(&self, seen: &str) -> String {
        format!("Nothing is signed yet. This is what the tool is about to sign.\n\n{}{}", self.head(), line("Note", seen))
    }

    /// What is printed as soon as the keys have signed: the transaction.
    fn transaction(&self, data: &[u8]) -> String {
        let mut text = self.head();
        text += "\nSigned. The transaction to send";
        text += &match &self.from {
            Some((from, true)) => format!(", from {} only (this owner approves by sending it):\n", checksum(from)),
            _ => ", from any account:\n".into(),
        };
        text += &format!("  to:     {}\n  value:  0\n  data:   {}\n\n", checksum(&self.to), encode0x(data));
        text += &format!("The same as one line of text, for a page or a tool that takes it so:\n{}\n", self.line(data));
        text
    }

    /// What is printed after the test: its result, and what to do with the transaction.
    fn verdict(&self, test: &Test) -> String {
        let next = " ".repeat(14);
        let mut text = line(
            "Test",
            &match (test, &self.from) {
                (Test::None, _) => format!("Not tested: no --rpc was given. The state is that of block {} ({}).", self.block.0, utc(self.block.1)),
                (Test::Pass { gas }, Some((from, _))) => format!("It would pass on the latest block, sent from {} (about {gas} gas).", checksum(from)),
                (Test::Pass { gas }, None) => format!("It would pass on the latest block (about {gas} gas)."),
                (Test::Fail(why), _) => format!("It would FAIL on the latest block. {why}.\n{next}Do not send it as it is."),
                (Test::Unknown(why), _) => format!(
                    "The test could not be done. {why}.\n{next}The transaction above is signed all the same. It may pass or fail: test it before you send it."
                ),
            },
        );
        text += &line("Valid", &self.valid);
        text += &line(
            "Seen by",
            match test {
                Test::None => "Nobody. The tool signed from the state file and sent nothing to any network.",
                _ => "The endpoint. The tool sent it the signed transaction for the test, so whoever runs the endpoint could send it.",
            },
        );
        text += "\nSend it with any wallet or tool that can send a transaction with data. One such tool is Foundry's cast.\n";
        text += "Put the data above in the place of DATA and your endpoint in the place of URL, and add the option that names your sending account:\n";
        text += &format!("  cast send {} DATA --rpc-url URL\n\n", checksum(&self.to));
        text += &format!("This transaction acts on {} only. If the Safe exists on other networks, run the command again for each of them.", self.network);
        text
    }

    /// The transaction as one line of JSON, the content of the file of `--out`: the chain id as a
    /// number, then `to`, `value` (always "0": the Safe pays from its own balance) and `data`.
    fn line(&self, data: &[u8]) -> String {
        format!(r#"{{"chainId": {}, "to": "{}", "value": "0", "data": "{}"}}"#, self.chain, checksum(&self.to), encode0x(data))
    }
}

/// The state an action works on, and the endpoint it came from if it was read now. `safe`: the
/// Safe to read on the network with this chain id, or why none can be named. `guessed`: the
/// addresses that were not given but follow from the words.
fn load<'a>(
    env: &Env<'a>,
    action: &Action,
    safe: &dyn Fn(u64) -> Result<Option<Address>, String>,
    members: &[Address],
    guessed: &[Address],
) -> Result<(State, Option<Box<dyn Rpc + 'a>>), Failure> {
    match &action.source {
        Source::Rpc(url) => {
            let rpc = (env.endpoint)(url)?;
            let state = state::read_where(&*rpc, safe, members).map_err(|e| match e {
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

/// Where the state came from, as the texts name it.
fn source(rpc: Option<&dyn Rpc>) -> &'static str {
    if rpc.is_some() { "the endpoint" } else { "the state file" }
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
        let answer = answer.map_err(|why| format!("{} did not give its {what}. {why}. Nothing is signed.", checksum(to)))?;
        if abi::word(&answer).map_err(|_| differs())? != *computed {
            return Err(differs());
        }
    }
    Ok(())
}

/// Shows the plan and asks, before anything is signed or recorded. `--yes` is the answer of a
/// user who can't be asked.
fn approve(env: &mut Env, action: &Action, plan: &str) -> Result<(), Failure> {
    let plan = plain(plan);
    print(env.err, &plan)?;
    if action.yes || (env.confirm)(&plan)? {
        return Ok(());
    }
    Err("You did not answer yes. Nothing is signed.".into())
}

/// Tests a transaction on the network. `expect`: what the call must return, if anything. An
/// endpoint that gives no verdict is not an error of the run: the transaction is signed by now.
fn test(rpc: Option<&dyn Rpc>, from: Option<&Address>, to: &Address, data: &[u8], expect: Option<Word>) -> Test {
    let Some(rpc) = rpc else { return Test::None };
    match chain::simulate(rpc, from, to, data) {
        Err(why) => Test::Unknown(why.trim_end_matches('.').into()),
        Ok(Err(why)) => Test::Fail(why),
        Ok(Ok((answer, _))) if expect.is_some_and(|word| answer != word) => Test::Fail("The Safe would not carry it out".into()),
        Ok(Ok((_, gas))) => Test::Pass { gas },
    }
}

/// What happens once the keys have signed. The transaction is printed first, then tested, then
/// written to the file of `--out`: never one that failed its test, so that whatever takes the
/// file gets one that passed or was not tested. Nothing on this way ends the run without the
/// transaction on standard output.
fn deliver(env: &mut Env, action: &Action, rpc: Option<&dyn Rpc>, report: &Report, data: &[u8], expect: Option<Word>) -> Result<Done, Failure> {
    let kept = |why: String| Failure::Undelivered(format!("A signature was made, but the transaction could not be printed. {why}"));
    print(env.out, &report.transaction(data)).map_err(kept)?;
    let test = test(rpc, report.from.as_ref().map(|(from, _)| from), &report.to, data, expect);
    let mut text = report.verdict(&test);
    let mut written = Ok(());
    match (&action.out, &test) {
        (Some(path), Test::Fail(_)) => text += &format!("\nNothing was written to {}, because the test failed.", path.display()),
        (Some(path), _) => match write_file(path, &format!("{}\n", report.line(data))) {
            Ok(()) => text += &format!("\nWrote the transaction to {}.", path.display()),
            Err(why) => written = Err(Failure::Undelivered(format!("The signed transaction is printed above, but not written to a file. {why}"))),
        },
        (None, _) => (),
    }
    print(env.out, &text).map_err(kept)?;
    written?;
    Ok(match test {
        Test::Fail(_) => Done::WouldFail,
        Test::Unknown(_) => Done::Untested,
        Test::None | Test::Pass { .. } => Done::Ok,
    })
}

/// How many owners must approve after a Safe's transaction. The numbers before it are named as
/// what was read: they may be wrong, and then the user can see it here.
fn after(planned: &After, safe: &SafeState, source: &str) -> String {
    let (threshold, owners) = (safe.threshold, safe.owners.len());
    match planned {
        After::Sets { threshold: next, owners: left } => format!(
            "{next} of {left} owners must approve a transaction. The transaction itself sets this number. Before it: {threshold} of {owners}, as {source} says."
        ),
        After::Keeps => format!(
            "{threshold} of {owners} owners must approve a transaction, if that is so before it: the transaction does not set this number, and {source} says it."
        ),
        After::Unknown => format!(
            "This tool does not know: the call is to the Safe itself and can change its owners and how many of them must approve. Before it: {threshold} of {owners}, as {source} says."
        ),
    }
}

/// A transaction of the Safe, approved through the member by the words' payment key.
fn transact(env: &mut Env, action: &Action, what: &What, keys: Keys) -> Result<Done, Failure> {
    let words = Public { first: keys.manager.public_key(), pays: keys.material() };
    // Without --safe and --member, the words are taken for the wallet's first: their member, its own Safe.
    let default_member = match action.member {
        Some(member) => member,
        None => keys.member()?,
    };
    // The Safe to sign for: the one that --safe names, else the wallet's own. Never the one that
    // a state file happens to hold.
    let wanted = |chain: u64| action.safe.or_else(|| own_safe(action, chain, &default_member)).map(Some).ok_or_else(|| LOCAL.to_string());
    let asked: Vec<Address> = if action.safe.is_some() { action.member.into_iter().collect() } else { vec![default_member] };
    let guessed = if action.safe.is_none() && action.member.is_none() { vec![default_member, keys::own_safe(&default_member)] } else { Vec::new() };
    let (state, rpc) = load(env, action, &wanted, &asked, &guessed)?;
    let rpc = rpc.as_deref();
    let (source, name) = (source(rpc), network(state.chain)?);
    let wanted = wanted(state.chain)?.expect("a Safe or an error");
    let safe = state.safe.as_ref().ok_or("The state file holds no Safe. Read the state again, with --safe.")?;
    if safe.address != wanted {
        let held = checksum(&safe.address);
        return Err(match action.safe {
            Some(_) => format!("The state file is about the Safe {held}, not about the Safe that --safe names."),
            None => format!(
                "The state file is about the Safe {held}. Without --safe this tool signs only for the wallet's own Safe, which is {}. \
                 To sign for the Safe of the file, name it: --safe {held}",
                checksum(&wanted)
            ),
        }
        .into());
    }
    if let Some(stated) = action.threshold
        && stated != safe.threshold
    {
        return Err(format!(
            "--threshold says that {stated} of the Safe's owners must approve a transaction now, and {source} says {}. One of the two is wrong. Nothing is signed.",
            safe.threshold
        )
        .into());
    }
    let (member, at, row) = act::voter(&state, safe, &words, action.member.as_ref(), |member| own_safe(action, state.chain, member))?;
    let planned = act::plan(what, safe, &member.address)?;
    let tx = &planned.tx;
    let context = act::vote_context(state.chain, member, at, &row);
    let hash = tx.hash(state.chain, &safe.address);
    let digest = sign::vote_digest(&context, &safe.address, tx)?;

    // The other owners' parts, checked before this member signs its own.
    for (owner, _) in &action.with {
        if safe.owners.contains(owner) && state.member(owner).is_none() {
            return Err(format!("--with gives the part of a Winterlock member, and {} is not one. An ordinary owner approves with --sender or --with-signature.", checksum(owner)).into());
        }
    }
    let mut parts: Vec<Part> = action.sender.iter().map(|sender| Part::Sender(*sender)).collect();
    parts.extend(action.with.iter().map(|(owner, data)| Part::Contract { owner: *owner, data: data.clone() }));
    parts.extend(action.with_signature.iter().map(|(owner, signature)| Part::Ecdsa { owner: *owner, signature: *signature }));
    act::check_parts(&member.address, &parts, safe, tx, !action.export)?;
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

    let mut notes = planned.notes.clone();
    if !action.with_signature.is_empty() {
        notes.push("This tool does not check an ECDSA signature itself. The test on the network does, and the Safe does.".into());
    }
    let me = checksum(&safe.address);
    // How long what is signed stays valid, and the transaction that cancels it.
    let valid = |this: &str, it: &str| {
        format!(
            "Until the Safe has carried out a transaction with the nonce {}: {this} or another. To cancel {it}, send another with that nonce first. \
             One that changes nothing: winterlock-exit pay --to {me} --value 0 --safe {me} --rpc URL",
            safe.nonce
        )
    };
    let report = Report {
        network: name,
        chain: state.chain,
        about: ("Safe", safe.address),
        signer: format!("the member {}, with the key at row {at} of the recovery words' rows", checksum(&member.address)),
        does: &planned.does,
        facts: vec![("After it", after(&planned.after, safe, source))],
        notes,
        safe_tx: Some((hash, safe.nonce)),
        to: safe.address,
        from: action.sender.map(|sender| (sender, true)).or(action.from.map(|from| (from, false))),
        valid: valid("this one", "this one"),
        block: (state.block, state.time),
    };
    approve(
        env,
        action,
        &report.plan(match (rpc.is_some(), action.export) {
            (_, true) => "The tool will print this member's part of the approvals. It sends nothing that is signed to any network.",
            (true, false) => "Once it has signed, the tool sends the signed transaction to the endpoint to test it. Whoever runs the endpoint sees it then and could send it. To sign without showing it to anyone, stop here and use --state.",
            (false, false) => "The tool signs from the state file and tests nothing. Nobody sees the signed transaction before you send it.",
        }),
    )?;

    let envelope = sign::vote(&keys, &Records::new(action.records.clone()), &context, &safe.address, tx)?;
    drop(keys);

    if action.export {
        let kept = |why: String| Failure::Undelivered(format!("A signature was made, but the part could not be printed. {why}"));
        let text = format!(
            "{}\nSigned. This is the part of one owner. The Safe needs the approval of {}. The line on standard output is this member's part.\n\
             The one who puts the transaction together gives it to the same command with --with, together with the other parts.\n\
             {}",
            report.head(),
            safe.threshold,
            line("Valid", &valid("one with this part", "this part")).trim_end()
        );
        print(env.err, &text).map_err(kept)?;
        print(env.out, &format!("{}:{}", checksum(&member.address), encode0x(&envelope))).map_err(kept)?;
        return Ok(Done::Ok);
    }
    parts.push(Part::Contract { owner: member.address, data: envelope });
    let data = abi::exec_transaction(tx, &act::pack(&parts));
    deliver(env, action, rpc, &report, &data, Some(abi::word_u128(1)))
}

/// A registration is good for one hour from the time of the block that was read. That time is
/// the endpoint's or a file's word, so it must agree with this computer's clock.
const CLOCK_SLACK: u64 = 15 * 60;

fn check_clock(source: &str, online: bool, block: u64, deadline: u64, now: u64) -> Result<(), String> {
    let differ = |how: &str| {
        format!(
            "The latest block is of {}, as {source} says, and this computer's clock says that it is {} now: {how}. \
             A registration is good for one hour from the block's time, so the two must agree to 15 minutes. Nothing is signed. \
             Set this computer's clock if it is wrong, and read the network again.",
            utc(block),
            utc(now)
        )
    };
    if block > now.saturating_add(CLOCK_SLACK) {
        return Err(differ("the block is later than the clock"));
    }
    if online && block.saturating_add(CLOCK_SLACK) < now {
        return Err(differ("the block is more than 15 minutes old"));
    }
    if now > deadline {
        return Err(format!(
            "The state file is of {}. A registration made from it must be in a block by {}, and by this computer's clock ({}) that time is over. Read the state again.",
            utc(block),
            utc(deadline),
            utc(now)
        ));
    }
    Ok(())
}

/// A transaction to the member: it takes the words' payment key, granted by the words' first key.
fn register(env: &mut Env, action: &Action, replace: bool, keys: Keys) -> Result<Done, Failure> {
    let words = Public { first: keys.manager.public_key(), pays: keys.material() };
    let default_member = match action.member {
        Some(member) => member,
        None => keys.member()?,
    };
    let guessed: Vec<Address> = if action.member.is_none() { vec![default_member] } else { Vec::new() };
    let (state, rpc) = load(env, action, &|_| Ok(action.safe), &[default_member], &guessed)?;
    let rpc = rpc.as_deref();
    let (source, name) = (source(rpc), network(state.chain)?);
    let member = act::managed(&state, &words, action.member.as_ref())?;
    let own = own_safe(action, state.chain, &member.address);
    let (safe, is_own) = match (action.safe, own) {
        (Some(safe), own) => (safe, own == Some(safe)),
        (None, Some(own)) => (own, true),
        (None, None) => return Err(LOCAL.into()),
    };
    let planned = act::registration(&state, member, &words, &safe, is_own, replace)?;
    check_clock(source, rpc.is_some(), state.time, planned.deadline, (env.now)())?;
    let (grant, possession) = sign::registration_digests(&planned)?;
    if let Some(rpc) = rpc {
        let digest = |possession| abi::edit_digest(0, planned.target, &planned.key, possession, planned.deadline);
        same(
            rpc,
            state.block,
            &[("digest of the grant", member.address, digest(false), grant), ("digest of the key's own proof", member.address, digest(true), possession)],
        )?;
    }

    let mut notes = planned.notes.clone();
    if let Some(held) = state.safe.as_ref().filter(|held| held.address == safe && !held.owners.contains(&member.address)) {
        notes.push(format!(
            "The member is not an owner of the Safe {} now. The key approves there only after the Safe has added the member as an owner.",
            checksum(&held.address)
        ));
    }
    let ends = format!("{} (Unix time {})", utc(planned.deadline), planned.deadline);
    let row = match &planned.replaces {
        None => format!("The recovery words' row {}. It is empty, as {source} says.", planned.at),
        Some(held) => format!("The recovery words' row {}. It holds the key {}, as {source} says. This takes that key's place.", planned.at, encode0x(held)),
    };
    let report = Report {
        network: name,
        chain: state.chain,
        about: ("Member", member.address),
        signer: "the member's manager key (the recovery words' first key) and the words' payment key".into(),
        does: &planned.does,
        facts: vec![
            ("Row", row),
            ("Deadline", format!("{ends}. The member takes the registration in a block until then: one hour after the block that was read, which is of {}.", utc(state.time))),
        ],
        notes,
        safe_tx: None,
        to: member.address,
        from: action.from.map(|from| (from, false)),
        valid: format!(
            "Until its deadline, {ends}. Anyone can send it until then. It also ends when another key is written to the member's rows of the recovery words, or when the member's manager changes."
        ),
        block: (state.block, state.time),
    };
    approve(
        env,
        action,
        &report.plan(if rpc.is_some() {
            "Once it has signed, the tool sends the signed transaction to the endpoint to test it. Whoever runs the endpoint sees it then and could send it. To sign without showing it to anyone, stop here and use --state."
        } else {
            "The tool signs from the state file and tests nothing. Nobody sees the signed transaction before you send it."
        }),
    )?;

    let data = sign::registration(&keys, &Records::new(action.records.clone()), &planned)?;
    drop(keys);
    deliver(env, action, rpc, &report, &data, None)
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
        /// The plans that the user was asked about before signing.
        asked: Vec<String>,
    }

    /// The user at the question before signing.
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum User {
        /// Types yes.
        Yes,
        /// Types something else.
        No,
        /// Is not there: the run has no terminal.
        Away,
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

        /// The same for a line on standard error.
        fn field_of_err(&self, name: &str) -> &str {
            let start = format!("{name}:");
            self.err.lines().find_map(|line| line.trim_start().strip_prefix(&start)).unwrap_or_else(|| panic!("no {name} in:\n{}", self.err)).trim()
        }

        fn data(&self) -> Vec<u8> {
            hex::decode(self.field("data")).unwrap()
        }
    }

    /// The keys of the test words, as the tool derives them.
    fn public(words: &str) -> (Public, Address) {
        let keys = Keys::from_text(words.as_bytes()).unwrap();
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

    /// Runs the tool with these arguments and words, against an endpoint or none, with a user
    /// who types yes at the question before signing.
    fn ran(line: &str, words: &str, rpc: Option<&dyn Rpc>) -> Ran {
        ran_with(line, words, rpc, User::Yes)
    }

    fn ran_with(line: &str, words: &str, rpc: Option<&dyn Rpc>, user: User) -> Ran {
        let mut out = Vec::new();
        let (end, err, asked) = ran_to(line, words, rpc, user, &mut out);
        let out = String::from_utf8(out).unwrap();
        // Whatever happens, the words are not printed: "abandon" is most of both test phrases, and
        // in no text of the tool.
        for text in [&out, &err, &format!("{end:?}")] {
            assert!(!text.contains("abandon"), "{text}");
        }
        // And nothing that is printed can move a terminal's cursor or clear its screen.
        for text in [&out, &err] {
            assert!(text.chars().all(|c| c == '\n' || !c.is_control()), "{text:?}");
        }
        Ran { end, out, err, asked }
    }

    thread_local! {
        /// How many seconds pass while the words are typed, in the runs of this test.
        static TYPING: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    }

    /// The same, with standard output going to `out`: how the run ended, what it printed on
    /// standard error, and the plans it asked about. The clock says `NOW` once the words are
    /// given, and `TYPING` seconds less before.
    fn ran_to(line: &str, words: &str, rpc: Option<&dyn Rpc>, user: User, out: &mut dyn Write) -> (Result<Done, Failure>, String, Vec<String>) {
        struct Borrowed<'a>(&'a dyn Rpc);
        impl Rpc for Borrowed<'_> {
            fn ask(&self, requests: &[chain::Request]) -> Result<Vec<chain::Answer>, String> {
                self.0.ask(requests)
            }
        }
        let args: Vec<String> = line.split_whitespace().map(String::from).collect();
        let mut err = Vec::new();
        let mut given = 0;
        let clock = std::cell::Cell::new(NOW - TYPING.get());
        let mut give = || {
            given += 1;
            clock.set(NOW);
            Ok(words.as_bytes().to_vec())
        };
        let mut asked = Vec::new();
        let mut confirm = |plan: &str| {
            asked.push(plan.to_string());
            match user {
                User::Yes => Ok(true),
                User::No => Ok(false),
                User::Away => Err("There is no terminal to ask on before signing. Run the command again with --yes. Nothing is signed.".to_string()),
            }
        };
        let endpoint = |_: &str| -> Result<Box<dyn Rpc + '_>, String> {
            rpc.map(|rpc| Box::new(Borrowed(rpc)) as Box<dyn Rpc>).ok_or_else(|| "this run has no endpoint".to_string())
        };
        let end = run(&args, &mut Env { words: &mut give, confirm: &mut confirm, endpoint: &endpoint, now: &|| clock.get(), out, err: &mut err });
        assert!(given <= 1);
        (end, String::from_utf8(err).unwrap(), asked)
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
        let keys = Keys::from_text(ABANDON_24.as_bytes()).unwrap();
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
        // words on several lines are the same words
        let broken = ABANDON_24.replacen("abandon abandon ", "abandon\nabandon\n", 3);
        assert_eq!(ran("addresses", &format!("\n{broken}\n"), None).out, shown.out);
        // 24 words on two lines, of which the first is a phrase of 12: the keys of the 24
        let long = crate::keys::tests::starts_with_a_phrase();
        let words: Vec<&str> = long.split(' ').collect();
        let pasted = ran("addresses", &format!("{}\n{}\n", words[..12].join(" "), words[12..].join(" ")), None);
        assert_eq!(pasted.out, ran("addresses", &long, None).out);
        assert_ne!(pasted.field("Member"), ran("addresses", ABANDON_12, None).field("Member"));
        // and one word more than a phrase is no phrase
        assert!(ran("addresses", &format!("{ABANDON_12}\nzoo"), None).refusal().contains("13 came"));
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
        let second = folder.0.join("member.json");
        let alone = ran(&format!("read --rpc http://x --member {} --out {}", checksum(&member.address), second.display()), "", Some(&rpc));
        assert!(alone.out.contains("the file holds no Safe"), "{}", alone.out);
        let written: Value = serde_json::from_str(&std::fs::read_to_string(&second).unwrap()).unwrap();
        assert_eq!(State::from_json(&written).unwrap(), State { safe: None, ..held });
        let third = folder.0.join("other.json");
        assert!(ran(&format!("read --rpc http://x --safe {} --out {}", checksum(&EOA), third.display()), "", Some(&rpc)).refusal().contains("does not answer as a Safe"));
        assert!(!third.exists());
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
        let keys = Keys::from_text(ABANDON_12.as_bytes()).unwrap();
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
            // the plan came first, on standard error, and the user was asked once
            assert_eq!(done.asked.len(), 1);
            assert!(done.err.starts_with("Nothing is signed yet.") && done.asked[0].contains(&done.field("SafeTx hash").to_string()));
            // with --rpc the endpoint has seen what was signed, and the output says so and how to cancel
            assert!(done.field("Seen by").starts_with("The endpoint."), "{}", done.out);
            assert!(done.field("Valid").starts_with("Until the Safe has carried out a transaction with the nonce 5"), "{}", done.out);
            assert!(done.field("Valid").ends_with(&format!("winterlock-exit pay --to {0} --value 0 --safe {0} --rpc URL", checksum(&SAFE))));
            assert!(done.out.contains(&format!("cast send {} DATA --rpc-url URL", checksum(&SAFE))));
        }
        // three transactions, three records of the payment key
        assert_eq!(std::fs::read(folder.0.join("r").join(format!("{}.records", hex::encode(&keys.material())))).unwrap().len(), 96);
        // the only owner can't be removed
        let remove = ran(&format!("remove-owner --owner {} {common}", checksum(&member.address)), ABANDON_12, Some(&rpc));
        assert!(remove.refusal().contains("only owner"));
        // the transaction that cancels another: nothing, from the Safe to itself, with the same nonce
        let cancel = ran(&format!("pay --to {} --value 0 {common}", checksum(&SAFE)), ABANDON_12, Some(&rpc));
        assert_eq!(cancel.end, Ok(Done::Ok), "{}", cancel.out);
        let (tx, _) = exec_parts(&cancel.data(), safe.nonce);
        assert_eq!((tx.to, tx.value, tx.data.len()), (SAFE, U256::ZERO, 0));
        assert!(cancel.out.contains("uses up the Safe's nonce 5"), "{}", cancel.out);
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
        // the plan names the row and the deadline as a date and a time
        assert!(registered.asked[0].contains("Row:          The recovery words' row 0. It is empty, as the endpoint says."), "{}", registered.asked[0]);
        assert!(registered.field("Deadline").starts_with("2027-01-15 09:00:00 UTC (Unix time 1800003600). The member takes the registration in a block until then"), "{}", registered.out);
        assert!(registered.field("Valid").starts_with("Until its deadline, 2027-01-15 09:00:00 UTC"), "{}", registered.out);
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
        let action = format!("add-owner --owner {} --records {} --safe {}", checksum(&NEW), folder.0.join("r").display(), checksum(&SAFE));
        let offline = ran(&format!("{action} --state {}", file.display()), ABANDON_12, None);
        assert_eq!(offline.end, Ok(Done::Ok), "{}", offline.out);
        assert!(offline.out.contains("Not tested: no --rpc was given. The state is that of block 100 (2027-01-15 08:00:00 UTC)."), "{}", offline.out);
        // nobody has seen what was signed, and the plan and the output say so
        assert!(offline.asked[0].contains("Nobody sees the signed transaction before you send it."), "{}", offline.asked[0]);
        assert!(offline.field("Seen by").starts_with("Nobody."), "{}", offline.out);
        assert!(offline.out.contains("as the state file says") && !offline.out.contains("endpoint says"), "{}", offline.out);
        let online = ran(&format!("{action} --rpc http://x"), ABANDON_12, Some(&rpc));
        assert_eq!(offline.data(), online.data());
        // the file is about one Safe, and says so when another is named
        let other = ran(&format!("{} --state {}", action.replace(&checksum(&SAFE), &checksum(&EOA)), file.display()), ABANDON_12, None);
        assert!(other.refusal().contains("not about the Safe that --safe names"), "{}", other.refusal());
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
        // a part stays valid like a transaction, and the output says how to cancel it
        assert_eq!(
            exported.field_of_err("Valid"),
            format!(
                "Until the Safe has carried out a transaction with the nonce 5: one with this part or another. To cancel this part, send another with that nonce first. \
                 One that changes nothing: winterlock-exit pay --to {0} --value 0 --safe {0} --rpc URL",
                checksum(&SAFE)
            )
        );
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
        // an owner that is no member has no part for --with, whatever the bytes
        let plain = ran(&format!("{pay} --with {}:0x01", checksum(&EOA)), ABANDON_12, Some(&rpc));
        assert!(plain.refusal().starts_with(&format!("--with gives the part of a Winterlock member, and {} is not one.", checksum(&EOA))), "{}", plain.refusal());
        // a member's part that is no vote on this transaction, and an address that is no owner
        let empty = ran(&format!("{pay} --with {}:0x01", checksum(&theirs.address)), ABANDON_12, Some(&rpc));
        assert!(empty.refusal().contains("not for this transaction"), "{}", empty.refusal());
        let stranger = ran(&format!("{pay} --with {}:0x01", checksum(&NEW)), ABANDON_12, Some(&rpc));
        assert!(stranger.refusal().contains("is not an owner of the Safe"), "{}", stranger.refusal());
        // none of these refusals signed anything: the key's one record is of the payment above
        assert_eq!(std::fs::read(records.join(format!("{}.records", hex::encode(&public(ABANDON_12).0.pays)))).unwrap().len(), 32);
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
        assert!(done.out.contains("It would FAIL on the latest block. The endpoint said: \"execution reverted: GS013\"."), "{}", done.out);
        assert!(done.out.contains("Do not send it as it is."));
        // the transaction is printed all the same: it is signed, and the endpoint has seen it
        assert_eq!(done.field("to"), checksum(&SAFE));
        assert!(done.data().starts_with(&[0x6a, 0x76, 0x12, 0x02]));
        // the file of --out never holds a transaction that failed its test
        assert!(done.out.contains("Nothing was written to") && !out.exists());
        assert_eq!(exit_code(&done.end), 3);
    }

    /// The tool writes no file over another: a name that is taken is refused before the words
    /// are read and before the network is asked. So after a run that wrote nothing, no older
    /// transaction lies under the name.
    #[test]
    fn a_file_that_is_there_is_not_written_over() {
        let folder = Folder::new();
        let member = wallet(ABANDON_12, SAFE);
        let rpc = network_of(state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]), None);
        let (taken, state_file) = (folder.0.join("tx.json"), folder.0.join("state.json"));
        std::fs::write(&taken, "the transaction of an earlier run\n").unwrap();
        assert_eq!(ran(&format!("read --rpc http://x --safe {} --out {}", checksum(&SAFE), state_file.display()), "", Some(&rpc)).end, Ok(Done::Ok));
        let asked = rpc.asked.borrow().len();
        let refusal = format!("{} exists already. Give another name, or remove it.", taken.display());
        let common = format!("--safe {} --records {} --out {}", checksum(&SAFE), folder.0.join("r").display(), taken.display());
        // No words are given to these runs: they would be refused for that, had they been read.
        for line in [
            format!("pay --to {} --value 1 --rpc http://x {common}", checksum(&NEW)),
            format!("add-owner --owner {} --state {} {common}", checksum(&NEW), state_file.display()),
            format!("register --rpc http://x {common}"),
            format!("read --rpc http://x --safe {} --out {}", checksum(&SAFE), taken.display()),
            // the state file of an earlier read is not written over either
            format!("read --rpc http://x --safe {} --out {}", checksum(&SAFE), state_file.display()),
        ] {
            let refused = ran(&line, "", Some(&rpc));
            let named = if line.ends_with("state.json") { refusal.replace("tx.json", "state.json") } else { refusal.clone() };
            assert_eq!(refused.refusal(), named, "{line}");
            assert_eq!(exit_code(&refused.end), 1);
            assert!(refused.out.is_empty() && refused.asked.is_empty());
        }
        assert_eq!(std::fs::read_to_string(&taken).unwrap(), "the transaction of an earlier run\n");
        assert_eq!(rpc.asked.borrow().len(), asked);
        assert!(!folder.0.join("r").exists());
        // a link that leads nowhere is there too: the file it names is not made
        #[cfg(unix)]
        {
            let link = folder.0.join("link.json");
            std::os::unix::fs::symlink(folder.0.join("elsewhere.json"), &link).unwrap();
            let refused = ran(&format!("pay --to {} --value 1 --rpc http://x --safe {} --records {} --out {}", checksum(&NEW), checksum(&SAFE), folder.0.join("r").display(), link.display()), "", Some(&rpc));
            assert!(refused.refusal().ends_with("link.json exists already. Give another name, or remove it."), "{}", refused.refusal());
            assert!(!folder.0.join("elsewhere.json").exists());
        }
        // with the name free, the same run writes the file
        std::fs::remove_file(&taken).unwrap();
        let done = ran(&format!("pay --to {} --value 1 --rpc http://x {common}", checksum(&NEW)), ABANDON_12, Some(&rpc));
        assert_eq!(done.end, Ok(Done::Ok), "{}", done.out);
        assert!(std::fs::read_to_string(&taken).unwrap().starts_with("{\"chainId\": 11155111, "));
    }

    /// The exit codes, as the README lists them.
    #[test]
    fn the_exit_codes() {
        let why = String::new;
        assert_eq!(exit_code(&Ok(Done::Ok)), 0);
        assert_eq!(exit_code(&Err(Failure::Refused(why()))), 1);
        assert_eq!(exit_code(&Err(Failure::Usage(why()))), 2);
        assert_eq!(exit_code(&Ok(Done::WouldFail)), 3);
        assert_eq!(exit_code(&Ok(Done::Untested)), 4);
        assert_eq!(exit_code(&Err(Failure::Undelivered(why()))), 5);
        // a wrong command line is the only end with the code 2
        assert_eq!(exit_code(&ran("pay --nonce 1", "", None).end), 2);
        assert_eq!(exit_code(&ran("addresses", "", None).end), 1);
        assert_eq!(exit_code(&ran("addresses", ABANDON_12, None).end), 0);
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
    /// Nothing is signed or recorded before the user has seen the plan and typed yes, and nothing
    /// signed reaches the endpoint before that.
    #[test]
    fn the_plan_comes_before_the_signature() {
        let folder = Folder::new();
        let records = folder.0.join("r");
        let member = wallet(ABANDON_12, SAFE);
        let held = state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]);
        let rpc = network_of(held, None);
        let swap = format!("swap-owner --new-owner {} --rpc http://x --safe {} --records {}", checksum(&NEW), checksum(&SAFE), records.display());
        let tested = || rpc.asked.borrow().iter().filter(|(method, _)| method == "eth_estimateGas").count();

        // the user reads the plan and does not type yes
        let stopped = ran_with(&swap, ABANDON_12, Some(&rpc), User::No);
        assert_eq!(stopped.refusal(), "You did not answer yes. Nothing is signed.");
        assert!(stopped.out.is_empty() && !records.exists() && tested() == 0);
        let plan = &stopped.asked[0];
        assert_eq!(stopped.err.trim_end(), plan.trim_end());
        for said in [
            "Nothing is signed yet.",
            "Network:      Sepolia (chain id 11155111)",
            &format!("Safe:         {}", checksum(&SAFE)),
            &format!("What it does: The Safe replaces its owner {} (the Winterlock member) with {}.", checksum(&member.address), checksum(&NEW)),
            "After it:     1 of 1 owners must approve a transaction, if that is so before it: the transaction does not set this number, and the endpoint says it.",
            "Safe nonce:   5",
            "SafeTx hash:  0x",
            "the tool sends the signed transaction to the endpoint to test it. Whoever runs the endpoint sees it then and could send it.",
        ] {
            assert!(plan.contains(said), "{said}\n{plan}");
        }
        assert!(!plan.contains("data:"));

        // nobody to ask: refused, with the way to go on
        let away = ran_with(&swap, ABANDON_12, Some(&rpc), User::Away);
        assert!(away.refusal().contains("--yes") && away.refusal().ends_with("Nothing is signed."), "{}", away.refusal());
        assert!(away.out.is_empty() && !records.exists() && tested() == 0);
        // the plan was printed all the same
        assert!(away.err.contains("What it does: The Safe replaces its owner"));

        // --yes: not asked, and signed
        let yes = ran_with(&format!("{swap} --yes"), ABANDON_12, Some(&rpc), User::Away);
        assert_eq!(yes.end, Ok(Done::Ok), "{}", yes.out);
        assert!(yes.asked.is_empty() && yes.err.starts_with("Nothing is signed yet.") && records.exists() && tested() == 1);

        // a registration is asked about in the same way, with its row and its deadline
        let (keys, _) = public(ABANDON_24);
        let empty = member_state(keys.first, vec![]);
        let rpc = network_of(state(Some(safe_state(vec![empty.address], 1)), vec![empty.clone()]), None);
        let register = format!("register --rpc http://x --safe {} --member {} --records {}", checksum(&SAFE), checksum(&empty.address), folder.0.join("r2").display());
        let stopped = ran_with(&register, ABANDON_24, Some(&rpc), User::No);
        assert_eq!(stopped.refusal(), "You did not answer yes. Nothing is signed.");
        assert!(!folder.0.join("r2").exists());
        for said in [&format!("Member:       {}", checksum(&empty.address)), "Row:          The recovery words' row 1. It is empty, as the endpoint says.", "Deadline:     2027-01-15 09:00:00 UTC"] {
            assert!(stopped.asked[0].contains(said), "{said}\n{}", stopped.asked[0]);
        }

        // one member's part: asked too, and the plan says that nothing signed goes to a network
        let part = ran_with(&format!("{swap} --export"), ABANDON_12, Some(&network_of(state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]), None)), User::No);
        assert!(part.asked[0].contains("It sends nothing that is signed to any network."), "{}", part.asked[0]);
        assert!(part.out.is_empty());
    }

    /// An endpoint that takes the signed transaction for the test and gives no verdict: the
    /// transaction is printed all the same, and the run says that it is not tested.
    #[test]
    fn what_is_signed_is_always_printed() {
        let folder = Folder::new();
        let member = wallet(ABANDON_12, SAFE);
        let held = state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]);
        let honest = network_of(held.clone(), None);
        let line = |records: &str, more: &str| format!("pay --to {} --value 1 --rpc http://x --safe {} --records {} {more}", checksum(&NEW), checksum(&SAFE), folder.0.join(records).display());
        let expected = ran(&line("r0", ""), ABANDON_12, Some(&honest));

        // the call answers, and the gas estimate is no number
        let odd = Fake::new(|method, params| if method == "eth_estimateGas" { Ok(json!("a lot")) } else { (honest.answer)(method, params) });
        let out = folder.0.join("tx.json");
        let done = ran(&line("r1", &format!("--out {}", out.display())), ABANDON_12, Some(&odd));
        assert_eq!(done.end, Ok(Done::Untested), "{}", done.out);
        assert_eq!(exit_code(&done.end), 4);
        assert_eq!(done.data(), expected.data());
        assert!(done.field("Test").starts_with("The test could not be done. The endpoint's answer is not a number."), "{}", done.out);
        assert!(done.out.contains("The transaction above is signed all the same."));
        assert!(done.field("Seen by").starts_with("The endpoint."));
        // the file holds it: it is not one that failed its test
        assert_eq!(std::fs::read_to_string(&out).unwrap(), format!("{}\n", done.out.lines().find(|l| l.starts_with("{\"chainId\"")).unwrap()));

        // the endpoint stops answering once it has the signed transaction
        struct Silent<'a>(&'a dyn Rpc);
        impl Rpc for Silent<'_> {
            fn ask(&self, requests: &[chain::Request]) -> Result<Vec<chain::Answer>, String> {
                if requests.iter().any(|(method, _)| *method == "eth_estimateGas") {
                    return Err("Asking the endpoint failed. It did not answer all requests within 90 seconds, and the tool stopped waiting.".into());
                }
                self.0.ask(requests)
            }
        }
        let done = ran(&line("r2", ""), ABANDON_12, Some(&Silent(&honest)));
        assert_eq!(done.end, Ok(Done::Untested), "{}", done.out);
        assert_eq!(done.data(), expected.data());
        assert!(done.field("Test").starts_with("The test could not be done. Asking the endpoint failed. It did not answer all requests within 90 seconds, and the tool stopped waiting."), "{}", done.out);

        // the same for a registration
        let (keys, _) = public(ABANDON_24);
        let empty = member_state(keys.first, vec![]);
        let honest = network_of(state(Some(safe_state(vec![empty.address], 1)), vec![empty.clone()]), None);
        let register = format!("register --rpc http://x --safe {} --member {} --records {}", checksum(&SAFE), checksum(&empty.address), folder.0.join("r3").display());
        let done = ran(&register, ABANDON_24, Some(&Silent(&honest)));
        assert_eq!(done.end, Ok(Done::Untested), "{}", done.out);
        assert_eq!(done.field("to"), checksum(&empty.address));
        assert!(done.data().len() > 4_000);
    }

    /// The Safe answers the test with false: said as a failure.
    #[test]
    fn a_safe_that_would_not_carry_it_out() {
        let folder = Folder::new();
        let member = wallet(ABANDON_12, SAFE);
        let honest = network_of(state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]), None);
        let rpc = Fake::new(|method, params| {
            let exec = method == "eth_call" && params[0]["data"].as_str().is_some_and(|data| data.starts_with("0x6a761202"));
            if exec { Ok(json!(encode0x(&[0u8; 32]))) } else { (honest.answer)(method, params) }
        });
        let done = ran(&format!("pay --to {} --value 1 --rpc http://x --safe {} --records {}", checksum(&NEW), checksum(&SAFE), folder.0.join("r").display()), ABANDON_12, Some(&rpc));
        assert_eq!(done.end, Ok(Done::WouldFail), "{}", done.out);
        assert!(done.field("Test").starts_with("It would FAIL on the latest block. The Safe would not carry it out."), "{}", done.out);
    }

    /// Standard output that is closed after the keys have signed: the run does not end as a
    /// refusal, and nothing was sent to the endpoint for a test.
    #[test]
    fn a_signature_that_cannot_be_printed_is_no_refusal() {
        struct Closed;
        impl Write for Closed {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
                Err(std::io::ErrorKind::BrokenPipe.into())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let folder = Folder::new();
        let member = wallet(ABANDON_12, SAFE);
        let rpc = network_of(state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]), None);
        let line = format!("pay --to {} --value 1 --rpc http://x --safe {} --records {}", checksum(&NEW), checksum(&SAFE), folder.0.join("r").display());
        let (end, _, _) = ran_to(&line, ABANDON_12, Some(&rpc), User::Yes, &mut Closed);
        assert!(matches!(&end, Err(Failure::Undelivered(why)) if why.starts_with("A signature was made, but the transaction could not be printed.")), "{end:?}");
        assert_eq!(exit_code(&end), 5);
        assert!(folder.0.join("r").exists());
        assert!(rpc.asked.borrow().iter().all(|(method, _)| method != "eth_estimateGas"));
        // a file of --out that can't be written: the transaction is on standard output, and the end says so
        let out = folder.0.join("no-such-folder").join("tx.json");
        let done = ran(&format!("{line} --out {}", out.display()), ABANDON_12, Some(&rpc));
        assert!(matches!(&done.end, Err(Failure::Undelivered(why)) if why.starts_with("The signed transaction is printed above, but not written to a file.")), "{:?}", done.end);
        assert_eq!(exit_code(&done.end), 5);
        // and a file that appears under the name while the run goes on is not written over
        let late = folder.0.join("late.json");
        let appears = Fake::new(|method, params| {
            if method == "eth_estimateGas" {
                std::fs::write(&late, "of another run\n").unwrap();
            }
            (rpc.answer)(method, params)
        });
        let done = ran(&format!("{line} --out {}", late.display()), ABANDON_12, Some(&appears));
        assert!(matches!(&done.end, Err(Failure::Undelivered(why)) if why.starts_with("The signed transaction is printed above, but not written to a file.")), "{:?}", done.end);
        assert_eq!(std::fs::read_to_string(&late).unwrap(), "of another run\n");
        assert!(done.data().starts_with(&[0x6a, 0x76, 0x12, 0x02]) && done.out.contains("It would pass"));
    }

    /// The real curl and an endpoint that lies in its error messages: what it sends can't repaint
    /// the terminal or pass for the tool's own lines, before signing and after.
    #[test]
    fn an_endpoints_text_is_never_printed_raw() {
        use crate::chain::tests::{Reply, serve};
        let folder = Folder::new();
        let member = wallet(ABANDON_12, SAFE);
        let held = state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]);
        let forged = "boom\u{1b}[2J\u{1b}[H\r\nTest:         It would pass on the latest block.\n  to:     0x00000000000000000000000000000000000000f1\u{202e}";
        /// What the honest endpoint would answer, as the test endpoint sends it.
        fn answered(answer: chain::Answer) -> Reply {
            match answer {
                Ok(result) => Reply::Result(result),
                Err(message) => Reply::Error(message),
            }
        }
        let limits = chain::Limits { deadline: std::time::Duration::from_secs(30), answer: 1 << 20, total: 4 << 20 };
        let line = |records: &str| format!("pay --to {} --value 1 --rpc http://x --safe {} --records {}", checksum(&NEW), checksum(&SAFE), folder.0.join(records).display());
        // (runs of spaces are one space: the text has nothing of the shape of the tool's own lines)
        let quoted = "The endpoint said: \"boom?[2J?[H??Test: It would pass on the latest block.? to: 0x00000000000000000000000000000000000000f1?\"";

        // after signing: the test's answer
        let fake = network_of(held.clone(), None);
        let server = serve(move |method, params| if method == "eth_estimateGas" { Reply::Error(forged.into()) } else { answered((fake.answer)(method, params)) });
        let done = ran(&line("r1"), ABANDON_12, Some(&server.curl(limits)));
        assert_eq!(done.end, Ok(Done::WouldFail), "{}", done.out);
        assert_eq!(done.field("Test"), format!("It would FAIL on the latest block. {quoted}."));
        // one line says how the test went, and one names the receiver: the tool's own
        assert_eq!(done.out.lines().filter(|l| l.trim_start().starts_with("Test:")).count(), 1);
        assert_eq!(done.out.lines().filter(|l| l.trim_start().starts_with("to:")).count(), 1);
        assert_eq!(done.field("to"), checksum(&SAFE));

        // before signing: a read of the member, and the digest that is compared
        let fake = network_of(held.clone(), None);
        let server = serve(move |method, params| {
            let approval = method == "eth_call" && params[0]["data"].as_str().is_some_and(|data| data.starts_with(&encode0x(&abi::approval_digest(0, &SAFE, &[0; 32], &U256::ZERO)[..4])));
            if approval { Reply::Error(forged.into()) } else { answered((fake.answer)(method, params)) }
        });
        let refused = ran(&line("r2"), ABANDON_12, Some(&server.curl(limits)));
        assert_eq!(refused.refusal(), format!("{} did not give its digest of the approval. {quoted}. Nothing is signed.", checksum(&member.address)));
        assert!(refused.out.is_empty() && !folder.0.join("r2").exists());

        // an answer that is no JSON-RPC at all
        let server = serve(move |_, _| Reply::Raw(format!("<html>{forged}</html>").into_bytes()));
        let refused = ran(&line("r3"), ABANDON_12, Some(&server.curl(limits)));
        assert!(refused.refusal().starts_with("The endpoint did not answer each request with JSON-RPC. The endpoint said: \"<html>boom?[2J"), "{}", refused.refusal());
    }

    #[test]
    fn text_for_a_terminal_has_no_control_characters() {
        assert_eq!(plain("two\nlines"), "two\nlines");
        assert_eq!(plain("a\u{1b}[2Jb\rc\u{7}d\te\u{9b}f"), "a?[2Jb?c?d?e?f");
    }

    /// A threshold that the endpoint claims: the plan says which number the transaction sets and
    /// where the number before it comes from, never "as now", and the user can state the number
    /// that they know.
    #[test]
    fn a_claimed_threshold_is_shown_and_can_be_checked() {
        let folder = Folder::new();
        let records = folder.0.join("r");
        let member = wallet(ABANDON_12, SAFE);
        // the Safe really needs 1 of 2: the endpoint says 2 of 2
        let claimed = state(Some(safe_state(vec![member.address, EOA], 2)), vec![member.clone()]);
        let rpc = network_of(claimed, None);
        let common = format!("--rpc http://x --safe {} --records {} --sender {}", checksum(&SAFE), records.display(), checksum(&EOA));
        let add = format!("add-owner --owner {} {common}", checksum(&NEW));
        let shown = ran_with(&add, ABANDON_12, Some(&rpc), User::No);
        let after = "After it:     2 of 3 owners must approve a transaction. The transaction itself sets this number. Before it: 2 of 2, as the endpoint says.";
        assert!(shown.asked[0].contains(after), "{}", shown.asked[0]);
        assert!(!shown.asked[0].contains("as now"));
        // the user knows that one owner is enough, and says so: refused with both numbers
        let stated = ran(&format!("{add} --threshold 1"), ABANDON_12, Some(&rpc));
        assert_eq!(
            stated.refusal(),
            "--threshold says that 1 of the Safe's owners must approve a transaction now, and the endpoint says 2. One of the two is wrong. Nothing is signed."
        );
        assert!(stated.asked.is_empty() && !records.exists());
        // the same for the other commands of a Safe, and from a state file
        let file = folder.0.join("state.json");
        assert_eq!(ran(&format!("read --rpc http://x --safe {} --out {}", checksum(&SAFE), file.display()), "", Some(&rpc)).end, Ok(Done::Ok));
        for command in [format!("remove-owner --owner {}", checksum(&EOA)), format!("swap-owner --new-owner {}", checksum(&NEW)), format!("pay --to {} --value 1", checksum(&NEW))] {
            assert!(ran(&format!("{command} {common} --threshold 1"), ABANDON_12, Some(&rpc)).refusal().contains("the endpoint says 2"), "{command}");
            let offline = format!("{command} --state {} --safe {} --records {} --sender {} --threshold 3", file.display(), checksum(&SAFE), records.display(), checksum(&EOA));
            assert!(ran(&offline, ABANDON_12, None).refusal().contains("--threshold says that 3") && !records.exists(), "{command}");
        }
        // the number that was read, stated: signed, and the output repeats what the transaction sets
        let agreed = ran(&format!("{add} --threshold 2"), ABANDON_12, Some(&rpc));
        assert_eq!(agreed.end, Ok(Done::Ok), "{}", agreed.out);
        assert!(agreed.out.contains(after) && !agreed.out.contains("as now") && !agreed.err.contains("as now"));
        // a removal that lowers the threshold names both numbers
        let remove = ran_with(&format!("remove-owner --owner {} {common}", checksum(&EOA)), ABANDON_12, Some(&rpc), User::No);
        assert!(remove.asked[0].contains("After it:     1 of 1 owners must approve a transaction. The transaction itself sets this number. Before it: 2 of 2, as the endpoint says."), "{}", remove.asked[0]);
        assert!(remove.asked[0].contains("The threshold goes down from 2 to 1"));
        // a call to the Safe itself: the tool does not know
        let itself = ran_with(&format!("pay --to {} --value 0 --data 0x694e80c30000000000000000000000000000000000000000000000000000000000000001 {common}", checksum(&SAFE)), ABANDON_12, Some(&rpc), User::No);
        assert!(itself.asked[0].contains("After it:     This tool does not know"), "{}", itself.asked[0]);
    }

    /// A registration's deadline counts from the block's time, which an endpoint or a file
    /// claims: it must agree with this computer's clock.
    #[test]
    fn a_registration_checks_the_blocks_time_against_the_clock() {
        let folder = Folder::new();
        let records = folder.0.join("r");
        let (keys, _) = public(ABANDON_12);
        let member = member_state(keys.first, vec![]);
        let file = folder.0.join("state.json");
        let online = format!("register --rpc http://x --safe {} --member {} --records {}", checksum(&SAFE), checksum(&member.address), records.display());
        let offline = format!("register --state {} --safe {} --member {} --records {}", file.display(), checksum(&SAFE), checksum(&member.address), records.display());
        let at = |time: u64| State { time, ..state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]) };
        let tried = |time: u64, from_file: bool| {
            if from_file {
                std::fs::write(&file, at(time).to_json().to_string()).unwrap();
                ran(&offline, ABANDON_12, None)
            } else {
                ran(&online, ABANDON_12, Some(&network_of(at(time), None)))
            }
        };

        // a block of the year 2100: a grant that would be good until then
        for from_file in [false, true] {
            let far = tried(4_102_444_800, from_file);
            let source = if from_file { "the state file" } else { "the endpoint" };
            assert_eq!(
                far.refusal(),
                format!(
                    "The latest block is of 2100-01-01 00:00:00 UTC, as {source} says, and this computer's clock says that it is 2027-01-15 08:01:40 UTC now: the block is later than the clock. \
                     A registration is good for one hour from the block's time, so the two must agree to 15 minutes. Nothing is signed. \
                     Set this computer's clock if it is wrong, and read the network again."
                )
            );
            assert!(far.asked.is_empty() && !records.exists());
            // up to 15 minutes ahead is taken, one second more is not
            assert!(tried(NOW + 901, from_file).refusal().contains("the block is later than the clock"));
        }
        // an endpoint whose latest block is old
        assert!(tried(NOW - 901, false).refusal().contains("the block is more than 15 minutes old"));
        assert!(!records.exists());
        // a state file may be older, until its registration's hour is over
        assert!(tried(NOW - 3_601, true).refusal().contains("Read the state again"));
        assert!(!records.exists());
        for (time, from_file) in [(NOW + 900, false), (NOW - 900, false), (NOW - 3_600, true), (NOW + 900, true)] {
            let done = tried(time, from_file);
            assert_eq!(done.end, Ok(Done::Ok), "{time} {from_file}: {}", done.out);
            assert!(done.field("Deadline").starts_with(&format!("{} (Unix time {})", utc(time + 3_600), time + 3_600)), "{}", done.out);
        }
    }

    /// The clock is read when the block's time is checked, not when the program starts: the
    /// words may be typed long after that. Sixteen minutes at the prompt, and an endpoint whose
    /// latest block is of the time after them.
    #[test]
    fn the_clock_is_read_when_it_is_checked() {
        let folder = Folder::new();
        let (keys, _) = public(ABANDON_12);
        let member = member_state(keys.first, vec![]);
        let at = |time: u64| State { time, ..state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]) };
        let register = |records: &str| format!("register --rpc http://x --safe {} --member {} --records {}", checksum(&SAFE), checksum(&member.address), folder.0.join(records).display());
        TYPING.set(16 * 60);
        let done = ran(&register("r1"), ABANDON_12, Some(&network_of(at(NOW), None)));
        assert_eq!(done.end, Ok(Done::Ok), "{:?}", done.end);
        assert!(done.field("Deadline").starts_with(&utc(NOW + 3_600)), "{}", done.out);
        // a refusal names the time of the check as now, not the time of the start
        let far = ran(&register("r2"), ABANDON_12, Some(&network_of(at(NOW + 901), None)));
        assert!(far.refusal().contains(&format!("this computer's clock says that it is {} now: the block is later than the clock", utc(NOW))), "{}", far.refusal());
        assert!(!far.refusal().contains(&utc(NOW - 16 * 60)));
        // a block of the time when the program started is sixteen minutes old by now
        let old = ran(&register("r3"), ABANDON_12, Some(&network_of(at(NOW - 16 * 60), None)));
        assert!(old.refusal().contains("the block is more than 15 minutes old"), "{}", old.refusal());
    }

    /// A state file does not choose the Safe: without `--safe` the tool signs for the wallet's
    /// own Safe only.
    #[test]
    fn a_state_file_does_not_pick_the_safe() {
        if cfg!(feature = "local-chains") {
            return;
        }
        let folder = Folder::new();
        let records = folder.0.join("r");
        let file = folder.0.join("state.json");
        let (_, address) = public(ABANDON_12);
        let own = keys::own_safe(&address);
        // a file about another Safe of which the member is an owner too
        let member = member_state(public(ABANDON_12).0.first, vec![(0, payment_key(public(ABANDON_12).0.pays, own)), (1, payment_key(public(ABANDON_12).0.pays, SAFE))]);
        let other = state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]);
        std::fs::write(&file, other.to_json().to_string()).unwrap();
        let pay = format!("pay --to {} --value 1 --state {} --records {}", checksum(&NEW), file.display(), records.display());
        let refused = ran(&pay, ABANDON_12, None);
        assert_eq!(
            refused.refusal(),
            format!(
                "The state file is about the Safe {0}. Without --safe this tool signs only for the wallet's own Safe, which is {1}. To sign for the Safe of the file, name it: --safe {0}",
                checksum(&SAFE),
                checksum(&own)
            )
        );
        assert!(refused.asked.is_empty() && !records.exists());
        // named, it is signed for
        let named = ran(&format!("{pay} --safe {}", checksum(&SAFE)), ABANDON_12, None);
        assert_eq!((&named.end, named.field("to")), (&Ok(Done::Ok), checksum(&SAFE).as_str()));
        // a file about the wallet's own Safe needs no name
        let mine = state(Some(SafeState { address: own, ..safe_state(vec![member.address], 1) }), vec![member.clone()]);
        std::fs::write(&file, mine.to_json().to_string()).unwrap();
        let unnamed = ran(&pay, ABANDON_12, None);
        assert_eq!((&unnamed.end, unnamed.field("to")), (&Ok(Done::Ok), checksum(&own).as_str()));
        // and a file without a Safe has nothing to sign for
        std::fs::write(&file, State { safe: None, ..mine }.to_json().to_string()).unwrap();
        assert!(ran(&pay, ABANDON_12, None).refusal().contains("holds no Safe"));
    }

    /// On a local test chain the wallet's own Safe is elsewhere: without its address nothing is
    /// read as a Safe and nothing is signed.
    #[test]
    fn a_local_chain_needs_the_safe_named() {
        if !cfg!(feature = "local-chains") {
            return;
        }
        let folder = Folder::new();
        let records = folder.0.join("r");
        let file = folder.0.join("state.json");
        let (keys, _) = public(ABANDON_12);
        let member = member_state(keys.first, vec![(0, payment_key(keys.pays, SAFE))]);
        let held = State { chain: 31_337, ..state(Some(safe_state(vec![member.address], 1)), vec![member.clone()]) };
        let rpc = network_of(held.clone(), None);
        std::fs::write(&file, held.to_json().to_string()).unwrap();
        let local = "On a local test chain the wallet's own Safe has another address";
        let pay = format!("pay --to {} --value 1 --records {}", checksum(&NEW), records.display());
        for source in ["--rpc http://x".to_string(), format!("--state {}", file.display())] {
            assert!(ran(&format!("{pay} {source}"), ABANDON_12, Some(&rpc)).refusal().starts_with(local), "{source}");
            let without_safe = State { safe: None, ..held.clone() };
            std::fs::write(&file, without_safe.to_json().to_string()).unwrap();
            assert!(ran(&format!("register --records {} {source}", records.display()), ABANDON_12, Some(&network_of(without_safe, None))).refusal().starts_with(local), "{source}");
            std::fs::write(&file, held.to_json().to_string()).unwrap();
        }
        assert!(!records.exists());
        // the read of the network stopped before any Safe was asked
        assert!(rpc.asked.borrow().iter().all(|(method, _)| method != "eth_call"));
        // with the Safe named, the chain is one to sign for
        let named = ran(&format!("{pay} --rpc http://x --own-safe {}", checksum(&SAFE)), ABANDON_12, Some(&rpc));
        assert_eq!(named.end, Ok(Done::Ok), "{}", named.out);
        assert!(named.out.contains("a local test chain (chain id 31337)"));
    }
}
