//! The command line. Recovery words are never part of it: they come on standard input. So a
//! refusal here never repeats an argument that is not an option's name, in case words were typed
//! in the wrong place.

use std::path::PathBuf;

use winterlock_core::U256;
use winterlock_core::hex;

use crate::abi::Address;
use crate::act::What;

pub const USAGE: &str = "\
winterlock-exit: recovery words in, a signed Safe transaction out.
For the test networks only (Sepolia, Arbitrum Sepolia, Base Sepolia). Unaudited.

The recovery words are read from standard input: 12 or 24 words.
They are never an argument. The tool prints a transaction: its `to` and `data`.
You send it from any account, with any wallet or tool that can send a
transaction with data. The tool itself sends nothing.

Before it signs, an action shows its plan and asks. Type yes to sign.

Commands without a network:
  addresses                 Words in. Prints the member's address, its own Safe
                            and the public keys of the words.

Reading a network (no words):
  read --rpc URL (--safe 0x.. | --member 0x..) --out FILE
                            Writes the state that an action needs to FILE,
                            which must not exist yet.

Actions (words in, each with --rpc URL or --state FILE):
  add-owner --owner 0x..    The Safe adds an owner, and sets the threshold to
                            the number that the tool read.
  remove-owner --owner 0x.. The Safe removes an owner.
  swap-owner --new-owner 0x..
                            The Safe replaces the Winterlock member by an owner.
  pay --to 0x.. --value WEI [--data 0x..]
                            The Safe sends ETH or makes a call.
  register [--safe 0x..] [--replace]
                            A transaction to the member: it takes the words'
                            payment key for the wallet's own Safe, or for the
                            shared Safe that --safe names.

Options of the actions:
  --rpc URL                 Read the network now, and test the transaction
                            there once it is signed: the endpoint sees it then.
                            https, or http to this computer.
  --state FILE              Use the state that `read` wrote. No network, and
                            nobody sees the signed transaction.
  --safe 0x..               The Safe to act on. Without it: the wallet's own.
  --member 0x..             The member to sign through. Needed when the words
                            are not the wallet's first words.
  --threshold N             How many owners must approve now, as you know it.
                            The tool stops if it reads another number.
  --yes                     Sign without asking. Needed where there is no
                            terminal to ask on. Nobody has read the plan of
                            such a run. With --rpc the network is read again
                            and the plan may be another than you saw. With
                            --state FILE it is the plan of that file.
  --out FILE                Also write {chainId, to, value, data} to FILE,
                            which must not exist yet.
  --from 0x..               The account that will send (for the test).
  --records DIR             Where the count of each key's signatures is kept.
                            Default: winterlock-exit-records

For a Safe that needs more than one approval:
  --sender 0x..             An owner that sends the transaction itself.
  --export                  Print only this member's part, as one line on
                            standard output: 0xMEMBER:0xPART
  --with 0xMEMBER:0xPART    Another member's part. May be repeated.
  --with-signature 0xOWNER:0xSIGNATURE
                            An owner's ECDSA signature (65 bytes) of the SafeTx
                            hash. Its last byte is 1b or 1c. For a signature
                            made as a signed message, add 4 to it: 1f or 20.
                            May be repeated.

  help, version
";

/// Where the records are kept when `--records` does not say.
pub const RECORDS: &str = "winterlock-exit-records";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    Help,
    Version,
    Addresses,
    Read { rpc: String, safe: Option<Address>, member: Option<Address>, out: PathBuf },
    Act(Box<Action>),
}

/// Where an action takes the network's state from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    Rpc(String),
    State(PathBuf),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Task {
    /// A transaction of the Safe.
    Safe(What),
    /// The registration of the words' payment key at the member.
    Register { replace: bool },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Action {
    pub task: Task,
    pub source: Source,
    pub safe: Option<Address>,
    pub member: Option<Address>,
    /// The wallet's own Safe, on a local test chain (builds with `local-chains` only).
    pub own_safe: Option<Address>,
    pub sender: Option<Address>,
    pub from: Option<Address>,
    /// The Safe's threshold as the user states it: the number read must be the same.
    pub threshold: Option<u64>,
    /// Sign without asking.
    pub yes: bool,
    pub export: bool,
    pub with: Vec<(Address, Vec<u8>)>,
    pub with_signature: Vec<(Address, [u8; 65])>,
    pub out: Option<PathBuf>,
    pub records: PathBuf,
}

/// The options as given: each name with its value, in order.
struct Options {
    command: &'static str,
    given: Vec<(&'static str, String)>,
}

/// Every option, and whether a value follows it.
const OPTIONS: [(&str, bool); 20] = [
    ("--rpc", true),
    ("--state", true),
    ("--safe", true),
    ("--member", true),
    ("--own-safe", true),
    ("--owner", true),
    ("--new-owner", true),
    ("--to", true),
    ("--value", true),
    ("--data", true),
    ("--sender", true),
    ("--from", true),
    ("--with", true),
    ("--with-signature", true),
    ("--out", true),
    ("--records", true),
    ("--threshold", true),
    ("--export", false),
    ("--replace", false),
    ("--yes", false),
];

const NO_WORDS: &str = "Recovery words are never given as arguments: the tool reads them from standard input.";

impl Options {
    fn read(command: &'static str, args: &[String]) -> Result<Options, String> {
        let mut given = Vec::new();
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            if !arg.starts_with("--") {
                return Err(format!("There is an argument that is not an option. {NO_WORDS} Run `winterlock-exit help` for the options."));
            }
            let (name, inline) = match arg.split_once('=') {
                Some((name, value)) => (name, Some(value.to_string())),
                None => (arg.as_str(), None),
            };
            let Some((name, takes)) = OPTIONS.iter().find(|(known, _)| *known == name).copied() else {
                let shown: String = name.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '-').take(24).collect();
                return Err(format!("There is no option {shown}. Run `winterlock-exit help` for the options."));
            };
            if name == "--own-safe" && !cfg!(feature = "local-chains") {
                return Err("There is no option --own-safe. Run `winterlock-exit help` for the options.".into());
            }
            let value = match (takes, inline) {
                (true, Some(value)) => value,
                (true, None) => args.next().filter(|v| !v.starts_with("--")).cloned().ok_or_else(|| format!("{name} needs a value after it."))?,
                (false, None) => String::new(),
                (false, Some(_)) => return Err(format!("{name} takes no value.")),
            };
            given.push((name, value));
        }
        Ok(Options { command, given })
    }

    /// Refuses an option that this command does not take, and one given twice that may come once.
    fn only(&self, allowed: &[&str]) -> Result<(), String> {
        for (n, (name, _)) in self.given.iter().enumerate() {
            if !allowed.contains(name) {
                return Err(format!("The command {} takes no {name}.", self.command));
            }
            let repeats = matches!(*name, "--with" | "--with-signature");
            if !repeats && self.given[..n].iter().any(|(before, _)| before == name) {
                return Err(format!("{name} is given twice."));
            }
        }
        Ok(())
    }

    fn get(&self, name: &str) -> Option<&str> {
        self.given.iter().find(|(given, _)| *given == name).map(|(_, value)| value.as_str())
    }

    fn all<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a str> {
        self.given.iter().filter(move |(given, _)| *given == name).map(|(_, value)| value.as_str())
    }

    fn has(&self, name: &str) -> bool {
        self.get(name).is_some()
    }

    fn need(&self, name: &str) -> Result<&str, String> {
        self.get(name).ok_or_else(|| format!("The command {} needs {name}.", self.command))
    }

    fn address(&self, name: &str) -> Result<Option<Address>, String> {
        self.get(name).map(|value| address(name, value)).transpose()
    }
}

/// An address: 0x and 40 hexadecimal digits. Written with capital and small letters, it must
/// carry its checksum, which catches a mistyped digit.
fn address(name: &str, value: &str) -> Result<Address, String> {
    let digits = value.strip_prefix("0x").filter(|digits| digits.len() == 40);
    digits.and_then(|_| hex::parse_address(value).ok()).ok_or_else(|| {
        format!("{name} takes an address: 0x and 40 hexadecimal digits. If it has capital letters, they must be the address's checksum.")
    })
}

fn bytes(name: &str, value: &str) -> Result<Vec<u8>, String> {
    value.strip_prefix("0x").and_then(|_| hex::decode(value)).ok_or_else(|| format!("{name} takes bytes: 0x and an even number of hexadecimal digits."))
}

/// `0xADDRESS:0xBYTES`, as `--export` prints a part.
fn pair(name: &str, value: &str) -> Result<(Address, Vec<u8>), String> {
    let (owner, data) = value.split_once(':').ok_or_else(|| format!("{name} takes an owner's address, a colon and the owner's part: 0x..:0x.."))?;
    Ok((address(name, owner)?, bytes(name, data)?))
}

pub fn parse(args: &[String]) -> Result<Command, String> {
    let Some((command, rest)) = args.split_first() else { return Ok(Command::Help) };
    let command: &'static str = match command.as_str() {
        "help" | "--help" | "-h" => return Ok(Command::Help),
        "version" | "--version" | "-V" => return Ok(Command::Version),
        "addresses" => "addresses",
        "read" => "read",
        "add-owner" => "add-owner",
        "remove-owner" => "remove-owner",
        "swap-owner" => "swap-owner",
        "pay" => "pay",
        "register" => "register",
        _ => return Err(format!("This is not a command of the tool. {NO_WORDS} Run `winterlock-exit help` for the commands.")),
    };
    let options = Options::read(command, rest)?;
    match command {
        "addresses" => {
            options.only(&[])?;
            Ok(Command::Addresses)
        }
        "read" => {
            options.only(&["--rpc", "--safe", "--member", "--out"])?;
            let (safe, member) = (options.address("--safe")?, options.address("--member")?);
            if safe.is_none() && member.is_none() {
                return Err("The command read needs --safe or --member: the Safe or the member to read.".into());
            }
            Ok(Command::Read { rpc: options.need("--rpc")?.into(), safe, member, out: options.need("--out")?.into() })
        }
        _ => Ok(Command::Act(Box::new(action(&options)?))),
    }
}

fn action(options: &Options) -> Result<Action, String> {
    const COMMON: [&str; 8] = ["--rpc", "--state", "--safe", "--member", "--own-safe", "--from", "--out", "--yes"];
    const SHARED: [&str; 6] = ["--records", "--sender", "--export", "--with", "--with-signature", "--threshold"];
    let mut allowed = COMMON.to_vec();
    allowed.push("--records");
    let task = match options.command {
        "register" => {
            allowed.push("--replace");
            options.only(&allowed)?;
            Task::Register { replace: options.has("--replace") }
        }
        command => {
            allowed.extend_from_slice(&SHARED[1..]);
            allowed.extend_from_slice(match command {
                "add-owner" | "remove-owner" => &["--owner"],
                "swap-owner" => &["--new-owner"],
                _ => &["--to", "--value", "--data"],
            });
            options.only(&allowed)?;
            Task::Safe(match command {
                "add-owner" => What::AddOwner { owner: address("--owner", options.need("--owner")?)? },
                "remove-owner" => What::RemoveOwner { owner: address("--owner", options.need("--owner")?)? },
                "swap-owner" => What::SwapOwner { new_owner: address("--new-owner", options.need("--new-owner")?)? },
                _ => What::Pay {
                    to: address("--to", options.need("--to")?)?,
                    value: Some(options.need("--value")?)
                        .filter(|v| !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit()))
                        .and_then(U256::from_dec_str)
                        .ok_or("--value takes the amount in wei, as a whole number in decimal digits. 1 ETH is 1000000000000000000 wei.")?,
                    data: options.get("--data").map(|data| bytes("--data", data)).transpose()?.unwrap_or_default(),
                },
            })
        }
    };
    let source = match (options.get("--rpc"), options.get("--state")) {
        (Some(url), None) => Source::Rpc(url.into()),
        (None, Some(file)) => Source::State(file.into()),
        (None, None) => {
            return Err(format!(
                "The command {} needs --rpc URL to read the network now, or --state FILE with the state that the read command wrote.",
                options.command
            ));
        }
        (Some(_), Some(_)) => return Err("Give --rpc or --state, not both.".into()),
    };
    let from = options.address("--from")?;
    let sender = options.address("--sender")?;
    if from.is_some() && matches!(source, Source::State(_)) {
        return Err("--from names the account for the test that --rpc makes. With --state nothing is tested.".into());
    }
    if let (Some(from), Some(sender)) = (from, sender)
        && from != sender
    {
        return Err("--sender is the owner that sends the transaction, so --from can't name another account.".into());
    }
    let with = options.all("--with").map(|value| pair("--with", value)).collect::<Result<Vec<_>, _>>()?;
    let mut with_signature = Vec::new();
    for value in options.all("--with-signature") {
        let (owner, signature) = pair("--with-signature", value)?;
        let signature: [u8; 65] = signature.try_into().map_err(|_| "--with-signature takes a signature of 65 bytes: r, s and v.")?;
        // 27 and 28: a signature of the SafeTx hash. 31 and 32: of the hash as a signed message.
        if !matches!(signature[64], 27 | 28 | 31 | 32) {
            return Err("--with-signature takes an ECDSA signature whose last byte is 27 or 28 (1b or 1c), or 31 or 32 for a signature made as a message.".into());
        }
        with_signature.push((owner, signature));
    }
    let threshold = match options.get("--threshold") {
        Some(value) => Some(
            Some(value)
                .filter(|v| !v.is_empty() && v.len() <= 9 && v.bytes().all(|b| b.is_ascii_digit()))
                .and_then(|v| v.parse::<u64>().ok())
                .filter(|n| *n > 0)
                .ok_or("--threshold takes the number of owners that must approve a transaction of the Safe now: a whole number from 1.")?,
        ),
        None => None,
    };
    let export = options.has("--export");
    if export && (sender.is_some() || !with.is_empty() || !with_signature.is_empty()) {
        return Err("--export prints only this member's part. It goes without --sender, --with and --with-signature.".into());
    }
    if export && options.has("--out") {
        return Err("--out writes a whole transaction, and --export prints one part of it. Take the part from standard output.".into());
    }
    Ok(Action {
        task,
        source,
        safe: options.address("--safe")?,
        member: options.address("--member")?,
        own_safe: options.address("--own-safe")?,
        sender,
        from,
        threshold,
        yes: options.has("--yes"),
        export,
        with,
        with_signature,
        out: options.get("--out").map(Into::into),
        records: options.get("--records").unwrap_or(RECORDS).into(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use winterlock_core::hex::h20;

    const A: &str = "0x00000000000000000000000000000000000000a1";
    const B: &str = "0x00000000000000000000000000000000000000b2";

    fn parsed(line: &str) -> Result<Command, String> {
        parse(&line.split_whitespace().map(String::from).collect::<Vec<_>>())
    }

    fn act(line: &str) -> Action {
        match parsed(line) {
            Ok(Command::Act(action)) => *action,
            other => panic!("{line}: {other:?}"),
        }
    }

    fn refused(line: &str) -> String {
        parsed(line).expect_err(line)
    }

    #[test]
    fn commands_without_options() {
        assert_eq!(parse(&[]), Ok(Command::Help));
        for help in ["help", "--help", "-h"] {
            assert_eq!(parsed(help), Ok(Command::Help));
        }
        assert_eq!(parsed("version"), Ok(Command::Version));
        assert_eq!(parsed("addresses"), Ok(Command::Addresses));
        assert!(refused("addresses --rpc http://x").contains("takes no --rpc"));
    }

    /// Words typed as arguments are refused, and no message repeats them.
    #[test]
    fn words_are_never_arguments() {
        for line in ["abandon abandon about", "addresses abandon abandon about", "pay --rpc http://x --to", "pay abandon --to x", "secretword"] {
            let refusal = refused(line);
            assert!(refusal.contains("standard input") || refusal.contains("needs a value"), "{refusal}");
            assert!(!refusal.contains("abandon") && !refusal.contains("about") && !refusal.contains("secretword"), "{refusal}");
        }
        // an unknown option is named, but not what follows an equals sign
        let unknown = refused("pay --words=abandon");
        assert!(unknown.contains("no option --words") && !unknown.contains("abandon"), "{unknown}");
        assert!(refused("pay --with abandon --rpc http://x --to 0x01 --value 1").len() < 200);
    }

    #[test]
    fn read() {
        let read = parsed(&format!("read --rpc http://x --safe {A} --out state.json")).unwrap();
        assert_eq!(
            read,
            Command::Read { rpc: "http://x".into(), safe: Some(h20("00000000000000000000000000000000000000a1")), member: None, out: "state.json".into() }
        );
        assert!(matches!(parsed(&format!("read --rpc=http://x --member={B} --safe={A} --out=s")), Ok(Command::Read { member: Some(_), safe: Some(_), .. })));
        assert!(refused("read --rpc http://x --out s").contains("--safe or --member"));
        assert!(refused(&format!("read --safe {A} --out s")).contains("needs --rpc"));
        assert!(refused(&format!("read --rpc http://x --safe {A}")).contains("needs --out"));
        assert!(refused(&format!("read --rpc http://x --safe {A} --out s --state f")).contains("takes no --state"));
    }

    #[test]
    fn owner_changes() {
        let add = act(&format!("add-owner --owner {A} --rpc http://x"));
        assert_eq!(add.task, Task::Safe(What::AddOwner { owner: h20("00000000000000000000000000000000000000a1") }));
        assert_eq!(add.source, Source::Rpc("http://x".into()));
        assert_eq!((add.safe, add.member, add.sender, add.from, add.export, add.out), (None, None, None, None, false, None));
        assert_eq!((add.threshold, add.yes), (None, false));
        assert_eq!(add.records, PathBuf::from("winterlock-exit-records"));
        let remove = act(&format!("remove-owner --owner {B} --state s.json --safe {A} --records /tmp/r --out tx.json"));
        assert_eq!(remove.task, Task::Safe(What::RemoveOwner { owner: h20("00000000000000000000000000000000000000b2") }));
        assert_eq!(remove.source, Source::State("s.json".into()));
        assert_eq!((remove.records, remove.out), (PathBuf::from("/tmp/r"), Some(PathBuf::from("tx.json"))));
        let swap = act(&format!("swap-owner --new-owner {B} --rpc http://x --member {A}"));
        assert_eq!(swap.task, Task::Safe(What::SwapOwner { new_owner: h20("00000000000000000000000000000000000000b2") }));
        assert_eq!(swap.member, Some(h20("00000000000000000000000000000000000000a1")));

        assert!(refused("add-owner --rpc http://x").contains("needs --owner"));
        assert!(refused(&format!("swap-owner --owner {A} --rpc http://x")).contains("takes no --owner"));
        assert!(refused(&format!("add-owner --owner {A}")).contains("needs --rpc URL"));
        assert!(refused(&format!("add-owner --owner {A} --rpc http://x --state s")).contains("not both"));
        assert!(refused(&format!("add-owner --owner {A} --owner {B} --rpc http://x")).contains("given twice"));
        assert!(refused(&format!("add-owner --owner {A} --rpc http://x --replace")).contains("takes no --replace"));
    }

    #[test]
    fn addresses_must_be_whole_and_carry_their_checksum() {
        let ok = |owner: &str| parsed(&format!("add-owner --owner {owner} --rpc http://x")).is_ok();
        assert!(ok("0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAed"));
        assert!(ok("0x5aaeb6053f3e94c9b9a09f33669435e7ef1beaed"));
        // one capital letter wrong, no 0x, too short, too long, not hexadecimal
        for bad in ["0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAeD", "5aaeb6053f3e94c9b9a09f33669435e7ef1beaed", "0x5aaeb6053f3e94c9b9a09f33669435e7ef1bea", "0x5aaeb6053f3e94c9b9a09f33669435e7ef1beaed00", "0xzaaeb6053f3e94c9b9a09f33669435e7ef1beaed"] {
            assert!(!ok(bad), "{bad}");
        }
    }

    #[test]
    fn pay() {
        let pay = act(&format!("pay --to {A} --value 1000000000000000000 --rpc http://x"));
        assert_eq!(pay.task, Task::Safe(What::Pay { to: h20("00000000000000000000000000000000000000a1"), value: U256::from_u128(10u128.pow(18)), data: vec![] }));
        let call = act(&format!("pay --to {A} --value 0 --data 0xa9059cbb01 --state s"));
        assert!(matches!(call.task, Task::Safe(What::Pay { ref data, .. }) if data == &[0xa9, 0x05, 0x9c, 0xbb, 0x01]));
        assert!(matches!(act(&format!("pay --to {A} --value 0 --data 0x --state s")).task, Task::Safe(What::Pay { ref data, .. }) if data.is_empty()));
        for bad in ["1.5", "0x10", "-1", "1e18", "", "１", "115792089237316195423570985008687907853269984665640564039457584007913129639936"] {
            assert!(refused(&format!("pay --to {A} --value={bad} --rpc http://x")).contains("in wei"), "{bad}");
        }
        for bad in ["a9", "0xa", "0xzz"] {
            assert!(refused(&format!("pay --to {A} --value 0 --data {bad} --rpc http://x")).contains("--data takes bytes"), "{bad}");
        }
        assert!(refused(&format!("pay --to {A} --rpc http://x")).contains("needs --value"));
        assert!(refused("pay --value 1 --rpc http://x").contains("needs --to"));
        // no option for a delegatecall or for a fee
        for option in ["--operation", "--delegatecall", "--gas-price", "--nonce"] {
            assert!(refused(&format!("pay --to {A} --value 0 --rpc http://x {option} 1")).contains("no option"), "{option}");
        }
    }

    #[test]
    fn register() {
        let own = act("register --rpc http://x");
        assert_eq!((own.task, own.safe), (Task::Register { replace: false }, None));
        let shared = act(&format!("register --state s --safe {A} --member {B} --replace"));
        assert_eq!(shared.task, Task::Register { replace: true });
        assert!(shared.safe.is_some() && shared.member.is_some());
        for option in ["--sender", "--with", "--with-signature", "--owner", "--to"] {
            assert!(refused(&format!("register --rpc http://x {option} {A}")).contains(&format!("takes no {option}")), "{option}");
        }
        assert!(refused("register --rpc http://x --export").contains("takes no --export"));
        assert!(refused("register --rpc http://x --replace=yes").contains("takes no value"));
    }

    #[test]
    fn parts_of_other_owners() {
        let signature = format!("0x{}1b", "5a".repeat(64));
        let line = format!("pay --to {A} --value 1 --rpc http://x --sender {B} --with {A}:0x0102 --with {B}:0x03 --with-signature {A}:{signature}");
        let action = act(&line);
        assert_eq!(action.sender, Some(h20("00000000000000000000000000000000000000b2")));
        assert_eq!(action.with, vec![(h20("00000000000000000000000000000000000000a1"), vec![1, 2]), (h20("00000000000000000000000000000000000000b2"), vec![3])]);
        assert_eq!(action.with_signature.len(), 1);
        assert_eq!(action.with_signature[0].1[64], 27);

        let with = |value: &str| refused(&format!("pay --to {A} --value 1 --rpc http://x --with {value}"));
        assert!(with(A).contains("a colon"));
        assert!(with(&format!("{A}:0102")).contains("takes bytes"));
        assert!(with("0x01:0x0102").contains("takes an address"));
        let signed = |value: &str| refused(&format!("pay --to {A} --value 1 --rpc http://x --with-signature {value}"));
        assert!(signed(&format!("{A}:0x{}", "5a".repeat(64))).contains("65 bytes"));
        // a last byte of 0 or 1 would be another kind of part: not an ECDSA signature
        for v in ["00", "01", "1d", "25"] {
            assert!(signed(&format!("{A}:0x{}{v}", "5a".repeat(64))).contains("last byte"), "{v}");
        }
        assert!(parsed(&format!("pay --to {A} --value 1 --rpc http://x --with-signature {A}:0x{}20", "5a".repeat(64))).is_ok());
    }

    #[test]
    fn export_and_from() {
        assert!(act(&format!("pay --to {A} --value 1 --rpc http://x --export")).export);
        assert!(refused(&format!("pay --to {A} --value 1 --rpc http://x --export --out f")).contains("Take the part from standard output"));
        for other in [format!("--sender {B}"), format!("--with {B}:0x01")] {
            assert!(refused(&format!("pay --to {A} --value 1 --rpc http://x --export {other}")).contains("only this member's part"));
        }
        assert_eq!(act(&format!("pay --to {A} --value 1 --rpc http://x --from {B}")).from, Some(h20("00000000000000000000000000000000000000b2")));
        assert!(refused(&format!("pay --to {A} --value 1 --state s --from {B}")).contains("nothing is tested"));
        assert!(refused(&format!("pay --to {A} --value 1 --rpc http://x --from {B} --sender {A}")).contains("can't name another account"));
        assert!(parsed(&format!("pay --to {A} --value 1 --rpc http://x --from {B} --sender {B}")).is_ok());
    }

    /// The threshold as the user knows it, and the answer to the question before signing.
    #[test]
    fn threshold_and_yes() {
        let stated = act(&format!("add-owner --owner {A} --rpc http://x --threshold 2 --yes"));
        assert_eq!((stated.threshold, stated.yes), (Some(2), true));
        assert_eq!(act(&format!("pay --to {A} --value 1 --state s --threshold=1")).threshold, Some(1));
        for bad in ["0", "-1", "two", "1.5", "", "0x2", "12345678901"] {
            assert!(refused(&format!("remove-owner --owner {A} --rpc http://x --threshold={bad}")).contains("a whole number from 1"), "{bad}");
        }
        // a registration is no transaction of a Safe: it has no threshold
        assert!(refused("register --rpc http://x --threshold 1").contains("takes no --threshold"));
        assert!(act("register --rpc http://x --yes").yes);
        assert!(refused("register --rpc http://x --yes=1").contains("takes no value"));
        assert!(refused("addresses --yes").contains("takes no --yes"));
    }

    /// The wallet's own Safe is given only to a build for the local check.
    #[test]
    fn own_safe_is_for_local_chains() {
        let line = format!("register --rpc http://x --own-safe {A}");
        if cfg!(feature = "local-chains") {
            assert_eq!(act(&line).own_safe, Some(h20("00000000000000000000000000000000000000a1")));
        } else {
            assert!(refused(&line).contains("no option --own-safe"));
        }
    }

    #[test]
    fn a_value_is_not_the_next_option() {
        assert!(refused("add-owner --owner --rpc http://x").contains("--owner needs a value"));
        assert!(refused("register --rpc").contains("--rpc needs a value"));
    }

    #[test]
    fn the_usage_names_every_command_and_option() {
        for name in ["addresses", "read", "add-owner", "remove-owner", "swap-owner", "pay", "register"] {
            assert!(USAGE.contains(&format!("\n  {name}")), "{name}");
        }
        for (name, _) in OPTIONS.iter().filter(|(name, _)| *name != "--own-safe") {
            assert!(USAGE.contains(name), "{name}");
        }
        assert!(!USAGE.contains("--own-safe"));
    }
}
