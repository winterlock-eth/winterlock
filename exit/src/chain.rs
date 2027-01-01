//! Reads from a network, through JSON-RPC. This program opens no connection itself: each set of
//! requests goes to one `curl` child process, and only when the user gave `--rpc`.
//!
//! An endpoint is not trusted with the terminal or with this computer's memory and time: its text
//! is printed only through `said`, and a set of requests has one deadline and limits of size.

use std::io::{Read, Write};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use serde_json::{Value, json};
use winterlock_core::hex;

use crate::abi::Address;

/// One JSON-RPC request: the method and its parameters.
pub type Request = (&'static str, Value);
/// Its result, or the endpoint's error for it: its words as `said` gives them.
pub type Answer = Result<Value, String>;

/// An endpoint that answers JSON-RPC requests, in the order they were asked.
pub trait Rpc {
    fn ask(&self, requests: &[Request]) -> Result<Vec<Answer>, String>;
}

/// Text that did not come from this tool, such as an endpoint's error message, made fit to print
/// and marked as someone else's words: printable ASCII only, anything else as a question mark, on
/// one line, at most 200 characters, between double quotes after the name of who said it. A run
/// of spaces and tabs is one space: many of them could push the text that follows to the start
/// of a row on the screen, under the tool's own lines. So the text can't clear the screen or pass
/// for a line of the tool's own.
pub fn said(who: &str, text: &str) -> String {
    const MOST: usize = 200;
    let mut clean = String::new();
    let mut cut = "";
    let mut blank = false;
    for c in text.chars() {
        let c = match c {
            ' ' | '\t' if blank => continue,
            ' ' | '\t' => ' ',
            '"' => '\'',
            c if c.is_ascii_graphic() => c,
            _ => '?',
        };
        if clean.len() == MOST {
            cut = " (cut here)";
            break;
        }
        blank = c == ' ';
        clean.push(c);
    }
    format!("{who} said: \"{clean}\"{cut}")
}

/// The limits of one set of requests.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// For all requests together. curl is stopped when it is over.
    pub deadline: Duration,
    /// The most bytes of one answer.
    pub answer: usize,
    /// The most bytes of all answers together.
    pub total: usize,
}

/// A block's header with the hashes of its transactions is the largest honest answer: tens of
/// kilobytes. The largest set is a member's 38 reads, a few hundred bytes each.
const LIMITS: Limits = Limits { deadline: Duration::from_secs(90), answer: 1 << 20, total: 4 << 20 };

/// The endpoint at a URL, asked through `curl`.
#[derive(Debug)]
pub struct Curl {
    url: String,
    /// Whether the URL names this computer. Then curl uses no proxy.
    local: bool,
    limits: Limits,
}

/// Whether the part of a URL after `http://` names this computer and nothing else: 127.0.0.1,
/// localhost or [::1], then a port or none, then the path.
fn this_computer(rest: &str) -> bool {
    let authority = rest.split(['/', '?', '#']).next().unwrap_or_default();
    let port = |port: &str| !port.is_empty() && port.len() <= 5 && port.bytes().all(|b| b.is_ascii_digit());
    if let Some(after) = authority.strip_prefix("[::1]") {
        return after.is_empty() || after.strip_prefix(':').is_some_and(port);
    }
    match authority.split_once(':') {
        Some((host, after)) => matches!(host, "127.0.0.1" | "localhost") && port(after),
        None => matches!(authority, "127.0.0.1" | "localhost"),
    }
}

impl Curl {
    /// https, or http to this computer only: what goes over http to another computer, anyone on
    /// the way can read and change. And no character that could end the URL's line in curl's
    /// configuration.
    pub fn new(url: &str) -> Result<Curl, String> {
        let lower = url.to_ascii_lowercase();
        if url.chars().any(|c| c.is_control() || c == ' ') || !(lower.starts_with("http://") || lower.starts_with("https://")) {
            return Err("--rpc takes the URL of a JSON-RPC endpoint, which starts with https://.".into());
        }
        let (plain, rest) = match lower.strip_prefix("http://") {
            Some(rest) => (true, rest),
            None => (false, lower.strip_prefix("https://").unwrap_or_default()),
        };
        let local = this_computer(rest);
        if plain && !local {
            return Err("--rpc takes an https:// URL. http:// is taken only for an endpoint on this computer (127.0.0.1, localhost or [::1]): \
                        on the way to another computer, anyone could read and change what is sent."
                .into());
        }
        Ok(Curl { url: url.into(), local, limits: LIMITS })
    }
}

/// A value between double quotes in a curl configuration: a backslash before each backslash and quote.
fn quoted(value: &str) -> String {
    format!("\"{}\"", value.replace('\\', "\\\\").replace('"', "\\\""))
}

/// curl's configuration for these requests: one POST each, over one connection, and no request
/// after one that failed. curl follows no redirect unless it is told to, and this does not tell
/// it. `local`: the endpoint is on this computer, and no proxy is used for it, whatever the
/// environment names: through a proxy the requests would leave this computer.
fn configuration(url: &str, local: bool, bodies: &[String], limits: &Limits) -> String {
    // fail-early counts for all requests. So does -q, which comes on the command line.
    let mut out = String::from("fail-early\n");
    let seconds = limits.deadline.as_secs().max(1);
    for (n, body) in bodies.iter().enumerate() {
        if n > 0 {
            out.push_str("next\n");
        }
        // globoff: the URL is one address, also with brackets or braces in it.
        out.push_str("silent\nshow-error\ngloboff\nproto = \"=http,https\"\n");
        out.push_str(&format!("connect-timeout = {}\nmax-time = {seconds}\nmax-filesize = {}\n", seconds.min(20), limits.answer));
        out.push_str("header = \"Content-Type: application/json\"\n");
        if local {
            out.push_str("noproxy = \"*\"\n");
        }
        out.push_str(&format!("url = {}\ndata = {}\n", quoted(url), quoted(body)));
    }
    out
}

/// What the endpoint sent back for `count` requests: one JSON object each, one after another,
/// none larger than `most` bytes.
fn answers(output: &[u8], count: usize, most: usize) -> Result<Vec<Answer>, String> {
    let mut out = Vec::new();
    let mut stream = serde_json::Deserializer::from_slice(output).into_iter::<Value>();
    let mut before = 0;
    while let Some(reply) = stream.next() {
        let reply = reply.map_err(|_| not_json(output))?;
        let size = stream.byte_offset() - before;
        before = stream.byte_offset();
        if size > most {
            return Err(too_large(&format!("one answer has more than {most} bytes")));
        }
        if reply["id"] != json!(out.len()) {
            return Err(not_json(output));
        }
        out.push(match (reply.get("result"), reply.get("error")) {
            (Some(result), None) => Ok(result.clone()),
            (_, Some(error)) => Err(refusal(error)),
            _ => return Err(not_json(output)),
        });
    }
    if out.len() != count {
        return Err(not_json(output));
    }
    Ok(out)
}

fn too_large(what: &str) -> String {
    format!("The endpoint sent more than this tool reads: {what}. The tool stopped reading.")
}

fn not_json(output: &[u8]) -> String {
    format!("The endpoint did not answer each request with JSON-RPC. {}", said("The endpoint", &String::from_utf8_lossy(&output[..output.len().min(800)])))
}

/// A JSON-RPC error as the endpoint's words: its message, and the text of a revert where the
/// data holds one.
pub fn refusal(error: &Value) -> String {
    let message = error["message"].as_str().unwrap_or("an error without a message");
    let reason = error["data"].as_str().and_then(hex::decode).and_then(|data| revert_text(&data));
    match reason {
        Some(reason) if !message.contains(&reason) => said("The endpoint", &format!("{message}: {reason}")),
        _ => said("The endpoint", message),
    }
}

/// The text of a revert with `Error(string)`.
fn revert_text(data: &[u8]) -> Option<String> {
    let words = data.strip_prefix(&[0x08, 0xc3, 0x79, 0xa0])?;
    let length = usize::try_from(u64::from_be_bytes(words.get(56..64)?.try_into().ok()?)).ok()?;
    let text = words.get(64..64usize.checked_add(length)?)?;
    (text.len() <= 200 && text.iter().all(|b| b.is_ascii_graphic() || *b == b' ')).then(|| String::from_utf8_lossy(text).into_owned())
}

/// Reads `from` to its end, or to one byte more than `most`: then it stops, and closing the pipe
/// stops the program that writes to it.
fn capped(mut from: impl Read, most: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut chunk = [0u8; 16 * 1024];
    while out.len() <= most {
        match from.read(&mut chunk) {
            Ok(0) | Err(_) => break,
            Ok(n) => out.extend_from_slice(&chunk[..n.min(most + 1 - out.len())]),
        }
    }
    out
}

impl Rpc for Curl {
    fn ask(&self, requests: &[Request]) -> Result<Vec<Answer>, String> {
        self.ask_in(requests, &[])
    }
}

impl Curl {
    /// Asks with these variables added to curl's environment. The tool adds none: a test does.
    fn ask_in(&self, requests: &[Request], environment: &[(&str, &str)]) -> Result<Vec<Answer>, String> {
        let limits = self.limits;
        let bodies: Vec<String> = requests
            .iter()
            .enumerate()
            .map(|(id, (method, params))| json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }).to_string())
            .collect();
        let failed = |why: &str| format!("Asking the endpoint failed. {why}");
        // -q first: only this configuration, not a .curlrc of the user.
        let mut child = Command::new("curl")
            .args(["-q", "--config", "-"])
            .envs(environment.iter().copied())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("--rpc needs the program curl, which could not be started: {e}"))?;
        let (mut stdin, stdout, stderr) = (child.stdin.take().expect("piped"), child.stdout.take().expect("piped"), child.stderr.take().expect("piped"));
        // Both pipes are read while curl runs, so it never waits for this program to read.
        let answers_read = thread::spawn(move || capped(stdout, limits.total));
        let errors_read = thread::spawn(move || capped(stderr, 4_000));
        // curl reads all of its configuration before it sends anything.
        let written = stdin.write_all(configuration(&self.url, self.local, &bodies, &limits).as_bytes());
        drop(stdin);
        // One deadline for all requests together: curl's own limit is for each of them.
        let started = Instant::now();
        let status = loop {
            match child.try_wait() {
                Ok(Some(status)) => break Some(status),
                Ok(None) if started.elapsed() < limits.deadline + Duration::from_secs(1) => thread::sleep(Duration::from_millis(5)),
                _ => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
            }
        };
        let output = answers_read.join().unwrap_or_default();
        let errors = errors_read.join().unwrap_or_default();
        if output.len() > limits.total {
            return Err(too_large(&format!("the answers have more than {} bytes together", limits.total)));
        }
        let Some(status) = status else {
            return Err(failed(&format!("It did not answer all requests within {} seconds, and the tool stopped waiting.", limits.deadline.as_secs())));
        };
        if !status.success() || written.is_err() {
            return Err(failed(&said("curl", String::from_utf8_lossy(&errors).trim())));
        }
        answers(&output, requests.len(), limits.answer)
    }
}

fn hex_of(value: &Value) -> Result<Vec<u8>, String> {
    value.as_str().filter(|s| s.starts_with("0x")).and_then(hex::decode).ok_or_else(|| "The endpoint's answer is not hexadecimal.".into())
}

/// A quantity: "0x" and hexadecimal digits without leading zeros, below 2^64.
fn quantity(value: &Value) -> Result<u64, String> {
    value
        .as_str()
        .and_then(|s| s.strip_prefix("0x"))
        .filter(|digits| !digits.is_empty() && digits.len() <= 16)
        .and_then(|digits| u64::from_str_radix(digits, 16).ok())
        .ok_or_else(|| "The endpoint's answer is not a number.".into())
}

fn block_tag(block: Option<u64>) -> Value {
    block.map_or(json!("latest"), |n| json!(format!("{n:#x}")))
}

/// The network's chain id, and the number and time of its latest block.
pub fn latest(rpc: &dyn Rpc) -> Result<(u64, u64, u64), String> {
    let answers = rpc.ask(&[("eth_chainId", json!([])), ("eth_getBlockByNumber", json!(["latest", false]))])?;
    let [chain, block] = answers.as_slice() else { unreachable!("two requests") };
    let block = block.as_ref().map_err(Clone::clone)?;
    Ok((quantity(chain.as_ref().map_err(Clone::clone)?)?, quantity(&block["number"])?, quantity(&block["timestamp"])?))
}

/// The answer of each call at `block`, or why the call failed there.
pub fn calls(rpc: &dyn Rpc, block: u64, calls: &[(Address, Vec<u8>)]) -> Result<Vec<Result<Vec<u8>, String>>, String> {
    let requests: Vec<Request> = calls
        .iter()
        .map(|(to, data)| ("eth_call", json!([{ "to": hex::encode0x(to), "data": hex::encode0x(data) }, block_tag(Some(block))])))
        .collect();
    let answers = rpc.ask(&requests)?.into_iter();
    answers.map(|answer| answer.map_or_else(|why| Ok(Err(why)), |value| hex_of(&value).map(Ok))).collect()
}

/// The code of each address at `block`.
pub fn codes(rpc: &dyn Rpc, block: u64, addresses: &[Address]) -> Result<Vec<Vec<u8>>, String> {
    let requests: Vec<Request> =
        addresses.iter().map(|a| ("eth_getCode", json!([hex::encode0x(a), block_tag(Some(block))]))).collect();
    rpc.ask(&requests)?.into_iter().map(|answer| hex_of(&answer?)).collect()
}

/// What a transaction would do on the latest block, sent from `from` or from the account that the
/// endpoint takes when none is named: the call's answer and the gas it is estimated to take, or
/// why it would fail.
pub fn simulate(rpc: &dyn Rpc, from: Option<&Address>, to: &Address, data: &[u8]) -> Result<Result<(Vec<u8>, u64), String>, String> {
    let mut call = json!({ "to": hex::encode0x(to), "data": hex::encode0x(data) });
    if let Some(from) = from {
        call["from"] = json!(hex::encode0x(from));
    }
    let answers = rpc.ask(&[("eth_call", json!([call, "latest"])), ("eth_estimateGas", json!([call]))])?;
    let [answer, gas] = answers.as_slice() else { unreachable!("two requests") };
    Ok(match (answer, gas) {
        (Ok(answer), Ok(gas)) => Ok((hex_of(answer)?, quantity(gas)?)),
        (Err(why), _) | (_, Err(why)) => Err(why.clone()),
    })
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::net::{TcpListener, TcpStream};
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// An endpoint that answers from a function, and keeps what it was asked. The function gives
    /// a result, or the message of the endpoint's error as the endpoint would send it.
    pub struct Fake<F: Fn(&str, &Value) -> Answer> {
        pub answer: F,
        pub asked: RefCell<Vec<(String, Value)>>,
    }

    impl<F: Fn(&str, &Value) -> Answer> Fake<F> {
        pub fn new(answer: F) -> Self {
            Fake { answer, asked: RefCell::new(Vec::new()) }
        }
    }

    impl<F: Fn(&str, &Value) -> Answer> Rpc for Fake<F> {
        fn ask(&self, requests: &[Request]) -> Result<Vec<Answer>, String> {
            Ok(requests
                .iter()
                .map(|(method, params)| {
                    self.asked.borrow_mut().push((method.to_string(), params.clone()));
                    // an error's message goes the way that `answers` takes it
                    (self.answer)(method, params).map_err(|message| refusal(&json!({ "message": message })))
                })
                .collect())
        }
    }

    /// What the endpoint of `serve` does with a request.
    pub enum Reply {
        Result(Value),
        /// A JSON-RPC error with this message.
        Error(String),
        /// These bytes as the body, whatever they are.
        Raw(Vec<u8>),
        /// No answer.
        Hang,
        /// The connection is closed without an answer.
        Close,
        /// A redirect to this URL.
        Redirect(String),
    }

    /// An endpoint on this computer for the real `curl`: a thread that answers each request from
    /// a function, one connection at a time. It ends with the test process.
    pub struct Server {
        pub url: String,
        /// How many requests came.
        pub requests: Arc<AtomicUsize>,
    }

    impl Server {
        pub fn curl(&self, limits: Limits) -> Curl {
            Curl { limits, ..Curl::new(&self.url).unwrap() }
        }
    }

    /// One request's body from a connection, or nothing at its end.
    fn request(stream: &mut TcpStream) -> Option<Vec<u8>> {
        let mut head = Vec::new();
        let mut byte = [0u8];
        while !head.ends_with(b"\r\n\r\n") {
            if stream.read(&mut byte).ok()? == 0 {
                return None;
            }
            head.push(byte[0]);
        }
        let head = String::from_utf8_lossy(&head).to_ascii_lowercase();
        let length: usize = head.lines().find_map(|line| line.strip_prefix("content-length:"))?.trim().parse().ok()?;
        let mut body = vec![0; length];
        stream.read_exact(&mut body).ok()?;
        Some(body)
    }

    pub fn serve(reply: impl Fn(&str, &Value) -> Reply + Send + 'static) -> Server {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let requests = Arc::new(AtomicUsize::new(0));
        let seen = requests.clone();
        thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { continue };
                while let Some(body) = request(&mut stream) {
                    seen.fetch_add(1, Ordering::SeqCst);
                    let asked: Value = serde_json::from_slice(&body).unwrap();
                    let mut status = "200 OK".to_string();
                    let body = match reply(asked["method"].as_str().unwrap(), &asked["params"]) {
                        Reply::Result(result) => json!({ "jsonrpc": "2.0", "id": asked["id"], "result": result }).to_string().into_bytes(),
                        Reply::Error(message) => json!({ "jsonrpc": "2.0", "id": asked["id"], "error": { "code": 3, "message": message } }).to_string().into_bytes(),
                        Reply::Raw(bytes) => bytes,
                        Reply::Hang => {
                            thread::sleep(Duration::from_secs(20));
                            break;
                        }
                        Reply::Close => break,
                        Reply::Redirect(to) => {
                            status = format!("307 Temporary Redirect\r\nLocation: {to}");
                            Vec::new()
                        }
                    };
                    let head = format!("HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n", body.len());
                    if stream.write_all(head.as_bytes()).and_then(|()| stream.write_all(&body)).is_err() {
                        break;
                    }
                }
            }
        });
        Server { url, requests }
    }

    const TEST_LIMITS: Limits = Limits { deadline: Duration::from_secs(20), answer: 1 << 20, total: 4 << 20 };

    /// https, and http only to this computer.
    #[test]
    fn only_https_and_http_to_this_computer() {
        for good in ["https://rpc.example/v1/key", "HTTPS://rpc.example", "http://127.0.0.1:8545", "http://localhost", "http://localhost:8545/path?x=1", "http://[::1]:8545/", "http://[::1]"] {
            assert!(Curl::new(good).is_ok(), "{good}");
        }
        for bad in ["", "rpc.example", "file:///etc/passwd", "-K /tmp/x", "https://a b", "https://a\nurl = \"x\"", "ftp://x"] {
            assert!(Curl::new(bad).unwrap_err().contains("starts with https://"), "{bad:?}");
        }
        for other in [
            "http://rpc.example",
            "http://rpc.example:8545/",
            "http://127.0.0.1.example.org/",
            "http://localhost.example.org",
            "http://localhost@example.org/",
            "http://127.0.0.1:80@example.org/",
            "http://127.0.0.1\\@example.org/",
            "http://127.0.0.2",
            "http://[::2]:8545",
            "http://[::1]example.org",
            "http://127.0.0.1:port",
            "http://",
        ] {
            assert!(Curl::new(other).unwrap_err().contains("only for an endpoint on this computer"), "{other}");
        }
    }

    #[test]
    fn a_configuration_keeps_each_value_in_its_quotes() {
        let text = configuration("http://h/?a=\"b\\", false, &[r#"{"method":"eth_chainId"}"#.into(), "{}".into()], &LIMITS);
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.iter().filter(|l| **l == "next").count(), 1);
        assert!(lines.contains(&r#"url = "http://h/?a=\"b\\""#));
        assert!(lines.contains(&r#"data = "{\"method\":\"eth_chainId\"}""#));
        assert_eq!(lines.iter().filter(|l| l.starts_with("proto = ")).count(), 2);
        assert_eq!(lines.iter().filter(|l| **l == "globoff").count(), 2);
        // no request after one that failed, and each with its limits of time and size
        assert_eq!(lines[0], "fail-early");
        for limit in ["connect-timeout = 20", "max-time = 90", "max-filesize = 1048576"] {
            assert_eq!(lines.iter().filter(|l| **l == limit).count(), 2, "{limit}");
        }
        // nothing tells curl to follow a redirect, and for another computer nothing about a proxy
        let names: Vec<&str> = lines.iter().map(|l| l.split([' ', '=']).next().unwrap()).collect();
        for name in ["location", "location-trusted", "max-redirs", "proxy", "noproxy", "insecure"] {
            assert!(!names.contains(&name), "{name}");
        }
        // for an endpoint on this computer: no proxy, said for each request
        let local = configuration("http://127.0.0.1:8545", true, &["{}".into(), "{}".into(), "{}".into()], &LIMITS);
        assert_eq!(local.lines().filter(|l| *l == "noproxy = \"*\"").count(), 3);
        assert!(!local.lines().any(|l| l.starts_with("location")));
    }

    /// Which endpoints are on this computer, whatever the scheme.
    #[test]
    fn an_endpoint_on_this_computer_is_known() {
        for (url, local) in [
            ("http://127.0.0.1:8545", true),
            ("http://localhost", true),
            ("http://[::1]:8545/x", true),
            ("https://localhost:8545", true),
            ("HTTPS://LOCALHOST/", true),
            ("https://rpc.example/v1/key", false),
            ("https://127.0.0.1.example.org", false),
            ("https://localhost@example.org/", false),
        ] {
            assert_eq!(Curl::new(url).unwrap().local, local, "{url}");
        }
    }

    #[test]
    fn answers_come_in_the_order_of_the_requests() {
        let output = br#"{"jsonrpc":"2.0","id":0,"result":"0xaa36a7"}
            {"jsonrpc":"2.0","id":1,"error":{"code":3,"message":"execution reverted","data":"0x08c379a0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000054753303133000000000000000000000000000000000000000000000000000000"}}"#;
        let read = answers(output, 2, 1 << 20).unwrap();
        assert_eq!(read[0], Ok(json!("0xaa36a7")));
        assert_eq!(read[1], Err("The endpoint said: \"execution reverted: GS013\"".into()));
        // one answer too few, another order, and no JSON at all
        assert!(answers(output, 3, 1 << 20).is_err());
        assert!(answers(br#"{"id":1,"result":"0x"}{"id":0,"result":"0x"}"#, 2, 1 << 20).is_err());
        assert!(answers(b"<html>busy</html>", 1, 1 << 20).unwrap_err().contains("The endpoint said: \"<html>busy</html>\""));
        assert!(answers(br#"{"id":0}"#, 1, 1 << 20).is_err());
        // an answer of more bytes than one may have
        let large = format!(r#"{{"id":0,"result":"0x{}"}}{{"id":1,"result":"0x"}}"#, "00".repeat(600));
        assert!(answers(large.as_bytes(), 2, 2_000).is_ok());
        assert!(answers(large.as_bytes(), 2, 1_000).unwrap_err().contains("one answer has more than 1000 bytes"));
    }

    /// An endpoint's text can't move the cursor, clear the screen, take several lines or close
    /// its own quotation.
    #[test]
    fn an_endpoints_words_are_plain_and_marked() {
        assert_eq!(said("The endpoint", "execution reverted"), "The endpoint said: \"execution reverted\"");
        let forged = "x\u{1b}[2J\u{1b}[H\r\nTest:         It would pass on the latest block.\n  to: 0x01 \"quoted\" \u{202e}\u{7f}\u{0}\u{e9}";
        let shown = said("The endpoint", forged);
        // no run of blanks is left that could set "Test:" and what follows apart as the tool sets them
        assert_eq!(shown, "The endpoint said: \"x?[2J?[H??Test: It would pass on the latest block.? to: 0x01 'quoted' ????\"");
        assert!(!shown.contains("  "));
        // spaces and tabs in any mix are one space, at the start and the end too
        assert_eq!(said("The endpoint", " \t  a \t\t b\t"), "The endpoint said: \" a b \"");
        // 300 spaces can't fill a row of the screen, and they do not count towards the cut
        let wide = format!("failed{}Test:{}It would pass", " ".repeat(300), " ".repeat(9));
        assert_eq!(said("The endpoint", &wide), "The endpoint said: \"failed Test: It would pass\"");
        assert!(shown.chars().all(|c| c == ' ' || c.is_ascii_graphic()));
        assert_eq!(shown.matches('"').count(), 2);
        let long = said("curl", &"a".repeat(500));
        assert_eq!(long, format!("curl said: \"{}\" (cut here)", "a".repeat(200)));
        assert!(!said("curl", &"a".repeat(200)).contains("cut"));
        // the message and the text of a revert of a JSON-RPC error
        let error = json!({ "message": "bad\u{1b}]0;title\u{7}", "data": "0x" });
        assert_eq!(refusal(&error), "The endpoint said: \"bad?]0;title?\"");
        assert_eq!(refusal(&json!({ "code": 3 })), "The endpoint said: \"an error without a message\"");
        assert!(not_json("\u{1b}[2J<html>".repeat(300).as_bytes()).contains("(cut here)"));
    }

    /// The real curl against an endpoint on this computer: answers in order, and an error's
    /// message with terminal codes in it comes back plain.
    #[test]
    fn curl_asks_and_reads() {
        let server = serve(|method, params| match method {
            "eth_chainId" => Reply::Result(json!("0xaa36a7")),
            "eth_call" if params[0]["data"] == "0x01" => Reply::Error("reverted \u{1b}[2J\u{1b}[1;1H\nTest: It would pass".into()),
            _ => Reply::Result(json!("0x1234")),
        });
        let rpc = server.curl(TEST_LIMITS);
        let read = rpc.ask(&[("eth_chainId", json!([])), ("eth_call", json!([{ "data": "0x01" }])), ("eth_call", json!([{ "data": "0x02" }]))]).unwrap();
        assert_eq!(read[0], Ok(json!("0xaa36a7")));
        assert_eq!(read[1], Err("The endpoint said: \"reverted ?[2J?[1;1H?Test: It would pass\"".into()));
        assert_eq!(read[2], Ok(json!("0x1234")));
        assert_eq!(server.requests.load(Ordering::SeqCst), 3);
    }

    /// A proxy that the environment names is not used for an endpoint on this computer: the
    /// requests would leave the computer through it. The real curl, with an endpoint and a
    /// second one that plays the proxy.
    #[test]
    fn an_endpoint_on_this_computer_is_asked_without_a_proxy() {
        let endpoint = serve(|_, _| Reply::Result(json!("0x1")));
        let proxy = serve(|_, _| Reply::Result(json!("0xbad")));
        let named = [("http_proxy", proxy.url.as_str()), ("ALL_PROXY", proxy.url.as_str()), ("all_proxy", proxy.url.as_str()), ("no_proxy", ""), ("NO_PROXY", "")];
        let rpc = endpoint.curl(TEST_LIMITS);
        assert!(rpc.local);
        assert_eq!(rpc.ask_in(&[("eth_chainId", json!([])), ("eth_blockNumber", json!([]))], &named).unwrap(), vec![Ok(json!("0x1")), Ok(json!("0x1"))]);
        assert_eq!((endpoint.requests.load(Ordering::SeqCst), proxy.requests.load(Ordering::SeqCst)), (2, 0));
        // The same environment does send curl to the proxy where the configuration does not
        // say otherwise: the check above is not empty.
        let other = Curl { local: false, ..endpoint.curl(TEST_LIMITS) };
        assert_eq!(other.ask_in(&[("eth_chainId", json!([]))], &named).unwrap(), vec![Ok(json!("0xbad"))]);
        assert_eq!((endpoint.requests.load(Ordering::SeqCst), proxy.requests.load(Ordering::SeqCst)), (2, 1));
    }

    /// An endpoint that answers with a redirect: curl does not go where it points.
    #[test]
    fn curl_follows_no_redirect() {
        let elsewhere = serve(|_, _| Reply::Result(json!("0x1")));
        let to = elsewhere.url.clone();
        let endpoint = serve(move |_, _| Reply::Redirect(to.clone()));
        let refused = endpoint.curl(TEST_LIMITS).ask(&[("eth_chainId", json!([]))]).unwrap_err();
        assert_eq!(refused, "The endpoint did not answer each request with JSON-RPC. The endpoint said: \"\"");
        assert_eq!((endpoint.requests.load(Ordering::SeqCst), elsewhere.requests.load(Ordering::SeqCst)), (1, 0));
    }

    /// An endpoint that does not answer: the tool stops waiting at the deadline of the whole set.
    #[test]
    fn curl_stops_at_the_deadline() {
        let server = serve(|method, _| if method == "eth_chainId" { Reply::Result(json!("0x1")) } else { Reply::Hang });
        let rpc = server.curl(Limits { deadline: Duration::from_secs(2), ..TEST_LIMITS });
        let started = Instant::now();
        let stopped = rpc.ask(&[("eth_chainId", json!([])), ("eth_call", json!([])), ("eth_call", json!([]))]).unwrap_err();
        assert!(stopped.starts_with("Asking the endpoint failed."), "{stopped}");
        assert!(started.elapsed() < Duration::from_secs(6), "{:?}", started.elapsed());
        // the request after the one that got no answer was not sent
        assert_eq!(server.requests.load(Ordering::SeqCst), 2);
    }

    /// No request is sent after one that failed.
    #[test]
    fn curl_stops_at_the_first_failed_request() {
        let server = serve(|_, _| Reply::Close);
        let rpc = server.curl(TEST_LIMITS);
        let failed = rpc.ask(&[("eth_chainId", json!([])), ("eth_call", json!([])), ("eth_call", json!([]))]).unwrap_err();
        assert!(failed.starts_with("Asking the endpoint failed. curl said: \"curl: ("), "{failed}");
        assert_eq!(server.requests.load(Ordering::SeqCst), 1);
    }

    /// Answers that are too large, one alone or all together, are not read to their end.
    #[test]
    fn curl_reads_no_more_than_the_limits() {
        let large = |id: u64, bytes: usize| Reply::Raw(format!(r#"{{"jsonrpc":"2.0","id":{id},"result":"0x{}"}}"#, "00".repeat(bytes)).into_bytes());
        // one answer of 300,000 bytes where one may have 100,000: curl refuses it
        let server = serve(move |_, _| large(0, 150_000));
        // (the answer says how long it is, so every curl stops before it reads the body)
        let one = server.curl(Limits { answer: 100_000, ..TEST_LIMITS }).ask(&[("eth_call", json!([]))]).unwrap_err();
        assert_eq!(one, "Asking the endpoint failed. curl said: \"curl: (63) Maximum file size exceeded\"");
        // four answers of 60,000 bytes where all together may have 150,000
        let count = Arc::new(AtomicUsize::new(0));
        let next = count.clone();
        let server = serve(move |_, _| large(next.fetch_add(1, Ordering::SeqCst) as u64, 30_000));
        let requests: Vec<Request> = (0..4).map(|_| ("eth_call", json!([]))).collect();
        let all = server.curl(Limits { total: 150_000, ..TEST_LIMITS }).ask(&requests).unwrap_err();
        assert_eq!(all, "The endpoint sent more than this tool reads: the answers have more than 150000 bytes together. The tool stopped reading.");
        // within the limits the same answers are read
        let next = Arc::new(AtomicUsize::new(0));
        let server = serve(move |_, _| large(next.fetch_add(1, Ordering::SeqCst) as u64, 30_000));
        assert_eq!(server.curl(TEST_LIMITS).ask(&requests).unwrap().len(), 4);
    }

    #[test]
    fn a_pipe_is_read_to_its_limit_and_no_further() {
        assert_eq!(capped(&[7u8; 100][..], 100).len(), 100);
        assert_eq!(capped(&[7u8; 101][..], 100).len(), 101);
        assert_eq!(capped(&[7u8; 100_000][..], 100).len(), 101);
        assert!(capped(&[][..], 100).is_empty());
    }

    #[test]
    fn quantities() {
        assert_eq!(quantity(&json!("0x0")).unwrap(), 0);
        assert_eq!(quantity(&json!("0xffffffffffffffff")).unwrap(), u64::MAX);
        for bad in [json!("0x"), json!("12"), json!(12), json!("0x10000000000000000"), json!("0xzz")] {
            assert!(quantity(&bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn latest_block_and_calls() {
        let rpc = Fake::new(|method, params| match method {
            "eth_chainId" => Ok(json!("0x14a34")),
            "eth_getBlockByNumber" => Ok(json!({ "number": "0x10", "timestamp": "0x6553f100" })),
            "eth_call" if params[0]["data"] == "0x01" => Err("execution reverted".into()),
            "eth_call" => Ok(json!("0x1234")),
            _ => Ok(json!("0x363d")),
        });
        assert_eq!(latest(&rpc).unwrap(), (84_532, 16, 0x6553f100));
        let read = calls(&rpc, 16, &[([1; 20], vec![0]), ([2; 20], vec![1])]).unwrap();
        assert_eq!(read, vec![Ok(vec![0x12, 0x34]), Err("The endpoint said: \"execution reverted\"".into())]);
        assert_eq!(codes(&rpc, 16, &[[1; 20]]).unwrap(), vec![vec![0x36, 0x3d]]);
        // every read names the block
        let asked = rpc.asked.borrow();
        assert!(asked.iter().filter(|(m, _)| m == "eth_call" || m == "eth_getCode").all(|(_, p)| p[1] == "0x10"));
    }

    #[test]
    fn a_simulation_passes_or_says_why_not() {
        let passes = Fake::new(|method, _| Ok(if method == "eth_call" { json!("0x01") } else { json!("0x5208") }));
        assert_eq!(simulate(&passes, Some(&[1; 20]), &[2; 20], &[3]).unwrap(), Ok((vec![1], 21_000)));
        assert_eq!(passes.asked.borrow()[0].1[0]["from"], "0x0101010101010101010101010101010101010101");
        assert_eq!(simulate(&passes, None, &[2; 20], &[3]).unwrap(), Ok((vec![1], 21_000)));
        assert!(passes.asked.borrow()[2].1[0].get("from").is_none());
        let fails = Fake::new(|_, _| Err("execution reverted: GS026".into()));
        assert_eq!(simulate(&fails, Some(&[1; 20]), &[2; 20], &[3]).unwrap(), Err("The endpoint said: \"execution reverted: GS026\"".into()));
        // an answer that is no number is not a verdict: the test could not be done
        let odd = Fake::new(|method, _| Ok(if method == "eth_call" { json!("0x01") } else { json!("a lot") }));
        assert!(simulate(&odd, None, &[2; 20], &[3]).is_err());
    }
}
