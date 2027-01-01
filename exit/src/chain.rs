//! Reads from a network, through JSON-RPC. This program opens no connection itself: each set of
//! requests goes to one `curl` child process, and only when the user gave `--rpc`.

use std::io::Write;
use std::process::{Command, Stdio};

use serde_json::{Value, json};
use winterlock_core::hex;

use crate::abi::Address;

/// One JSON-RPC request: the method and its parameters.
pub type Request = (&'static str, Value);
/// Its result, or the endpoint's error for it as a sentence.
pub type Answer = Result<Value, String>;

/// An endpoint that answers JSON-RPC requests, in the order they were asked.
pub trait Rpc {
    fn ask(&self, requests: &[Request]) -> Result<Vec<Answer>, String>;
}

/// The endpoint at a URL, asked through `curl`.
pub struct Curl {
    url: String,
}

impl Curl {
    /// Only http and https, and no character that could end the URL's line in curl's configuration.
    pub fn new(url: &str) -> Result<Curl, String> {
        let lower = url.to_ascii_lowercase();
        if !(lower.starts_with("http://") || lower.starts_with("https://")) || url.chars().any(|c| c.is_control() || c == ' ') {
            return Err("--rpc takes the URL of a JSON-RPC endpoint, which starts with http:// or https://.".into());
        }
        Ok(Curl { url: url.into() })
    }
}

/// A value between double quotes in a curl configuration: a backslash before each backslash and quote.
fn quoted(value: &str) -> String {
    format!("\"{}\"", value.replace('\\', "\\\\").replace('"', "\\\""))
}

/// curl's configuration for these requests: one POST each, over one connection.
fn configuration(url: &str, bodies: &[String]) -> String {
    let mut out = String::new();
    for (n, body) in bodies.iter().enumerate() {
        if n > 0 {
            out.push_str("next\n");
        }
        // globoff: the URL is one address, also with brackets or braces in it.
        out.push_str("silent\nshow-error\ngloboff\nmax-time = 60\nproto = \"=http,https\"\n");
        out.push_str("header = \"Content-Type: application/json\"\n");
        out.push_str(&format!("url = {}\ndata = {}\n", quoted(url), quoted(body)));
    }
    out
}

/// What the endpoint sent back for `count` requests: one JSON object each, one after another.
fn answers(output: &[u8], count: usize) -> Result<Vec<Answer>, String> {
    let mut out = Vec::new();
    for (n, reply) in serde_json::Deserializer::from_slice(output).into_iter::<Value>().enumerate() {
        let reply = reply.map_err(|_| not_json(output))?;
        if reply["id"] != json!(n) {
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

fn not_json(output: &[u8]) -> String {
    let shown: String = String::from_utf8_lossy(output).chars().filter(|c| !c.is_control()).take(200).collect();
    format!("The endpoint did not answer each request with JSON-RPC. It sent: {shown}")
}

/// A JSON-RPC error as one line: its message, and the text of a revert where the data holds one.
fn refusal(error: &Value) -> String {
    let message = error["message"].as_str().unwrap_or("an error without a message");
    let reason = error["data"].as_str().and_then(hex::decode).and_then(|data| revert_text(&data));
    match reason {
        Some(reason) if !message.contains(&reason) => format!("{message}: {reason}"),
        _ => message.into(),
    }
}

/// The text of a revert with `Error(string)`.
fn revert_text(data: &[u8]) -> Option<String> {
    let words = data.strip_prefix(&[0x08, 0xc3, 0x79, 0xa0])?;
    let length = usize::try_from(u64::from_be_bytes(words.get(56..64)?.try_into().ok()?)).ok()?;
    let text = words.get(64..64usize.checked_add(length)?)?;
    (text.len() <= 200 && text.iter().all(|b| b.is_ascii_graphic() || *b == b' ')).then(|| String::from_utf8_lossy(text).into_owned())
}

impl Rpc for Curl {
    fn ask(&self, requests: &[Request]) -> Result<Vec<Answer>, String> {
        let bodies: Vec<String> = requests
            .iter()
            .enumerate()
            .map(|(id, (method, params))| json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }).to_string())
            .collect();
        let failed = |why: String| format!("Asking the endpoint failed: {why}");
        // -q first: only this configuration, not a .curlrc of the user.
        let mut child = Command::new("curl")
            .args(["-q", "--config", "-"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| format!("--rpc needs the program curl, which could not be started: {e}"))?;
        // curl reads all of its configuration before it sends anything, so this can't block on its output
        let mut stdin = child.stdin.take().expect("piped");
        stdin.write_all(configuration(&self.url, &bodies).as_bytes()).map_err(|e| failed(e.to_string()))?;
        drop(stdin);
        let output = child.wait_with_output().map_err(|e| failed(e.to_string()))?;
        if !output.status.success() {
            return Err(failed(String::from_utf8_lossy(&output.stderr).trim().into()));
        }
        answers(&output.stdout, requests.len())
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

    /// An endpoint that answers from a function, and keeps what it was asked.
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
                    (self.answer)(method, params)
                })
                .collect())
        }
    }

    #[test]
    fn only_http_urls() {
        assert!(Curl::new("https://rpc.example/v1/key").is_ok() && Curl::new("http://127.0.0.1:8545").is_ok());
        for bad in ["", "rpc.example", "file:///etc/passwd", "-K /tmp/x", "https://a b", "https://a\nurl = \"x\"", "ftp://x"] {
            assert!(Curl::new(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn a_configuration_keeps_each_value_in_its_quotes() {
        let text = configuration("http://h/?a=\"b\\", &[r#"{"method":"eth_chainId"}"#.into(), "{}".into()]);
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.iter().filter(|l| **l == "next").count(), 1);
        assert!(lines.contains(&r#"url = "http://h/?a=\"b\\""#));
        assert!(lines.contains(&r#"data = "{\"method\":\"eth_chainId\"}""#));
        assert_eq!(lines.iter().filter(|l| l.starts_with("proto = ")).count(), 2);
        assert_eq!(lines.iter().filter(|l| **l == "globoff").count(), 2);
    }

    #[test]
    fn answers_come_in_the_order_of_the_requests() {
        let output = br#"{"jsonrpc":"2.0","id":0,"result":"0xaa36a7"}
            {"jsonrpc":"2.0","id":1,"error":{"code":3,"message":"execution reverted","data":"0x08c379a0000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000054753303133000000000000000000000000000000000000000000000000000000"}}"#;
        let read = answers(output, 2).unwrap();
        assert_eq!(read[0], Ok(json!("0xaa36a7")));
        assert_eq!(read[1], Err("execution reverted: GS013".into()));
        // one answer too few, another order, and no JSON at all
        assert!(answers(output, 3).is_err());
        assert!(answers(br#"{"id":1,"result":"0x"}{"id":0,"result":"0x"}"#, 2).is_err());
        assert!(answers(b"<html>busy</html>", 1).unwrap_err().contains("<html>busy</html>"));
        assert!(answers(br#"{"id":0}"#, 1).is_err());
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
        assert_eq!(read, vec![Ok(vec![0x12, 0x34]), Err("execution reverted".into())]);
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
        assert_eq!(simulate(&fails, Some(&[1; 20]), &[2; 20], &[3]).unwrap(), Err("execution reverted: GS026".into()));
    }
}
