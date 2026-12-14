//! JVM test helper for CompanionStore. This process has no access to the
//! keystore. Its entire stdin is a disposable test journal. It accepts a
//! fixed menu of transactions and uses public, deterministic fixtures only.

#[path = "../../../core/tests/common/offline_d6.rs"]
mod offline_d6;

use offline_d6::{Device, Request};
use std::io::{self, Read, Write};

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let device = match args[0].as_str() {
        "original" => Device::fixture(1, 1),
        "replacement" => Device::fixture(2, 2),
        _ => panic!("unknown test device"),
    };
    let mut bytes = vec![];
    io::stdin().read_to_end(&mut bytes).unwrap();
    let live = device.registration();
    let output = if args[1] == "setup" {
        assert!(bytes.is_empty());
        Ok(live.to_vec())
    } else {
        let request = match args[2].as_str() {
            "pay-a" => Request::Pay(1),
            "pay-b" => Request::Pay(2),
            "cancel" => Request::Cancel,
            _ => panic!("unknown test request"),
        };
        match args[1].as_str() {
            "reserve" => device.reserve(&bytes, live, request),
            "sign" => device.sign(&bytes, live, request),
            _ => panic!("unknown test operation"),
        }
    };
    match output {
        Ok(result) => io::stdout().write_all(&result).unwrap(),
        Err(reason) => {
            eprintln!("{reason}");
            std::process::exit(2);
        }
    }
}
