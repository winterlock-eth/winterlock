//! The signer app's own core (android/rust, wallet.rs) as a phone in a folder, for the browser
//! app's tests. It reads a request's codes and prints its reply's codes. Each call is a restart of
//! the phone. The random test words lie in the clear beside the state: disposable wallets only.
//!   signer_phone setup DIR   makes a wallet, prints its setup code
//!   signer_phone sign DIR    a request's codes in, the reply's codes out, one a line; what the
//!                            phone warned of is then in DIR/warnings, and the wallet's own Safe as
//!                            the phone derives it in DIR/safe (empty on a local chain)
use std::{env, fs, io, path::Path, process::exit, time::SystemTime};
use winterlock_admin::{checksummed, request::Request};
use winterlock_admin::wallet::{Manager, wallet_create, wallet_reserve, wallet_review, wallet_setup_code, wallet_sign};
use winterlock_parts::{Collector, Sender};

fn random() -> Vec<u8> {
    let mut out = vec![0; 32];
    getrandom::fill(&mut out).unwrap();
    out
}

/// Every part once, and a few mixed ones for those a camera misses.
fn show(message: &[u8]) -> Result<(), String> {
    let mut s = Sender::new(message)?;
    for _ in 0..s.parts() + 6 {
        println!("{}", s.next_part()?);
    }
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [mode, dir] = args.as_slice() else { return Err("usage: signer_phone setup|sign DIR".into()) };
    let (words, state) = (Path::new(dir).join("words"), Path::new(dir).join("state"));
    let file = |e: io::Error| e.to_string();
    if mode == "setup" {
        let entropy = random();
        let new = wallet_create(Manager::new(entropy.clone()).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        fs::write(words, entropy).map_err(file)?;
        fs::write(&state, &new).map_err(file)?;
        return show(&wallet_setup_code(new).map_err(|e| e.to_string())?);
    }
    let mut codes = Collector::default();
    for line in io::stdin().lines() {
        codes.take(&line.map_err(file)?)?;
    }
    let request = codes.message()?.to_vec();
    let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_secs();
    let old = fs::read(&state).map_err(file)?;
    // the app's order: review, record, keep the record, then sign
    let review = wallet_review(old.clone(), request.clone(), now).map_err(|e| e.to_string())?;
    fs::write(Path::new(dir).join("warnings"), review.warnings.join("\n")).map_err(file)?;
    let own = Request::parse(&request, now)?.own_safe;
    fs::write(Path::new(dir).join("safe"), own.map_or(String::new(), |a| checksummed(&a))).map_err(file)?;
    let manager = if review.needs_words {
        Some(Manager::new(fs::read(words).map_err(file)?).map_err(|e| e.to_string())?)
    } else {
        None
    };
    let kept = wallet_reserve(old, request.clone(), now, manager.clone(), random()).map_err(|e| e.to_string())?;
    fs::write(&state, &kept).map_err(file)?;
    show(&wallet_sign(kept, request, now, manager).map_err(|e| e.to_string())?)
}

fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        exit(1);
    }
}
