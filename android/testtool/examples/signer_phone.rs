//! The signer app's own core (android/rust, wallet.rs) as a phone in a folder, for the browser
//! app's tests. It reads a request's codes and prints its reply's codes. Each call is a restart of
//! the phone. The random test words lie in the clear beside the state: disposable wallets only.
//!   signer_phone setup DIR      makes a wallet, prints its setup code
//!   signer_phone guardian DIR   makes a guardian's phone, prints its setup code
//!   signer_phone sign DIR       a request's codes in, the reply's codes out, one a line; what the
//!                               phone warned of is then in DIR/warnings, and the wallet's own Safe
//!                               as the phone derives it in DIR/safe (empty on a local chain)
//! The first words are in DIR/words. A change of words writes DIR/words-2, then DIR/words-3, and a
//! request gets the words of the key it names as its signer.
use std::{env, fs, io, path::{Path, PathBuf}, process::exit, sync::Arc, time::SystemTime};
use winterlock_admin::{checksummed, request::{Body, Request}};
use winterlock_admin::wallet::{
    Manager, NextWords, guardian_create, wallet_create, wallet_reserve, wallet_review, wallet_setup_code, wallet_sign,
};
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

fn text(e: impl ToString) -> String {
    e.to_string()
}

/// The key that words make, as a new phone's setup code names it.
fn key_of(manager: &Arc<Manager>) -> Result<Vec<u8>, String> {
    Ok(wallet_setup_code(wallet_create(manager.clone()).map_err(text)?).map_err(text)?[4..].to_vec())
}

/// Each set of words this phone's owner has on paper, oldest first.
fn papers(dir: &Path) -> Vec<PathBuf> {
    let later = (2..).map(|n| dir.join(format!("words-{n}"))).take_while(|p| p.exists());
    [dir.join("words")].into_iter().chain(later).collect()
}

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [mode, dir] = args.as_slice() else { return Err("usage: signer_phone setup|guardian|sign DIR".into()) };
    let dir = Path::new(dir);
    let state = dir.join("state");
    if mode == "setup" || mode == "guardian" {
        let new = if mode == "setup" {
            let entropy = random();
            fs::write(dir.join("words"), &entropy).map_err(text)?;
            wallet_create(Manager::new(entropy).map_err(text)?).map_err(text)?
        } else {
            guardian_create(random()).map_err(text)?
        };
        fs::write(&state, &new).map_err(text)?;
        return show(&wallet_setup_code(new).map_err(text)?);
    }
    let mut codes = Collector::default();
    for line in io::stdin().lines() {
        codes.take(&line.map_err(text)?)?;
    }
    let request = codes.message()?.to_vec();
    let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_secs();
    let old = fs::read(&state).map_err(text)?;
    // the app's order: review, record, keep the record, then sign
    let review = wallet_review(old.clone(), request.clone(), now).map_err(text)?;
    fs::write(dir.join("warnings"), review.warnings.join("\n")).map_err(text)?;
    let parsed = Request::parse(&request, Some(now))?;
    fs::write(dir.join("safe"), parsed.own_safe.map_or(String::new(), |a| checksummed(&a))).map_err(text)?;
    let papers = papers(dir);
    let open = |paper: &PathBuf| Manager::new(fs::read(paper).map_err(text)?).map_err(text);
    let mut manager = None;
    if review.needs_words {
        let Body::Management { by, .. } = &parsed.body else { return Err("only management needs words".into()) };
        for paper in &papers {
            let words = open(paper)?;
            if key_of(&words)? == by.key {
                manager = Some(words);
            }
        }
        if manager.is_none() {
            return Err("no words in this folder make the key that the request names".into());
        }
    }
    let new_words = random();
    let next = match review.next_words {
        NextWords::None => None,
        NextWords::Type => Some(open(papers.last().unwrap())?),
        NextWords::Make => Some(Manager::new(new_words.clone()).map_err(text)?),
    };
    let kept = wallet_reserve(old, request.clone(), now, manager.clone(), random(), next.clone()).map_err(text)?;
    // The paper first: a phone that stored a key whose words nobody wrote down would be stuck.
    if review.next_words == NextWords::Make {
        fs::write(dir.join(format!("words-{}", papers.len() + 1)), &new_words).map_err(text)?;
    }
    fs::write(&state, &kept).map_err(text)?;
    show(&wallet_sign(kept, request, now, manager, next).map_err(text)?)
}

fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        exit(1);
    }
}
