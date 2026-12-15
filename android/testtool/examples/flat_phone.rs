//! Test-only phone process on a disposable Anvil chain. The harness supplies
//! authenticated context and nonce observations, stands in for user review,
//! and serializes restarts. No transport or storage guarantee for an APK.
use std::{
    env,
    fs::{self, File, OpenOptions},
    io::Write,
    path::Path,
};
use winterlock_core::{
    flat_offline::Device,
    flat_owner::{Context, tree_material},
    hex,
    safe::decode_tx,
    wots,
};

fn create(path: &Path, data: &[u8]) {
    let mut file = File::create_new(path).unwrap();
    file.write_all(data).unwrap();
    file.sync_all().unwrap();
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    let dir = Path::new(&args[0]);
    let keys = dir.join("tree");
    let history = dir.join("reservations");
    let mode = args[1].as_str();
    if mode == "create" {
        // Independent random public seed and secret. Neither the app nor
        // the transaction request chooses the one-time signing secret.
        let mut seeds = [0; 48];
        getrandom::fill(&mut seeds).unwrap();
        create(&keys, &seeds);
    }
    let bytes = fs::read(&keys).unwrap();
    let (seed, secret) = bytes.split_at(16);
    let secret = secret.try_into().unwrap();
    let tree = wots::Tree::create(seed.try_into().unwrap(), secret, 2, &wots::Prf::SIGNER).unwrap();
    if mode == "create" {
        println!("{}", hex::encode0x(&tree_material(&tree)));
        return;
    }
    let ctx = Context::decode(&hex::decode(&args[2]).unwrap()).unwrap();
    assert_eq!(ctx.chain, 31337);
    assert_eq!(ctx.row, (1 << 64) + 1);
    let safe = hex::decode_array(&args[3]).unwrap();
    let device = Device::new(ctx, safe, 0, &tree).unwrap();
    let live = device.registration();
    if mode == "bind" {
        // An absent or damaged journal must not silently restart this tree.
        create(&dir.join("binding"), &live);
        create(&history, &live);
        return;
    }
    assert_eq!(fs::read(dir.join("binding")).unwrap(), live);
    let mut file = OpenOptions::new().append(true).open(&history).unwrap();
    file.try_lock().unwrap();
    let before = fs::read(&history).unwrap();
    let nonce = args[4].parse().unwrap();
    let tx = decode_tx(&hex::decode(&args[5]).unwrap()).unwrap();
    let request = device.review(live, nonce, tx, &before).unwrap();
    let shown = winterlock_admin::flat_review(&request).unwrap();
    let display = serde_json::json!({
        "to": shown.recipient, "value": shown.value_wei, "nonce": shown.nonce,
        "cancel": shown.cancel, "second": shown.second, "repeat": request.repeat(),
    });
    if mode == "review" {
        println!("{display}");
        return;
    }
    // The stand-in compares the displayed fields across the two invocations.
    // The core independently restricts every other field to the no-refund form.
    assert_eq!(mode, "approve");
    assert_eq!(
        display,
        serde_json::from_str::<serde_json::Value>(&args[6]).unwrap()
    );
    let committed = request.reserve(&before).unwrap();
    let suffix = committed.strip_prefix(&before[..]).unwrap();
    file.write_all(suffix).unwrap();
    file.sync_all().unwrap();
    let back = fs::read(&history).unwrap();
    assert_eq!(back, committed);
    let envelope = request.sign(&back, secret).unwrap();
    println!("{}", hex::encode0x(&envelope));
}
