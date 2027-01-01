//! The records of a key's signatures: one file for each key, every digest the key signed here in
//! order, 32 bytes each. The core's budget machine (`winterlock_core::stateless::budget`, and
//! `leansphincs160_budget` for the payment key) decides from them, as its module text asks: a
//! digest is written and read back before the key signs it, and the key signs only the digest
//! recorded last.
//!
//! The count knows only this tool on this computer. The same words in the extension, on a phone or
//! in another folder keep their own counts, and no count sees the others.

use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

use winterlock_core::hex;
use winterlock_core::stateless::budget::{self, Budget, Decision};

use crate::abi::Word;

/// The folder with the records, one file for each key.
pub struct Records {
    dir: PathBuf,
}

/// A key's budget with the digest to sign recorded last. It holds the lock on the key's file: keep
/// it until the signature is made.
#[derive(Debug)]
pub struct Reserved {
    pub budget: Budget,
    _locked: File,
}

/// The budget that a file's records give: as `leansphincs160_budget::replay`, for either key type.
fn replay(limit: u64, records: &[u8], path: &Path) -> Result<Budget, String> {
    let (digests, rest) = records.as_chunks::<32>();
    let damaged = |what: &str| format!("The records in {} are damaged: {what}. Nothing is signed.", path.display());
    if !rest.is_empty() {
        return Err(damaged("a record is 32 bytes, and the file's length is no multiple of that"));
    }
    let mut b = Budget::new(limit);
    for d in digests {
        budget::read(&mut b, d).map_err(|_| damaged(&format!("they hold more than the key's limit of {limit} signatures")))?;
    }
    Ok(b)
}

impl Records {
    pub fn new(dir: PathBuf) -> Records {
        Records { dir }
    }

    /// The file of the key that a member names by `key`: a first key's public key, or a payment
    /// key's material.
    pub fn path(&self, key: &Word) -> PathBuf {
        self.dir.join(format!("{}.records", hex::encode(key)))
    }

    /// Records `digest` for the key, unless it is the digest recorded last, and reads the file
    /// back. An error, and no budget to sign with, where the key's `limit` is reached or the file
    /// does not hold the record afterwards.
    pub fn reserve(&self, key: &Word, limit: u64, digest: &Word) -> Result<Reserved, String> {
        let path = self.path(key);
        let failed = |what: &str, e: std::io::Error| format!("{what} {}: {e}. Nothing is signed.", path.display());
        fs::create_dir_all(&self.dir).map_err(|e| failed("Could not make the folder of", e))?;
        let mut file = OpenOptions::new().read(true).append(true).create(true).open(&path).map_err(|e| failed("Could not open", e))?;
        // One run at a time reads, appends and signs.
        file.lock().map_err(|e| failed("Could not lock", e))?;
        let mut before = Vec::new();
        file.read_to_end(&mut before).map_err(|e| failed("Could not read", e))?;
        match budget::decide(&replay(limit, &before, &path)?, digest) {
            Decision::Sign => (),
            Decision::Spent => {
                return Err(format!(
                    "This tool has counted {limit} signatures of this key in {}, which is its limit here. Nothing is signed.",
                    path.display()
                ));
            }
            Decision::Write(d) => {
                file.write_all(&d).and_then(|()| file.sync_all()).map_err(|e| failed("Could not write", e))?;
                // The folder too, so that a new file is still there after a power cut. Best effort.
                let _ = File::open(&self.dir).and_then(|dir| dir.sync_all());
            }
        }
        // Read back through another handle: what the file holds, not what this one wrote.
        let after = fs::read(&path).map_err(|e| failed("Could not read back", e))?;
        let budget = replay(limit, &after, &path)?;
        if budget::decide(&budget, digest) != Decision::Sign {
            return Err(format!("The record of this signature is not in {} after it was written. Nothing is signed.", path.display()));
        }
        Ok(Reserved { budget, _locked: file })
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU32, Ordering};

    /// A folder of its own for one test, removed when it is dropped.
    pub struct Folder(pub PathBuf);

    impl Folder {
        pub fn new() -> Folder {
            static NEXT: AtomicU32 = AtomicU32::new(0);
            let name = format!("winterlock-exit-test-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed));
            let path = std::env::temp_dir().join(name);
            fs::create_dir_all(&path).unwrap();
            Folder(path)
        }
    }

    impl Drop for Folder {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    const KEY: Word = [0xab; 32];

    #[test]
    fn a_digest_is_in_the_file_before_it_signs() {
        let folder = Folder::new();
        let records = Records::new(folder.0.join("records"));
        let path = records.path(&KEY);
        assert_eq!(path.file_name().unwrap().to_str().unwrap(), format!("{}.records", "ab".repeat(32)));

        let first = records.reserve(&KEY, 3, &[1; 32]).unwrap();
        assert_eq!(first.budget, Budget { limit: 3, count: 1, last: Some([1; 32]) });
        assert_eq!(fs::read(&path).unwrap(), [1; 32]);
        drop(first);
        // the digest recorded last signs again without a record
        assert_eq!(records.reserve(&KEY, 3, &[1; 32]).unwrap().budget.count, 1);
        assert_eq!(fs::read(&path).unwrap().len(), 32);
        // another digest is a record, and the first one after it is a third
        assert_eq!(records.reserve(&KEY, 3, &[2; 32]).unwrap().budget.count, 2);
        assert_eq!(records.reserve(&KEY, 3, &[1; 32]).unwrap().budget.count, 3);
        assert_eq!(fs::read(&path).unwrap(), [[1u8; 32], [2; 32], [1; 32]].concat());
        // the limit: only the last digest still signs
        let spent = records.reserve(&KEY, 3, &[4; 32]).unwrap_err();
        assert!(spent.contains("counted 3 signatures") && spent.ends_with("Nothing is signed."), "{spent}");
        assert!(records.reserve(&KEY, 3, &[1; 32]).is_ok());
        assert_eq!(fs::read(&path).unwrap().len(), 96);
        // another key has another file
        assert_eq!(records.reserve(&[0xcd; 32], 3, &[4; 32]).unwrap().budget.count, 1);
    }

    #[test]
    fn damaged_records_sign_nothing() {
        let folder = Folder::new();
        let records = Records::new(folder.0.clone());
        fs::write(records.path(&KEY), [7u8; 33]).unwrap();
        let cut = records.reserve(&KEY, 3, &[1; 32]).unwrap_err();
        assert!(cut.contains("no multiple") && cut.ends_with("Nothing is signed."), "{cut}");
        assert_eq!(fs::read(records.path(&KEY)).unwrap().len(), 33);
        // more records than the limit: a file this tool did not write
        fs::write(records.path(&KEY), [7u8; 128]).unwrap();
        assert!(records.reserve(&KEY, 3, &[7; 32]).unwrap_err().contains("more than the key's limit"));
    }

    #[test]
    fn a_folder_that_cannot_be_made_signs_nothing() {
        let folder = Folder::new();
        let file = folder.0.join("a-file");
        fs::write(&file, b"x").unwrap();
        assert!(Records::new(file.join("records")).reserve(&KEY, 3, &[1; 32]).unwrap_err().ends_with("Nothing is signed."));
    }
}
