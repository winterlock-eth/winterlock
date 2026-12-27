//! The signer's requests (docs/signer-protocol.md), from the frame to the reply.
//!
//! A request that the board doesn't sign is refused before anything is shown. One that it can sign
//! is shown page by page ([`review`]). Both buttons held on the last page approve it, and only
//! then, for each digest: decide, write its record, read it back, sign. The reply is the last step.
//!
//! - **Enrolment (kind 09).** The key is made and stored before its possession is signed, with all
//!   that it is for. A repeated request finds it by the request's place and makes no second one, so
//!   a cut at any point ends in at most one key and in a request that can be sent again.
//! - **Votes (kinds 10 and 11).** The key is the one whose chain, owner, plan, row, Safe and stamp
//!   are the request's. All of them must match.

use super::*;
use winterlock_core::flat_owner::Word;
use winterlock_core::leansphincs160::key_material;
use winterlock_request::{Body as Asked, Management, Profile, Refusal, Request as Signing};

use crate::review::{self, Page, Place, UNSHOWN, possession};
use crate::store::Binding;

/// The refusal of a key that has recorded as many digests as it may.
pub const SPENT: Refusal = "This key has given all its signatures. Replace it.";
pub const NO_KEY: Refusal = "This board doesn't hold the payment key for that Safe.";
pub const NO_PLACE: Refusal =
    "This board already holds 4 keys. Erase it to make room, or use another board.";
pub const OTHER_TYPE: Refusal = "This board only makes keys of the type leanSPHINCS:160-v1.";
pub const OTHER_MANAGER: Refusal =
    "This board made a key for that place under another key type of the manager.";
const _: () = assert!(MAX_KEYS == 4);

/// A request under review.
pub(super) struct Job {
    pub id: u16,
    request: Signing,
    what: What,
    pub pages: Vec<Page>,
}

enum What {
    /// The key at this slot signs this digest.
    Vote { slot: u8, digest: Digest },
    /// A key for the request's place, made with the app's random bytes unless the board has it.
    Enrol { app_random: [u8; 32] },
}

/// A request whose last page was confirmed with both buttons. Only [`Board::button`] makes one.
pub(super) struct Approved(pub Job);

/// Why an approved request gave no reply.
pub(super) enum Stop {
    Storage(StoreError),
    Refused(&'static str),
}

impl From<StoreError> for Stop {
    fn from(e: StoreError) -> Stop {
        Stop::Storage(e)
    }
}

impl From<Refusal> for Stop {
    fn from(why: Refusal) -> Stop {
        Stop::Refused(why)
    }
}

fn refused(why: Refusal) -> Fail {
    Fail::new(Code::Refused, why)
}

impl<F: NorFlash, P: Platform> Board<F, P> {
    /// Reads a request and shows it. An `Err` is a refusal: nothing was shown. `app_random` comes
    /// with an enrolment and with nothing else.
    pub(super) fn request(
        &mut self,
        id: u16,
        bytes: &[u8],
        app_random: Option<[u8; 32]>,
    ) -> Result<(), Fail> {
        self.usable()?;
        // the board has no clock: it reads votes, and enrolments whatever their deadline
        let r = Signing::parse(bytes, None).map_err(refused)?;
        let (what, pages) = match (&r.body, app_random) {
            (Asked::Vote { .. }, None) => {
                let slot = self.voter(&r).ok_or(refused(NO_KEY))?;
                let digest = r.vote_digest().map_err(refused)?.1;
                self.can_sign(slot, &digest)?;
                (What::Vote { slot, digest }, review::vote(&r))
            }
            (
                Asked::Management {
                    action: Management::Enrol(g),
                    ..
                },
                Some(app_random),
            ) => {
                if g.profile != Profile::LeanSphincs160 {
                    return Err(refused(OTHER_TYPE));
                }
                let known = self.enrolled(&r).map_err(refused)?;
                let keys = self.store.keys();
                match known {
                    Some(slot) => {
                        let material = keys[slot as usize].material();
                        self.can_sign(slot, &possession(&r, material).map_err(refused)?)?;
                    }
                    None if keys.len() >= MAX_KEYS => return Err(refused(NO_PLACE)),
                    None if self.store.stopped() => return Err(store_fail(StoreError::Stopped)),
                    None => {
                        // Whether a key for this place could be registered and proved, tried with
                        // 32 bytes in the place of its material: refused now, not after the user
                        // approved and the board made a key.
                        r.registration(r.hash).map_err(refused)?;
                        possession(&r, r.hash).map_err(refused)?;
                    }
                }
                let place = Place {
                    number: known.map_or(keys.len(), |slot| slot as usize) + 1,
                    of: MAX_KEYS,
                    known: known.is_some(),
                    another: keys.iter().enumerate().any(|(slot, k)| {
                        (k.binding.chain, k.binding.safe) == (r.chain, g.scope)
                            && known != Some(slot as u8)
                    }),
                };
                (What::Enrol { app_random }, review::enrolment(&r, &place))
            }
            _ => {
                let text =
                    "an enrolment, and nothing else, comes with 32 random bytes in its own frame";
                return Err(Fail::new(Code::BadPayload, text));
            }
        };
        let pages = pages.map_err(refused)?;
        let n = pages.len();
        // A request can arrive while the user already holds both buttons for another screen. The
        // step from the first page takes a press of its own, so that hold can't confirm anything.
        if n < 2 || pages[0].gate || !(0..n).all(|i| readable(&page_screen(&pages, i))) {
            return Err(refused(UNSHOWN));
        }
        let job = Job {
            id,
            request: r,
            what,
            pages,
        };
        self.go(Mode::Review(Box::new(job), 0));
        Ok(())
    }

    /// The key that a vote names: all that binds it must match.
    fn voter(&self, r: &Signing) -> Option<u8> {
        let Asked::Vote {
            plan,
            row,
            stamp,
            safe,
            ..
        } = &r.body
        else {
            return None;
        };
        let named = (r.chain, r.owner, *plan, *row, *safe, *stamp);
        let is = |b: &Binding| (b.chain, b.owner, b.plan, b.row, b.safe, b.stamp) == named;
        self.store
            .keys()
            .iter()
            .position(|k| is(&k.binding))
            .map(|slot| slot as u8)
    }

    /// The key that the board made for an enrolment's place, if it did.
    fn enrolled(&self, r: &Signing) -> Result<Option<u8>, Refusal> {
        let place = r.place()?;
        let Some(slot) = self
            .store
            .keys()
            .iter()
            .position(|k| k.binding.place == place)
        else {
            return Ok(None);
        };
        // The place doesn't name the key type of the manager that grants, and the stamp does.
        let key = &self.store.keys()[slot];
        if r.registration(key.material())? != key.binding.stamp {
            return Err(OTHER_MANAGER);
        }
        Ok(Some(slot as u8))
    }

    /// Whether a key may still sign this digest: refused before the user is asked.
    fn can_sign(&self, slot: u8, digest: &Digest) -> Result<(), Fail> {
        let key = self.store.key(slot).map_err(store_fail)?;
        match budget::decide(&key.budget, digest) {
            Decision::Spent => Err(refused(SPENT)),
            Decision::Write(_) if self.store.stopped() => Err(store_fail(StoreError::Stopped)),
            _ => Ok(()),
        }
    }

    /// Does what was approved and sends the reply.
    pub(super) fn approved(&mut self, Approved(job): Approved) {
        let Job {
            id,
            request,
            what,
            mut pages,
        } = job;
        let last = pages.pop().expect("a review has pages");
        let what_for = pages[0].title;
        let done = match what {
            What::Vote { slot, digest } => self
                .sign(slot, &digest, what_for)
                .map(|signed| (request.reply(&[signed.member_proof()]), None)),
            What::Enrol { app_random } => {
                self.enrol(&request, &app_random)
                    .map(|(slot, material, signed)| {
                        (
                            request.reply(&[&material, signed.member_proof()]),
                            Some(slot),
                        )
                    })
            }
        };
        match done {
            Ok((reply, new)) => {
                self.send(ty::A_REPLY, id, &reply);
                self.go(match new {
                    Some(slot) => Mode::NewKey(slot, 0),
                    // what the last page said stays on the screen
                    None => Mode::Result {
                        title: "Signed",
                        lines: last.lines().map(String::from).collect(),
                    },
                });
            }
            Err(Stop::Storage(e)) => self.storage_failed(Some(id), e),
            Err(Stop::Refused(why)) => {
                self.fail(id, refused(why));
                self.result("Refused", why);
            }
        }
    }

    /// The key for an enrolment's place, made if the board doesn't have it, and its signature of
    /// the possession statement.
    fn enrol(&mut self, r: &Signing, app_random: &[u8; 32]) -> Result<(u8, Word, Signed), Stop> {
        let Asked::Management {
            by,
            action: Management::Enrol(g),
            ..
        } = &r.body
        else {
            return Err(Stop::Refused(UNSHOWN));
        };
        let slot = match self.enrolled(r)? {
            Some(slot) => slot,
            None => {
                let (entropy, key) = self.make_key(app_random)?;
                let public_key = key.public_key();
                let material = key_material(&public_key);
                if self.store.keys().iter().any(|k| k.public_key == public_key) {
                    return Err(Stop::Refused(NOT_MADE));
                }
                // refuses a key that is the manager's or the wallet's first one
                possession(r, material)?;
                let binding = Binding {
                    place: r.place()?,
                    chain: r.chain,
                    owner: r.owner,
                    plan: by.plan,
                    row: g.row,
                    safe: g.scope,
                    stamp: r.registration(material)?,
                };
                let nodes = key.kept_nodes();
                let slot = self.store.add_key(&NewKey {
                    public_key,
                    binding,
                    entropy: &entropy,
                    nodes,
                })?;
                self.open = Some((slot, key));
                slot
            }
        };
        let material = self.store.key(slot)?.material();
        let signed = self.sign(slot, &possession(r, material)?, "New payment key")?;
        Ok((slot, material, signed))
    }

    /// Signs a digest with a stored key. Each turn asks the key's budget machine: it names the
    /// digest's record first, which is written, read back and read into the machine; then it says
    /// sign. So a signature exists only once its record is in the flash, and a power cut at any
    /// point leaves either no record, or a record that is counted and whose digest signs again
    /// without another.
    fn sign(&mut self, slot: u8, digest: &Digest, what: &str) -> Result<Signed, Stop> {
        self.progress("Signing", what, SIGN_TIME);
        self.open_key(slot)?;
        let mut written = false;
        loop {
            let budget = self.store.key(slot)?.budget;
            let Some((_, key)) = &self.open else {
                return Err(Stop::Refused(NOT_SIGNED));
            };
            match keys::sign(&mut self.platform, key, &budget, digest) {
                Ok(Step::Signed(signed)) => return Ok(signed),
                Ok(Step::Write(d)) if !written => {
                    self.store.record(slot, &d)?;
                    written = true;
                }
                Ok(Step::Spent) => return Err(Stop::Refused(SPENT)),
                Ok(Step::Write(_)) | Err(_) => return Err(Stop::Refused(NOT_SIGNED)),
            }
        }
    }

    /// Makes the key of `slot` the open one. A key whose record doesn't give its public key damages
    /// the board.
    fn open_key(&mut self, slot: u8) -> Result<(), StoreError> {
        if self.open.as_ref().is_some_and(|(open, _)| *open == slot) {
            return Ok(());
        }
        self.open = None;
        let public_key = self.store.key(slot)?.public_key;
        let (entropy, nodes) = self.store.key_parts(slot)?;
        let Some(key) = keys::open(&entropy, nodes, &public_key) else {
            self.store
                .mark_damaged("A stored key isn't what its record says.");
            return Err(StoreError::Damaged);
        };
        self.open = Some((slot, key));
        Ok(())
    }

    /// Makes a key from the board's randomness and the app's, on both cores.
    fn make_key(&mut self, app_random: &[u8; 32]) -> Result<(Secret, Key), Stop> {
        let mut board_random = Secret([0; 32]);
        self.platform.random(&mut board_random.0);
        let entropy = keys::mix_entropy(&board_random, app_random);
        let screen = |round| progress("New key", "Making the key", round, ROUNDS, KEY_TIME);
        show(&mut self.platform, &screen(0));
        let made = keys::make(&mut self.platform, &entropy, |platform, round| {
            show(platform, &screen(round))
        });
        made.map(|key| (entropy, key))
            .map_err(|_| Stop::Refused(NOT_MADE))
    }
}

const NOT_MADE: &str = "The key could not be made. Nothing was signed.";
const NOT_SIGNED: &str = "The signature could not be made.";

/// A review's page as the board shows it.
pub(super) fn page_screen(pages: &[Page], i: usize) -> Screen {
    let page = &pages[i];
    let left = if i == 0 { "< reject" } else { "< back" };
    let right = match (i + 1 == pages.len(), page.gate) {
        (true, _) => "hold both: approve",
        (false, true) => "hold both: go on",
        _ => "next >",
    };
    let screen = Screen {
        body: Body::Lines(page.lines().map(String::from).collect()),
        ..Screen::lines(page.title, &[], left, right)
    };
    screen.with_corner(&format!("{}/{}", i + 1, pages.len()))
}

/// Whether the display shows all of a page: it fits, and the fonts have its characters.
fn readable(s: &Screen) -> bool {
    let printable = |l: &String| l.bytes().all(|b| b == b' ' || b.is_ascii_graphic());
    s.overflows().is_none() && s.text().iter().all(printable)
}
