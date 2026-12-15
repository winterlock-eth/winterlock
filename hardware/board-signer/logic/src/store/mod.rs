//! Diagnostics treat every nonblank partition as opaque. Never scan it for
//! records, migrate it, write a marker, or resume a wipe at startup.

pub mod log;

use embedded_storage::nor_flash::NorFlash;
use log::{Log, LogError, SECTOR};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Phase {
    Blank = 0,
    Occupied = 1,
    Failed = 2,
}

pub(crate) struct Store<F> {
    log: Log<F>,
    pub phase: Phase,
}

impl<F: NorFlash> Store<F> {
    pub fn open(flash: F) -> Result<Self, LogError> {
        // Log only addresses whole sectors. Refuse an unreadable tail.
        let size = u32::try_from(flash.capacity()).map_err(|_| LogError::Flash)?;
        if size == 0 || size % SECTOR != 0 {
            return Err(LogError::Flash);
        }
        let mut log = Log::new(flash);
        let phase = if log.all_blank()? {
            Phase::Blank
        } else {
            Phase::Occupied
        };
        Ok(Self { log, phase })
    }

    pub fn wipe(&mut self) {
        if self.phase == Phase::Occupied {
            self.phase = match self.log.wipe() {
                Ok(()) => Phase::Blank,
                Err(_) => Phase::Failed,
            };
        }
    }
}
