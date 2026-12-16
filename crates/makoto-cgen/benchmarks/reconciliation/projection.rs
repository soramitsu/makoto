//! Opt-in bounded caller for the reconciliation self-check.
//!
//! Stage beside selfcheck.rs and include as a child module. A producer
//! can return owned receipts or borrow them from an existing slice.
//! The kernel sees only initialized column prefixes. No raw receipt
//! representation crosses the ABI.

use super::{ffi, push_row, Receipt};
use std::borrow::Borrow;
use std::collections::TryReserveError;

pub const LIMIT: usize = 65_535;

fn scratch(n: usize) -> Result<ffi::Columns, TryReserveError> {
    // Finish all fallible reservations before evaluating the producer or
    // changing the ledger. A failure drops the already allocated vectors.
    let mut c = ffi::Columns::default();
    c.kind.try_reserve_exact(n)?;
    c.scheduled.try_reserve_exact(n)?;
    c.collected.try_reserve_exact(n)?;
    c.waived.try_reserve_exact(n)?;
    c.count.try_reserve_exact(n)?;
    c.assessed_count.try_reserve_exact(n)?;
    c.assessed_fee.try_reserve_exact(n)?;
    c.flags.try_reserve_exact(n)?;
    Ok(c)
}

fn clear(c: &mut ffi::Columns) {
    // Clearing resets lengths only. Old values beyond the next live
    // prefix stay private to this invocation. This does not erase memory.
    c.kind.clear();
    c.scheduled.clear();
    c.collected.clear();
    c.waived.clear();
    c.count.clear();
    c.assessed_count.clear();
    c.assessed_fee.clear();
    c.flags.clear();
}

// Separate the common caller from the selected kernel so that both
// benchmark implementations see precisely the same projection.
pub(super) fn batches<R: Borrow<Receipt>>(
    len: usize,
    width: usize,
    mut get: impl FnMut(usize) -> R,
    mut consume: impl FnMut(&ffi::Columns) -> (usize, u8),
) -> Result<(usize, u8), TryReserveError> {
    if !(1..=LIMIT).contains(&width) {
        return Ok((0, 7));
    }
    let mut c = scratch(width.min(len))?;
    let mut lo = 0;
    while lo < len {
        let hi = lo + width.min(len - lo);
        clear(&mut c);
        for i in lo..hi {
            push_row(&mut c, get(i).borrow());
        }
        let (accepted, code) = consume(&c);
        if code != 0 {
            assert!(accepted < hi - lo);
            return Ok((lo + accepted, code));
        }
        assert_eq!(accepted, hi - lo);
        lo = hi;
    }
    Ok((lo, 0))
}

/// Returns the total accepted prefix and the first status. On failure
/// the producer may have supplied the rest of the failing batch, but
/// no subsequent batch. Use a replayable source. Commit external input
/// progress only up to the returned index, including on retry.
///
/// An invalid width returns code 7 before reading a row. A reservation
/// error leaves the totals unchanged. A producer panic can leave the
/// totals of earlier batches committed.
pub fn record<R: Borrow<Receipt>>(
    totals: &mut ffi::Totals,
    len: usize,
    width: usize,
    get: impl FnMut(usize) -> R,
) -> Result<(usize, u8), TryReserveError> {
    batches(len, width, get, |c| {
        let out = ffi::record_batch(totals, c, 0, c.kind.len());
        (out.accepted as usize, out.code)
    })
}
