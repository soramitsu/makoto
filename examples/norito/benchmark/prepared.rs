//! Owned validated Makoto text for the typed Norito benchmarks.
use std::{ffi::c_void, ptr::NonNull};

unsafe extern "C" {
    fn makoto_prepare(data: *const u8, len: usize) -> *mut c_void;
    fn makoto_free(value: *mut c_void);
}

pub(crate) struct Prepared(NonNull<c_void>);

impl Prepared {
    pub(crate) fn new(bytes: &[u8]) -> Option<Self> {
        // The adapter validates and copies the bytes into one owned Makoto Text.
        NonNull::new(unsafe { makoto_prepare(bytes.as_ptr(), bytes.len()) }).map(Self)
    }

    pub(crate) fn as_ptr(&self) -> *const c_void {
        self.0.as_ptr()
    }
}

impl Drop for Prepared {
    fn drop(&mut self) {
        unsafe { makoto_free(self.0.as_ptr()) };
    }
}
