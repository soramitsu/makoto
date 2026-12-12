//! Fixed Rust bindings for the two Makoto 0.1 X-1 headers.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct Triple(u64, u64, u64);

#[repr(C)]
struct Bytes {
    data: *mut u8,
    len: u64,
}

extern "C" {
    #[link_name = "makoto_x3_612d62_1m_select"]
    fn dash(dst: *mut u8, fallback: u8, src: *const Bytes, value: Triple) -> Triple;
    #[link_name = "makoto_3a_b_1m_select"]
    fn underscore(dst: *mut u8, fallback: u8, src: *const Bytes, value: Triple) -> Triple;
}

fn main() {
    let mut input = [97u8];
    let mut dst = 0;
    let value = Triple(1, u64::MAX, 1 << 63);
    for select in [dash, underscore] {
        for (len, expected) in [(1, 97), (0, 3)] {
            let src = Bytes { data: input.as_mut_ptr(), len };
            // SAFETY: src describes at most one initialized byte in input.
            // The destination is disjoint and both remain live for this call.
            let result = unsafe { select(&mut dst, 3, &src, value) };
            assert_eq!(dst, expected);
            assert_eq!(result, value);
        }
    }
}
