//! Replay Rust-generated Norito frames against the public Makoto frame reader.
use norito::{
    Error, NoritoSchema, SerializePayload,
    core::{
        self, Archived, DecodeFromSlice, DeserializePayload, Encoder, WireLayout, WireLayoutGuard,
    },
    schema::identity::frame_hash,
};
use std::{
    ffi::{CStr, CString, c_char, c_void},
    mem::{self, MaybeUninit},
};

// These wrappers change the type's padding in a minor-0 frame. All payload
// serialization and decoding, and the frame identity, belong to Rust String.
macro_rules! aligned_string {
    ($name:ident, $alignment:literal) => {
        #[repr(align($alignment))]
        struct $name(String);
        impl NoritoSchema for $name {
            fn nominal_name() -> String {
                String::nominal_name()
            }
            fn frame_name() -> String {
                String::frame_name()
            }
            fn static_nominal_name() -> Option<&'static str> {
                String::static_nominal_name()
            }
            fn static_frame_name() -> Option<&'static str> {
                String::static_frame_name()
            }
        }
        impl SerializePayload for $name {
            fn serialize(&self, out: &mut Encoder<'_>) -> Result<(), Error> {
                self.0.serialize(out)
            }
        }
        impl<'a> DecodeFromSlice<'a> for $name {
            fn decode_from_slice(bytes: &'a [u8]) -> Result<(Self, usize), Error> {
                String::decode_from_slice(bytes).map(|(s, n)| (Self(s), n))
            }
        }
        impl<'a> DeserializePayload<'a> for $name {
            fn deserialize(a: &'a Archived<Self>) -> Self {
                Self::try_deserialize(a).unwrap()
            }
            fn try_deserialize(a: &'a Archived<Self>) -> Result<Self, Error> {
                Self::decode_from_slice(core::payload_slice(a)?).map(|(s, _)| s)
            }
        }
        impl From<$name> for String {
            fn from(value: $name) -> Self {
                value.0
            }
        }
    };
}
aligned_string!(String16, 16);
aligned_string!(String64, 64);
aligned_string!(String128, 128);

#[repr(C)]
struct Slice {
    ptr: *mut u8,
    len: usize,
}
#[repr(C)]
struct Frame {
    start: usize,
    layout: u32,
}
#[repr(C)]
struct OptionalFrame {
    tag: u8,
    value: MaybeUninit<Frame>,
}
type Open = unsafe extern "C" fn(*const Slice, usize, *const Slice, usize) -> OptionalFrame;
unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
}
fn load(path: &str, id: usize) -> Open {
    let path = CString::new(path).unwrap();
    unsafe {
        let h = dlopen(path.as_ptr(), 2);
        if h.is_null() {
            panic!("dlopen: {}", CStr::from_ptr(dlerror()).to_string_lossy());
        }
        let table = dlsym(h, c"makoto_core_entries".as_ptr()).cast::<*mut c_void>();
        assert!(!table.is_null());
        let entry = *table.add(id);
        assert!(!entry.is_null());
        mem::transmute::<*mut c_void, Open>(entry)
    }
}

fn layout_tag(layout: WireLayout) -> u32 {
    match layout {
        WireLayout::Fixed => 0,
        WireLayout::Compact => 1,
        WireLayout::Dense => 2,
    }
}

struct Observation<'a> {
    frame: Option<(usize, u32, &'a [u8])>,
    text: Result<String, Error>,
    payload_text: Option<String>,
}
fn rust_read<'a, T>(bytes: &'a [u8]) -> Observation<'a>
where
    T: norito::NoritoDeserialize<'a> + DecodeFromSlice<'a> + Into<String> + 'a,
{
    let archive = core::from_bytes::<T>(bytes).ok();
    let payload_text = archive.as_ref().and_then(|f| {
        core::with_payload_ctx_schema_and_flags(f.bytes(), f.schema(), f.flags(), || {
            String::decode_from_slice(f.bytes())
                .ok()
                .and_then(|(s, used)| (used == f.bytes().len()).then_some(s))
        })
    });
    let frame = archive.map(|f| {
        assert_eq!(f.schema(), frame_hash::<String>());
        let payload = f.bytes();
        let start = bytes.len() - payload.len();
        assert_eq!(payload.as_ptr(), bytes[start..].as_ptr());
        (start, layout_tag(WireLayout::from_code(f.flags())), payload)
    });
    let text = core::decode_from_bytes::<T>(bytes).map(Into::into);
    Observation {
        frame,
        text,
        payload_text,
    }
}

struct Case<'a> {
    kind: &'a str,
    bytes: &'a [u8],
    used: usize,
    schema: &'a [u8],
    alignment: usize,
    structural: bool,
    text: Option<&'a str>,
}
impl<'a> Case<'a> {
    fn check(&self, open: Open, layout: WireLayout, size: usize, original_align: usize) {
        let prefix = 23;
        let mut buffer = vec![0xb5; prefix + self.bytes.len() + 11];
        buffer[prefix..prefix + self.bytes.len()].copy_from_slice(self.bytes);
        let before = buffer.clone();
        let mut schema_buf = vec![0xda; 3 + self.schema.len() + 7];
        schema_buf[3..3 + self.schema.len()].copy_from_slice(self.schema);
        let schema_before = schema_buf.clone();
        let mut inp = Slice {
            ptr: buffer[prefix..].as_mut_ptr(),
            len: self.bytes.len(),
        };
        let mut sch = Slice {
            ptr: schema_buf[3..].as_mut_ptr(),
            len: self.schema.len(),
        };
        let descriptors = (inp.ptr, inp.len, sch.ptr, sch.len);
        let out = unsafe { open(&raw mut inp, self.used, &raw mut sch, self.alignment) };
        assert_eq!(
            descriptors,
            (inp.ptr, inp.len, sch.ptr, sch.len),
            "{}",
            self.kind
        );
        assert_eq!(buffer, before, "input changed: {}", self.kind);
        assert_eq!(schema_buf, schema_before, "schema changed: {}", self.kind);
        let frame = match out.tag {
            0 => None,
            1 => {
                let frame = unsafe { out.value.assume_init() };
                Some((
                    frame.start,
                    frame.layout,
                    &buffer[prefix + frame.start..prefix + self.used],
                ))
            }
            tag => panic!("unexpected option tag {tag}"),
        };
        assert_eq!(
            frame.is_some(),
            self.structural,
            "{} {:?} align {}",
            self.kind,
            layout,
            original_align
        );
        // Rust takes a bounded slice and chooses schema/alignment from the type.
        // Out-of-bounds counts and unrepresentable schema or alignment requests
        // have no corresponding Rust call on this type.
        let rust = self.bytes.get(..self.used).and_then(|b| {
            if self.schema != frame_hash::<String>() {
                return None;
            }
            Some(match self.alignment {
                8 => rust_read::<String>(b),
                16 => rust_read::<String16>(b),
                64 => rust_read::<String64>(b),
                128 => rust_read::<String128>(b),
                _ => return None,
            })
        });
        let (structural, typed, payload_text) = if let Some(r) = rust {
            assert_eq!(
                frame, r.frame,
                "{} {:?} alignment {}",
                self.kind, layout, self.alignment
            );
            assert_eq!(
                r.payload_text.as_deref(),
                self.text,
                "String payload for {} {layout:?}",
                self.kind
            );
            // Rust's decode_from_bytes first uses from_bytes_view, whose minor-0
            // padding cap of 64 bytes excludes 88 bytes of genuine type padding.
            let capped = r.frame.is_some_and(|(start, _, _)| start - 40 > 64);
            if capped {
                assert!(
                    matches!(r.text, Err(Error::LengthMismatch)),
                    "{}",
                    self.kind
                );
            } else {
                assert_eq!(
                    r.text.as_ref().ok().map(String::as_str),
                    self.text,
                    "framed String for {} {layout:?}",
                    self.kind
                );
            }
            (
                r.frame.is_some().to_string(),
                r.text.is_ok().to_string(),
                r.payload_text.is_some().to_string(),
            )
        } else {
            assert!(frame.is_none());
            ("na".to_owned(), "na".to_owned(), "na".to_owned())
        };
        println!(
            "{},{layout:?},{original_align},{},{size},{},{},{},{},{},{},{},{}",
            self.kind,
            self.alignment,
            self.bytes.len(),
            self.used,
            frame.is_some(),
            structural,
            typed,
            payload_text,
            frame.map(|o| o.0.to_string()).unwrap_or_default(),
            frame.map(|o| o.2.len().to_string()).unwrap_or_default()
        );
    }
}

fn encode(text: &str, align: usize, layout: WireLayout) -> Vec<u8> {
    let _guard = WireLayoutGuard::enter(layout);
    let mut out = Vec::new();
    match align {
        8 => core::write_frame_to_writer(&text.to_owned(), &mut out),
        16 => core::write_frame_to_writer(&String16(text.to_owned()), &mut out),
        64 => core::write_frame_to_writer(&String64(text.to_owned()), &mut out),
        128 => core::write_frame_to_writer(&String128(text.to_owned()), &mut out),
        _ => unreachable!(),
    }
    .unwrap();
    assert_eq!(WireLayout::from_header(out[5], out[39]).unwrap(), layout);
    out
}
fn bare(payload: &[u8], align: usize, layout: WireLayout) -> Vec<u8> {
    let flags = layout.code();
    match align {
        8 => core::frame_bare_with_header_flags::<String>(payload, flags),
        16 => core::frame_bare_with_header_flags::<String16>(payload, flags),
        64 => core::frame_bare_with_header_flags::<String64>(payload, flags),
        128 => core::frame_bare_with_header_flags::<String128>(payload, flags),
        _ => unreachable!(),
    }
    .unwrap()
}
fn corpus(n: usize) -> String {
    let mut text = String::with_capacity(n);
    for c in "aé東京💴\0".chars().cycle() {
        if text.len() + c.len_utf8() > n {
            break;
        }
        text.push(c);
    }
    while text.len() < n {
        text.push('x');
    }
    text
}

fn exercise(open: Open, layout: WireLayout, alignment: usize) {
    let schema = frame_hash::<String>();
    let check =
        |kind, bytes: &[u8], used, requested, schema: &[u8], accepted, text: Option<&str>, size| {
            Case {
                kind,
                bytes,
                used,
                schema,
                alignment: requested,
                structural: accepted,
                text,
            }
            .check(open, layout, size, alignment)
        };
    for size in [
        0, 1, 7, 15, 16, 17, 118, 119, 120, 127, 128, 255, 256, 16383, 16384, 65535,
    ] {
        let text = corpus(size);
        let frame = encode(&text, alignment, layout);
        check(
            "valid",
            &frame,
            frame.len(),
            alignment,
            &schema,
            true,
            Some(&text),
            size,
        );
        let mut slack = frame.clone();
        slack.extend([0x5a; 9]);
        check(
            "unused_capacity",
            &slack,
            frame.len(),
            alignment,
            &schema,
            true,
            Some(&text),
            size,
        );
    }
    let text = corpus(127);
    let frame = encode(&text, alignment, layout);
    let size = text.len();
    let len = frame.len();
    let start = if layout == WireLayout::Dense {
        40
    } else {
        40usize.next_multiple_of(alignment)
    };
    for (kind, at, mask) in [
        ("magic", 0, 1),
        ("major", 4, 1),
        ("minor", 5, 0x80),
        ("flags", 39, 0x80),
        ("compression", 22, 1),
        ("schema", 6, 1),
        ("length_lo", 23, 1),
        ("length_hi", 30, 0x80),
        ("checksum_lo", 31, 1),
        ("checksum_hi", 38, 0x80),
        ("payload_first", start, 1),
        ("payload_last", len - 1, 1),
    ] {
        let mut bad = frame.clone();
        bad[at] ^= mask;
        check(kind, &bad, len, alignment, &schema, false, None, size);
    }
    if start > 40 {
        for (kind, at) in [("padding_first", 40), ("padding_last", start - 1)] {
            let mut bad = frame.clone();
            bad[at] = 1;
            check(kind, &bad, len, alignment, &schema, false, None, size);
        }
    }
    for (kind, used) in [
        ("truncate_empty", 0),
        ("truncate_magic", 4),
        ("truncate_header", 39),
        ("truncate_at_header", 40),
        ("truncate_before_payload", start - 1),
        ("truncate_last", len - 1),
    ] {
        check(kind, &frame, used, alignment, &schema, false, None, size);
    }
    let mut extra = frame.clone();
    extra.push(0x88);
    check(
        "trailing_frame_byte",
        &extra,
        extra.len(),
        alignment,
        &schema,
        false,
        None,
        size,
    );
    let other = if alignment == 128 { 8 } else { 128 };
    let dense = layout == WireLayout::Dense;
    check(
        "other_type_alignment",
        &frame,
        len,
        other,
        &schema,
        dense,
        dense.then_some(text.as_str()),
        size,
    );
    for (kind, a) in [("abi_align_zero", 0), ("abi_align_nonpower", 3)] {
        check(kind, &frame, len, a, &schema, false, None, size);
    }
    check(
        "abi_used_beyond_capacity",
        &frame,
        usize::MAX,
        alignment,
        &schema,
        false,
        None,
        size,
    );
    check(
        "abi_short_schema",
        &frame,
        len,
        alignment,
        &schema[..15],
        false,
        None,
        size,
    );
    let mut other_schema = schema;
    other_schema[0] ^= 1;
    check(
        "abi_wrong_schema",
        &frame,
        len,
        alignment,
        &other_schema,
        false,
        None,
        size,
    );
    let prefix = |n: u8| {
        if layout == WireLayout::Fixed {
            u64::from(n).to_le_bytes().to_vec()
        } else {
            vec![n]
        }
    };
    let mut utf8 = prefix(1);
    utf8.push(0xff);
    let mut too_short = prefix(2);
    too_short.push(b'x');
    let mut trailing = prefix(0);
    trailing.push(b'x');
    for (kind, payload) in [
        ("no_payload", vec![]),
        ("bad_utf8", utf8),
        ("short_string", too_short),
        ("trailing_string_byte", trailing),
    ] {
        let wrapped = bare(&payload, alignment, layout);
        check(
            kind,
            &wrapped,
            wrapped.len(),
            alignment,
            &schema,
            true,
            None,
            payload.len(),
        );
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 3);
    let open = load(&args[1], args[2].parse().unwrap());
    println!(
        "case,layout,encoded_alignment,requested_alignment,corpus_bytes,capacity,used,makoto_frame,rust_frame,rust_string,rust_payload_string,start,payload_length"
    );
    for layout in [WireLayout::Fixed, WireLayout::Compact, WireLayout::Dense] {
        for align in [8, 16, 64, 128] {
            exercise(open, layout, align);
        }
    }
}
