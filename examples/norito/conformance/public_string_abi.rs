//! Compare the qualified Makoto entry table to the pinned Rust Norito String encoder.
use norito::{
    NoritoSchema, SerializePayload,
    core::{Encoder, to_bytes_in},
    schema::identity::frame_hash,
};
use std::{
    collections::BTreeSet,
    ffi::{CStr, CString, c_char, c_void},
    mem, ptr,
};

#[repr(C)]
pub(crate) struct Slice {
    pub(crate) ptr: *mut u8,
    pub(crate) len: usize,
}
#[repr(C)]
#[derive(Copy, Clone)]
pub(crate) struct Layout {
    pub(crate) tag: u32,
}
#[repr(C)]
pub(crate) struct Writer {
    layout: Layout,
    align: usize,
    pos: usize,
    failed: u8,
    compact: u8,
    open: usize,
}
#[repr(C)]
pub(crate) struct Text {
    bytes: [u8; 65535],
    used: usize,
}
#[repr(C)]
pub(crate) struct Optional {
    pub(crate) present: u8,
    pub(crate) value: usize,
}
#[repr(C)]
pub(crate) struct Unit {
    sentinel: u8,
}
type Empty = unsafe extern "C" fn() -> Text;
type Assign = unsafe extern "C" fn(*mut Text, *const Slice) -> u8;
type Length = unsafe extern "C" fn(*const Text) -> usize;
type Start = unsafe extern "C" fn(Layout, usize) -> Writer;
type WriteText = unsafe extern "C" fn(*mut Writer, *mut Slice, *const Text) -> Unit;
type Seal = unsafe extern "C" fn(*const Writer, *mut Slice, *const Slice) -> Optional;
unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
}
pub(crate) struct Api {
    pub(crate) empty: Empty,
    pub(crate) assign: Assign,
    pub(crate) length: Length,
    pub(crate) start: Start,
    pub(crate) write: WriteText,
    pub(crate) seal: Seal,
}
impl Api {
    pub(crate) fn load(path: &str, ids: &[usize]) -> Self {
        let path = CString::new(path).unwrap();
        unsafe {
            let h = dlopen(path.as_ptr(), 2);
            if h.is_null() {
                panic!("dlopen: {}", CStr::from_ptr(dlerror()).to_string_lossy());
            }
            let table = dlsym(h, c"makoto_core_entries".as_ptr()).cast::<*mut c_void>();
            assert!(!table.is_null());
            let f = |i: usize| {
                let p = *table.add(ids[i]);
                assert!(!p.is_null());
                p
            };
            Self {
                empty: mem::transmute::<_, Empty>(f(0)),
                assign: mem::transmute::<_, Assign>(f(1)),
                length: mem::transmute::<_, Length>(f(2)),
                start: mem::transmute::<_, Start>(f(3)),
                write: mem::transmute::<_, WriteText>(f(4)),
                seal: mem::transmute::<_, Seal>(f(5)),
            }
        }
    }
    pub(crate) fn prepare(&self, data: &[u8], value: &mut Text) -> bool {
        let input = Slice {
            ptr: data.as_ptr().cast_mut(),
            len: data.len(),
        };
        unsafe { (self.assign)(value, &input) != 0 }
    }
}
macro_rules! aligned_string {
    ($name:ident,$alignment:literal) => {
        #[repr(align($alignment))]
        struct $name<'a>(&'a String);
        impl NoritoSchema for $name<'_> {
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
        impl SerializePayload for $name<'_> {
            fn serialize(&self, w: &mut Encoder<'_>) -> Result<(), norito::Error> {
                self.0.serialize(w)
            }
        }
    };
}
aligned_string!(Align16, 16);
aligned_string!(Align32, 32);
aligned_string!(Align64, 64);
aligned_string!(Align128, 128);

fn reference(text: &String, align: usize) -> Vec<u8> {
    let mut frame = Vec::new();
    match align {
        1 | 8 => to_bytes_in(text, &mut frame).unwrap(),
        16 => to_bytes_in(&Align16(text), &mut frame).unwrap(),
        32 => to_bytes_in(&Align32(text), &mut frame).unwrap(),
        64 => to_bytes_in(&Align64(text), &mut frame).unwrap(),
        128 => to_bytes_in(&Align128(text), &mut frame).unwrap(),
        _ => unreachable!(),
    }
    assert_eq!(&frame[6..22], &frame_hash::<String>());
    assert_eq!(frame[39], 2);
    frame
}
fn corpus(n: usize, multi: bool) -> String {
    let mut result = String::with_capacity(n);
    // Inputs share byte lengths, while multibyte UTF-8 code points cross SIMD boundaries.
    let cycle = if multi {
        "é東京💴àA"
    } else {
        "Settlement #A109. "
    };
    for ch in cycle.chars().cycle() {
        if result.len() + ch.len_utf8() > n {
            break;
        }
        result.push(ch);
    }
    while result.len() < n {
        result.push(' ');
    }
    result
}
const GUARD: usize = 37;
fn check(
    api: &Api,
    v: &Text,
    reference: &[u8],
    align: usize,
    cap: usize,
    base: usize,
    sentinel: u8,
    success: bool,
) {
    let start = (40usize).next_multiple_of(align);
    let mut block = vec![sentinel; base + cap + GUARD];
    let mut view = Slice {
        ptr: unsafe { block.as_mut_ptr().add(base) },
        len: cap,
    };
    let schema = frame_hash::<String>();
    let hash = Slice {
        ptr: schema.as_ptr().cast_mut(),
        len: schema.len(),
    };
    let mut writer = unsafe { (api.start)(Layout { tag: 1 }, align) };
    assert_eq!((writer.pos, writer.failed), (start, 0));
    unsafe { (api.write)(&mut writer, &mut view, v) };
    if success {
        assert_eq!((writer.pos, writer.failed), (reference.len(), 0));
        assert!(block[..base + start].iter().all(|x| *x == sentinel));
        assert_eq!(&block[base + start..base + writer.pos], &reference[start..]);
        assert!(block[base + writer.pos..].iter().all(|x| *x == sentinel));
    } else {
        assert_eq!((writer.pos, writer.failed), (start, 1));
        assert!(block.iter().all(|x| *x == sentinel));
    }
    let out = unsafe { (api.seal)(&writer, &mut view, &hash) };
    if success {
        assert_eq!(out.present, 1);
        assert_eq!(out.value, reference.len());
        assert_eq!(&block[base..base + out.value], reference);
        assert!(
            block[..base]
                .iter()
                .chain(&block[base + out.value..])
                .all(|x| *x == sentinel)
        );
    } else {
        assert_eq!(out.present, 0);
        assert!(block.iter().all(|x| *x == sentinel));
    }
}
fn refusals(api: &Api) {
    let mut v = unsafe { (api.empty)() };
    assert!(api.prepare("preserved/東京".as_bytes(), &mut v));
    let used = unsafe { (api.length)(&v) };
    let before = v.bytes.to_vec();
    for bad in [&[0xf0, 0x80, 0x80, 0x80][..], &[0xc3], &vec![b'x'; 65536]] {
        assert!(!api.prepare(bad, &mut v));
        assert_eq!(unsafe { (api.length)(&v) }, used);
        assert_eq!(v.bytes.as_slice(), before);
    }
    for align in [0, 3, 6] {
        let mut buf = [0xa7; 256];
        let mut view = Slice {
            ptr: buf.as_mut_ptr(),
            len: buf.len(),
        };
        let mut hash = [0; 16];
        let schema = Slice {
            ptr: hash.as_mut_ptr(),
            len: 16,
        };
        let mut w = unsafe { (api.start)(Layout { tag: 1 }, align) };
        assert_eq!((w.pos, w.failed), (0, 1));
        unsafe { (api.write)(&mut w, &mut view, &v) };
        assert_eq!(unsafe { (api.seal)(&w, &mut view, &schema) }.present, 0);
        assert_eq!(buf, [0xa7; 256]);
    }
    let mut buf = [0xa7; 256];
    let mut view = Slice {
        ptr: buf.as_mut_ptr(),
        len: buf.len(),
    };
    let mut w = unsafe { (api.start)(Layout { tag: 1 }, 8) };
    unsafe { (api.write)(&mut w, &mut view, &v) };
    let before = buf;
    let mut bad_schema = [0u8; 15];
    let short = Slice {
        ptr: bad_schema.as_mut_ptr(),
        len: 15,
    };
    assert_eq!(unsafe { (api.seal)(&w, &mut view, &short) }.present, 0);
    assert_eq!(buf, before);
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    assert_eq!(args.len(), 8);
    let ids: Vec<_> = args[2..]
        .iter()
        .map(|x| x.parse::<usize>().unwrap())
        .collect();
    assert_eq!(
        (
            mem::size_of::<Text>(),
            mem::size_of::<Writer>(),
            mem::size_of::<Optional>()
        ),
        (65544, 40, 16)
    );
    let api = Api::load(&args[1], &ids);
    refusals(&api);
    let mut sizes: BTreeSet<_> = (0..=544).collect();
    for n in [768, 1024, 4096, 16383, 16384, 65535 - 40 - 3] {
        sizes.extend((n - 3)..=(n + 3));
    }
    sizes.extend(65530..=65535);
    println!("bytes,corpus,alignment,padding,prefix_bytes,payload_bytes,returned_cursor,crc64_xz");
    for n in sizes {
        for multi in [false, true] {
            let mut text = corpus(n, multi);
            let immutable = text.clone();
            let mut value = unsafe { (api.empty)() };
            assert_eq!(unsafe { (api.length)(&value) }, 0);
            assert!(api.prepare(text.as_bytes(), &mut value));
            assert_eq!(unsafe { (api.length)(&value) }, n);
            assert_eq!(&value.bytes[..n], text.as_bytes());
            // Force subsequent writes to observe the owned validated copy.
            unsafe {
                ptr::write_bytes(text.as_mut_ptr(), b'x', text.len());
            }
            for align in [1, 8, 16, 32, 64, 128] {
                let frame = reference(&immutable, align);
                let len = frame.len();
                let start = 40usize.next_multiple_of(align);
                let base = GUARD + (n + align) % 17;
                check(&api, &value, &frame, align, len, base, 0xa5, true);
                check(&api, &value, &frame, align, len + 19, base + 1, 0x5a, true);
                check(&api, &value, &frame, align, len - 1, base + 2, 0xce, false);
                let checksum = u64::from_le_bytes(frame[31..39].try_into().unwrap());
                println!(
                    "{n},{},{align},{},{},{},{len},{checksum:016x}",
                    if multi { "multilingual" } else { "ASCII" },
                    start - 40,
                    len - start - n,
                    len - start
                );
            }
        }
    }
}
