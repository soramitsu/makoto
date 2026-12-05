//! Time complete compact frames from prevalidated, owned strings at the fixed-schema shared-library ABI.
use norito::{core::to_bytes_in, schema::identity::frame_hash};
use std::ffi::{CStr, CString, c_char, c_void};
use std::{hint::black_box, time::Instant};

type Encode = unsafe extern "C" fn(*mut u8, usize, *const u8, *const c_void, usize) -> usize;
type Prepare = unsafe extern "C" fn(*const u8, usize) -> *mut c_void;
type Free = unsafe extern "C" fn(*mut c_void);
unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
    fn benchmark_prepare_thread() -> i32;
    fn benchmark_thread_cpu_ns() -> u64;
}
struct Api {
    encode: Encode,
    prepare: Prepare,
    free: Free,
}
impl Api {
    fn load(path: &str) -> Self {
        let path = CString::new(path).unwrap();
        unsafe {
            let h = dlopen(path.as_ptr(), 2);
            if h.is_null() {
                panic!("dlopen: {}", CStr::from_ptr(dlerror()).to_string_lossy())
            }
            let get = |s: &CStr| {
                let t = dlsym(h, s.as_ptr());
                assert!(!t.is_null(), "missing {s:?}");
                t
            };
            Self {
                encode: std::mem::transmute::<*mut c_void, Encode>(get(c"makoto_encode_prepared")),
                prepare: std::mem::transmute::<*mut c_void, Prepare>(get(c"makoto_prepare")),
                free: std::mem::transmute::<*mut c_void, Free>(get(c"makoto_free")),
            }
        }
    }
    fn frame(&self, text: *const c_void, schema: &[u8; 16], align: usize, out: &mut [u8]) -> usize {
        unsafe { (self.encode)(out.as_mut_ptr(), out.len(), schema.as_ptr(), text, align) }
    }
}
fn corpus(size: usize, multilingual: bool) -> Vec<String> {
    let words = if multilingual {
        "Référence de règlement / 東京支店 / 💴 "
    } else {
        "Settlement reference / Tokyo branch / JPY "
    };
    (0..16)
        .map(|id| {
            let mut text = String::with_capacity(size);
            let prefix = if size < 64 && multilingual {
                ["é", "ß", "α", "Ж"][id % 4].to_owned()
            } else if size < 64 {
                char::from(b'A' + id as u8).to_string()
            } else {
                format!("TX-{id:02} ")
            };
            for ch in prefix.chars().chain(words.chars().cycle()) {
                if ch.len_utf8() > size - text.len() {
                    break;
                }
                text.push(ch);
            }
            while text.len() < size {
                text.push(' ');
            }
            text
        })
        .collect()
}

fn time_ops(count: usize, mut f: impl FnMut(usize) -> u64) -> (u64, f64, f64) {
    let mut sum = 0u64;
    let c = unsafe { benchmark_thread_cpu_ns() };
    let wall = Instant::now();
    for i in 0..count {
        sum = sum.wrapping_add(f(i));
    }
    let w = wall.elapsed().as_nanos() as f64 / count as f64;
    let t = (unsafe { benchmark_thread_cpu_ns() } - c) as f64 / count as f64;
    (sum, t, w)
}

fn measure(api: &Api, n: usize, multilingual: bool, proc_id: usize, pairs: usize) {
    let texts = corpus(n, multilingual);
    let schema = frame_hash::<String>();

    let align = norito::core::archived_payload_align::<String>();
    assert_eq!(align, 8);
    let mut values = Vec::with_capacity(texts.len());
    let mut frames = Vec::with_capacity(texts.len());
    for text in &texts {
        let value = unsafe { (api.prepare)(text.as_ptr(), text.len()) };
        assert!(!value.is_null());
        let mut rust = Vec::new();
        to_bytes_in(text, &mut rust).unwrap();
        let mut makoto = vec![0x5a; rust.len() + 8];
        assert_eq!(
            api.frame(value, &schema, align, &mut makoto[..rust.len()]),
            rust.len()
        );
        assert_eq!(&makoto[..rust.len()], rust.as_slice());
        assert_eq!(&makoto[rust.len()..], &[0x5a; 8]);
        assert_eq!((rust[5], rust[39]), (0, 2));
        assert_eq!(
            norito::core::decode_from_bytes::<String>(&rust).unwrap(),
            *text
        );
        for fill in [0xaa, 0x17] {
            makoto[..rust.len()].fill(fill);
            assert_eq!(
                api.frame(value, &schema, align, &mut makoto[..rust.len()]),
                rust.len()
            );
            assert_eq!(makoto[..rust.len()], rust);
            assert_eq!(&makoto[rust.len()..], &[0x5a; 8]);
            makoto[..rust.len()].fill(fill);
            assert_eq!(
                api.frame(value, &schema, align, &mut makoto[..rust.len() - 1]),
                0
            );
            assert!(makoto[..rust.len()].iter().all(|b| *b == fill));
            assert_eq!(api.frame(value, &schema, 3, &mut makoto[..rust.len()]), 0);
            assert!(makoto[..rust.len()].iter().all(|b| *b == fill));
            let alternate = [fill; 16];

            assert_eq!(
                api.frame(value, &alternate, align, &mut makoto[..rust.len()]),
                rust.len()
            );
            assert_eq!(makoto[..6], rust[..6]);
            assert_eq!(makoto[6..22], alternate);
            assert_eq!(makoto[22..rust.len()], rust[22..]);
        }
        frames.push(rust);
        values.push(value);
    }
    let frame_len = frames[0].len();
    let mut r_out = Vec::with_capacity(frame_len);
    to_bytes_in(&texts[0], &mut r_out).unwrap();
    let mut m_out = vec![0xee; r_out.capacity()];
    assert_eq!(api.frame(values[0], &schema, align, &mut m_out), frame_len);
    assert_eq!(r_out.len(), frame_len);
    assert!(r_out.capacity() >= frame_len);
    let allocation = (r_out.as_ptr(), r_out.capacity());
    let mut rust = |count: usize| {
        time_ops(count, |i| {
            to_bytes_in(black_box(&texts[i % texts.len()]), &mut r_out).unwrap();
            assert_eq!(r_out.len(), frame_len);
            u64::from(black_box(r_out.as_slice())[31])
        })
    };
    let mut makoto = |count: usize| {
        time_ops(count, |i| {
            let len = api.frame(
                black_box(values[i % values.len()]),
                &schema,
                align,
                &mut m_out,
            );
            assert_eq!(len, frame_len);
            u64::from(black_box(m_out.as_slice())[31])
        })
    };
    let count = (32 * 1024 * 1024 / frame_len).clamp(512, 250_000);
    assert_eq!(rust(1024).0, makoto(1024).0);
    for sample in 0..pairs {
        let rust_first = (sample + proc_id) % 2 == 0;
        let (r, m) = if rust_first {
            (rust(count), makoto(count))
        } else {
            let m = makoto(count);
            (rust(count), m)
        };
        assert_eq!(r.0, m.0);
        println!(
            "{proc_id},{sample},{rust_first},{n},{},{frame_len},{},{count},{:.5},{:.5},{:.5},{:.5},{}",
            if multilingual {
                "multilingual"
            } else {
                "ASCII"
            },
            allocation.1,
            r.1,
            m.1,
            r.2,
            m.2,
            m.0
        );
    }
    let last = (count - 1) % texts.len();
    assert_eq!(allocation, (r_out.as_ptr(), r_out.capacity()));
    assert_eq!(r_out, frames[last]);
    assert_eq!(&m_out[..frame_len], frames[last]);
    assert!(m_out[frame_len..].iter().all(|b| *b == 0xee));
    for p in values {
        unsafe { (api.free)(p) }
    }
}

fn main() {
    let a: Vec<_> = std::env::args().collect();
    let api = Api::load(&a[1]);
    let proc_id: usize = a[2].parse().unwrap();
    let pairs: usize = a[3].parse().unwrap();
    assert_eq!(unsafe { benchmark_prepare_thread() }, 0);
    let sizes: Vec<usize> = a[4].split(',').map(|x| x.parse().unwrap()).collect();
    println!(
        "process,pair,rust_first,bytes,corpus,frame_length,output_capacity,operations,rust_cpu_ns,makoto_cpu_ns,rust_wall_ns,makoto_wall_ns,guard_sum"
    );
    for step in 0..sizes.len() {
        // Rotate across fresh processes to avoid measuring each size at a fixed point.
        let idx = (step + 5 * proc_id) % sizes.len();
        for multi in [proc_id % 2 == 0, proc_id % 2 != 0] {
            measure(&api, sizes[idx], multi, proc_id, pairs);
        }
    }
}
