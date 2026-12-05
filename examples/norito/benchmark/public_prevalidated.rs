//! Time the public three-entry Norito writer against Rust on prevalidated owned strings.
#[allow(dead_code)]
#[path = "../conformance/public_string_abi.rs"]
mod abi;
use abi::{Api, Layout, Slice, Text};
use norito::{core::to_bytes_in, schema::identity::frame_hash};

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

use std::{hint::black_box, time::Instant};

unsafe extern "C" {
    fn benchmark_prepare_thread() -> i32;
    fn benchmark_thread_cpu_ns() -> u64;
}

fn encode_public(api: &Api, text: &Text, schema: &Slice, align: usize, output: &mut [u8]) -> usize {
    let mut bytes = Slice {
        ptr: output.as_mut_ptr(),
        len: output.len(),
    };
    let mut w = unsafe { (api.start)(Layout { tag: 1 }, align) };
    unsafe { (api.write)(&mut w, &mut bytes, text) };
    let result = unsafe { (api.seal)(&w, &mut bytes, schema) };
    assert_eq!(result.present, 1);
    result.value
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

fn measure(api: &Api, n: usize, multilingual: bool, proc_id: usize, pairs: usize, separate: bool) {
    let texts = corpus(n, multilingual);
    let schema = frame_hash::<String>();
    let hash = Slice {
        ptr: schema.as_ptr().cast_mut(),
        len: schema.len(),
    };
    let align = norito::core::archived_payload_align::<String>();
    assert_eq!(align, 8);
    let mut entries = Vec::with_capacity(if separate { 0 } else { texts.len() });
    let mut boxes = Vec::with_capacity(if separate { texts.len() } else { 0 });
    let mut frames = Vec::with_capacity(texts.len());
    for text in &texts {
        let mut value = unsafe { (api.empty)() };
        assert!(api.prepare(text.as_bytes(), &mut value));
        assert_eq!(unsafe { (api.length)(&value) }, text.len());
        let mut rust = Vec::new();
        to_bytes_in(text, &mut rust).unwrap();
        let mut makoto = vec![0x5a; rust.len() + 8];
        assert_eq!(
            encode_public(api, &value, &hash, align, &mut makoto[..rust.len()]),
            rust.len()
        );
        assert_eq!(&makoto[..rust.len()], rust.as_slice());
        assert_eq!(&makoto[rust.len()..], &[0x5a; 8]);
        assert_eq!((rust[5], rust[39]), (0, 2));
        assert_eq!(
            norito::core::decode_from_bytes::<String>(&rust).unwrap(),
            *text
        );
        frames.push(rust);
        if separate {
            boxes.push(Box::new(value));
        } else {
            entries.push(value);
        }
    }
    if separate {
        time_values(
            api,
            &boxes,
            &texts,
            &frames,
            &hash,
            align,
            n,
            multilingual,
            proc_id,
            pairs,
        );
    } else {
        time_values(
            api,
            &entries,
            &texts,
            &frames,
            &hash,
            align,
            n,
            multilingual,
            proc_id,
            pairs,
        );
    }
}
trait TextRef {
    fn as_text(&self) -> &Text;
}
impl TextRef for Text {
    fn as_text(&self) -> &Text {
        self
    }
}
impl TextRef for Box<Text> {
    fn as_text(&self) -> &Text {
        self
    }
}
fn time_values<T: TextRef>(
    api: &Api,
    values: &[T],
    texts: &[String],
    frames: &[Vec<u8>],
    hash: &Slice,
    align: usize,
    n: usize,
    multilingual: bool,
    proc_id: usize,
    pairs: usize,
) {
    let frame_len = frames[0].len();
    let mut r_out = Vec::with_capacity(frame_len);
    to_bytes_in(&texts[0], &mut r_out).unwrap();
    let mut m_out = vec![0xee; r_out.capacity()];
    assert_eq!(
        encode_public(api, values[0].as_text(), hash, align, &mut m_out),
        frame_len
    );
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
            let len = encode_public(
                api,
                black_box(values[i % values.len()].as_text()),
                hash,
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
}

fn main() {
    let a: Vec<_> = std::env::args().collect();
    let ids: Vec<_> = a[2..8].iter().map(|x| x.parse().unwrap()).collect();
    let api = Api::load(&a[1], &ids);
    let proc_id: usize = a[8].parse().unwrap();
    let pairs: usize = a[9].parse().unwrap();
    assert_eq!(unsafe { benchmark_prepare_thread() }, 0);
    let sizes: Vec<usize> = a[11].split(',').map(|v| v.parse().unwrap()).collect();
    let separate = match a[10].as_str() {
        "contiguous" => false,
        "individual" => true,
        _ => panic!("unknown Text placement"),
    };
    println!(
        "process,pair,rust_first,bytes,corpus,frame_length,output_capacity,operations,rust_cpu_ns,makoto_cpu_ns,rust_wall_ns,makoto_wall_ns,guard_sum"
    );
    for step in 0..sizes.len() {
        // Rotate across fresh processes to avoid measuring each size at a fixed point.
        let idx = (step + 5 * proc_id) % sizes.len();
        for multi in [proc_id % 2 == 0, proc_id % 2 != 0] {
            measure(&api, sizes[idx], multi, proc_id, pairs, separate);
        }
    }
}
