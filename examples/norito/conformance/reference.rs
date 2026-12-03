//! Generate uncompressed typed frames and text literals with Rust, or verify bytes
//! printed by Makoto against the same typed values. This binary links Iroha's actual crate.
use std::{
    fmt::Debug,
    io::{self, BufRead},
};

use norito::{NoritoDeserialize, NoritoSchema, NoritoSerialize, core::WireLayout, literal};

#[derive(Debug, PartialEq, NoritoSchema, NoritoSerialize, NoritoDeserialize)]
#[norito_schema(name = "makoto.conformance.Event")]
enum Event {
    #[codec(index = 300)]
    Named { id: u16, label: String },
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

struct Oracle {
    verify: bool,
    lines: std::io::Lines<std::io::StdinLock<'static>>,
    valid: usize,
    invalid: usize,
    formatted: usize,
    rejected_literals: usize,
}

impl Oracle {
    fn encoded(&mut self, context: &str) -> Vec<u8> {
        let line = self.lines.next().expect("missing Makoto bytes").unwrap();
        let (status, bytes) = line.split_once(' ').expect("missing encoded output");
        assert_eq!(status, "true", "Makoto failed decoding Rust {context}");
        bytes
            .split_whitespace()
            .map(|s| s.parse().unwrap())
            .collect()
    }

    fn literals(&mut self) {
        for (tag, body) in [
            ("hash", "ABCDEF"),
            ("x", "6"),
            ("tag", "728"), // CRC 0002 checks leading zeroes.
            ("", "x"),
            ("kind:#", "a:b#1234#"),
            ("印", "水🦉:虹#雨"),
            ("raw", "a\0b\n\t"),
            ("hash", ""),
        ] {
            let candidate = literal::format(tag, body);
            let expected = (!body.is_empty()).then_some(body);
            assert_eq!(literal::parse(tag, &candidate).ok(), expected);
            if self.verify {
                let bytes = self.encoded(&format!("literal {candidate:?}"));
                assert_eq!(bytes, candidate.as_bytes(), "literal {candidate:?}");
                assert_eq!(
                    literal::parse(tag, std::str::from_utf8(&bytes).unwrap()).ok(),
                    expected
                );
            } else {
                println!(
                    "literal\t{}\t{}\t{}",
                    hex(tag.as_bytes()),
                    hex(body.as_bytes()),
                    hex(candidate.as_bytes())
                );
            }
            self.formatted += 1;
            self.rejected_literals += usize::from(body.is_empty());
        }

        // Derive malformed spellings from an otherwise valid literal.
        let good = literal::format("hash", "ABCDEF");
        let (prefix, crc) = good.rsplit_once('#').unwrap();
        for (tag, candidate) in [
            ("other", good.clone()),
            ("has", good.clone()),
            ("hash", String::new()),
            ("hash", good.replacen(':', "-", 1)),
            ("hash", good.replace('#', "-")),
            ("hash", format!("{prefix}#{}", crc.to_ascii_lowercase())),
            ("hash", format!("{prefix}#{}", &crc[..3])),
            ("hash", format!("{good}0")),
            ("hash", format!("{prefix}#GGGG")),
            ("hash", format!("{prefix}#0000")),
            ("hash", good.replace("ABCDEF", "ABCDEX")),
        ] {
            literal::parse(tag, &candidate).expect_err("malformed literal");
            self.expect_literal_rejection(tag, &candidate);
            self.rejected_literals += 1;
        }

        // Rust's integer parser also accepts a leading plus. Record this difference
        // separately from shared rejections. Makoto requires four actual hex digits.
        assert_eq!(literal::format("x", "6"), "x:6#01FE");
        assert_eq!(literal::parse("x", "x:6#+1FE").unwrap(), "6");
        self.expect_literal_rejection("x", "x:6#+1FE");
    }

    fn expect_literal_rejection(&mut self, tag: &str, candidate: &str) {
        if self.verify {
            let line = self
                .lines
                .next()
                .expect("missing literal rejection")
                .unwrap();
            assert_eq!(line, "true", "Makoto accepted {candidate:?} for {tag:?}");
        } else {
            println!(
                "bad_literal\t{}\t\t{}",
                hex(tag.as_bytes()),
                hex(candidate.as_bytes())
            );
        }
    }

    fn typed<T>(&mut self, kind: &str, arg: impl std::fmt::Display, value: T)
    where
        T: NoritoSerialize + for<'a> NoritoDeserialize<'a> + PartialEq + Debug,
    {
        for layout in [WireLayout::Fixed, WireLayout::Compact, WireLayout::Dense] {
            let frame = {
                let _layout = norito::core::DecodeFlagsGuard::enter(layout.code());
                norito::to_bytes(&value).expect("encode Rust frame")
            };
            assert_eq!(norito::decode_from_bytes::<T>(&frame).unwrap(), value);
            if self.verify {
                let bytes = self.encoded(&format!("{kind} {layout:?} {arg}"));
                assert_eq!(bytes, frame, "{kind} {layout:?} {arg}: encoded bytes");
                assert_eq!(norito::decode_from_bytes::<T>(&bytes).unwrap(), value);
            } else {
                println!(
                    "{kind}\t{arg}\t{layout:?}\t{}\t{}\t{}",
                    norito::core::archived_payload_align::<T>(),
                    T::frame_name(),
                    hex(&frame)
                );
            }
            self.valid += 1;
        }
    }

    fn rejected<T>(&mut self, kind: &str, name: &str, frame: &[u8])
    where
        T: NoritoSerialize + for<'a> NoritoDeserialize<'a> + Debug,
    {
        norito::decode_from_bytes::<T>(frame).expect_err(name);
        if self.verify {
            let line = self
                .lines
                .next()
                .expect("missing Makoto rejection")
                .unwrap();
            assert_eq!(line, "true", "Makoto accepted {name}");
        } else {
            println!(
                "{kind}\t{name}\tInvalid\t{}\t{}\t{}",
                norito::core::archived_payload_align::<T>(),
                T::frame_name(),
                hex(frame)
            );
        }
        self.invalid += 1;
    }

    fn malformed(&mut self) {
        let frame = norito::to_bytes(&123_u16).unwrap();
        for (name, index) in [
            ("magic", 0),
            ("major", 4),
            ("minor", 5),
            ("schema", 6),
            ("compression", 22),
            ("length", 23),
            ("crc", 31),
            ("flags", 39),
        ] {
            let mut bad = frame.clone();
            bad[index] ^= 0x80;
            self.rejected::<u16>("bad_frame", name, &bad);
        }
        self.rejected::<u16>("bad_frame", "short_header", &frame[..39]);
        self.rejected::<u16>("bad_frame", "short_body", &frame[..41]);
        self.rejected::<u16>("bad_frame", "trailing_byte", &[frame, vec![0]].concat());
        let mut padded = norito::to_bytes(&u128::MAX).unwrap();
        if norito::core::payload_padding_for_layout::<u128>(WireLayout::Fixed) > 0 {
            padded[40] = 1;
            self.rejected::<u128>("bad_frame", "nonzero_padding", &padded);
        }

        // Correct the CRC and length so rejection must reach the typed payload decoder.
        let bad =
            norito::core::frame_bare_with_header_flags::<std::num::NonZeroU16>(&[0, 0], 0).unwrap();
        self.rejected::<std::num::NonZeroU16>("bad_nonzero", "zero_nonzero", &bad);
        let compact = WireLayout::Compact.code();
        let bad = norito::core::frame_bare_with_header_flags::<bool>(&[2], 0).unwrap();
        self.rejected::<bool>("bad_bool", "bool_tag", &bad);
        for (name, body) in [
            ("overlong_length", &[0x81, 0, b'x'][..]),
            ("missing_string_body", &[2, b'x'][..]),
            ("trailing_string_body", &[0, b'x'][..]),
            ("invalid_utf8", &[2, 0xc0, 0x80][..]),
        ] {
            let bad = norito::core::frame_bare_with_header_flags::<String>(body, compact).unwrap();
            self.rejected::<String>("bad_string", name, &bad);
        }
    }
}

fn main() {
    let verify = match std::env::args().nth(1).as_deref() {
        Some("vectors") => false,
        Some("verify") => true,
        _ => panic!("expected vectors or verify"),
    };
    let mut o = Oracle {
        verify,
        lines: io::stdin().lock().lines(),
        valid: 0,
        invalid: 0,
        formatted: 0,
        rejected_literals: 0,
    };
    o.typed("bool", 0, false);
    o.typed("bool", 1, true);
    o.typed("u8", u8::MAX, u8::MAX);
    o.typed("u16", 0, 0_u16);
    o.typed("u16", 0xbeef, 0xbeef_u16);
    o.typed("u32", 0x12345678, 0x12345678_u32);
    o.typed("u64", u64::MAX, u64::MAX);
    o.typed("i8", -45, -45_i8);
    o.typed("i16", -1234, -1234_i16);
    o.typed("i32", -145678, -145678_i32);
    o.typed("i64", i64::MIN, i64::MIN);
    o.typed("nonzero", 4095, std::num::NonZeroU16::new(4095).unwrap());
    o.typed("f32", 0x80000000_u32, -0.0_f32);
    let wide = 0xffeeddccbbaa99887766554433221100_u128;
    o.typed("u128", wide, wide);
    o.typed("char", u32::from('水'), '水');
    for s in ["", "霜🦉", &"a".repeat(127), &"b".repeat(128)] {
        o.typed("string", hex(s.as_bytes()), s.to_owned());
    }
    for bytes in [vec![], vec![0, 0xff, 0x80, 1], (0..128).collect()] {
        o.typed("bytes", hex(&bytes), bytes);
    }
    let arr = [0, 0xfe, 1, 0x80];
    o.typed("array", hex(&arr), arr);
    let seq = vec![0x1234_u16, 513, 0xffff];
    o.typed("sequence", "4660,513,65535", seq);
    o.typed("sequence", "", Vec::<u16>::new());
    o.typed("map", "", std::collections::BTreeMap::<u16, u16>::new());
    o.typed("array", "", [0_u8; 0]);
    let ordered = std::collections::BTreeMap::from([(257_u16, 513_u16), (1, 65535)]);
    o.typed("map", "1,65535,257,513", ordered);
    let label = "雨";
    o.typed(
        "event",
        hex(label.as_bytes()),
        Event::Named {
            id: 513,
            label: label.into(),
        },
    );
    let long = "虹".repeat(43);
    o.typed(
        "event",
        hex(long.as_bytes()),
        Event::Named {
            id: 513,
            label: long,
        },
    );
    o.typed("none", "", None::<u16>);
    o.typed("some", "0102", Some(513_u16));
    o.typed("ok", "0102", Result::<u16, u16>::Ok(513));
    o.typed("err", "0102", Result::<u16, u16>::Err(513));
    o.malformed();
    o.literals();
    if verify {
        assert!(o.lines.next().is_none(), "unexpected Makoto output");
        println!(
            "{} byte-identical typed frames decoded both ways, {} shared binary rejections, {} byte-identical text literals, {} shared literal rejections",
            o.valid, o.invalid, o.formatted, o.rejected_literals
        );
        println!("Known difference: Rust accepts x:6#+1FE, Makoto requires x:6#01FE");
    }
}
