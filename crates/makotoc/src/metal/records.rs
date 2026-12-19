//! Specialize the handoff between a fixed-size producer and a device writer.
//! The caller supplies the packing and reservation policy. Only the latter
//! knows where each record may be written, or when to skip one.
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Layout {
    rows: usize,
    words: usize,
}

impl Layout {
    pub(super) fn parse(shape: &str) -> Option<Self> {
        let (rows, words) = shape.split_once('x')?;
        let rows = rows.parse::<usize>().ok()?;
        let words = words.parse::<usize>().ok()?;
        (rows > 0 && words > 0 && rows.checked_mul(words)? <= 64).then_some(Self { rows, words })
    }

    /// The exact extent is part of the Metal signature. Keep one reserve
    /// and its conditional stores together, even when destinations alias.
    pub(super) fn append(self, source: &mut String) {
        let n = self.rows * self.words;
        writeln!(source, "\ntemplate<class Sink>\nstatic inline __attribute__((always_inline)) void mk_store_records(thread const uint (&words)[{n}], thread Sink &sink) {{").unwrap();
        for i in 0..self.rows {
            let offset = i * self.words;
            writeln!(
                source,
                "    device uint *dst{i} = sink.reserve(words + {offset}u, {i}u);"
            )
            .unwrap();
            writeln!(source, "    if (dst{i} != nullptr) {{").unwrap();
            for j in 0..self.words {
                writeln!(source, "        dst{i}[{j}] = words[{}];", offset + j).unwrap();
            }
            source.push_str("    }\n");
        }
        source.push_str("}\n");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checks_total_length_and_preserves_record_order() {
        for s in [
            "",
            "2x3x4",
            "-2x1",
            "0x2",
            "2x0",
            "3x22",
            "18446744073709551615x2",
        ] {
            assert_eq!(Layout::parse(s), None);
        }
        assert!(Layout::parse("8x8").is_some());
        let mut src = String::new();
        Layout::parse("2x3").unwrap().append(&mut src);
        assert!(src.contains("(&words)[6]"));
        assert_eq!(src.matches("sink.reserve").count(), 2);
        assert_eq!(src.matches(" = words[").count(), 6);
        assert!(
            src.find("dst0[2] = words[2]").unwrap()
                < src.find("sink.reserve(words + 3u, 1u)").unwrap()
        );
        assert!(src.contains("dst1[2] = words[5]"));
    }
}
