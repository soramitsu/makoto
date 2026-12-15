//! Small interpreter for the measured Darwin AArch64 receipt generator.
//! Instruction words and literal bytes come from stdin. No native code
//! from the measured image is loaded, linked, or executed.
#![forbid(unsafe_code)]
use std::io::{self, Read, Write};

const START: u64 = 0x1000037a0;
const EXIT: u64 = 0x1000039b4;
const DATA: u64 = 0x10004a6d0;
const SP: u64 = 0x100000;
const OUTPUT: u64 = 0x200000;
const WORDS: usize = ((EXIT - START) / 4) as usize;
const ROWS: u64 = 1_000_000;

struct Cpu {
    pc: u64,
    x: [u64; 32], // slot 31 is XZR, addresses use SP
    q: [u128; 32],
    zero: bool,
    carry: bool,
    literals: [u8; 48],
    stack: [u8; 1048],
    // Loads cannot read receipts. Only the current slot is writable.
    cursor: u64,
    written: usize,
    row: [u8; 160],
}

fn signed(v: u32, width: u32) -> i64 {
    ((v << (32 - width)) as i32 >> (32 - width)) as i64
}

// ORR immediate from XZR, for the repeated 2- and 4-bit elements here.
fn mask(w: u32) -> u64 {
    let (period, bits) = match (w >> 10) & 63 {
        57 => (4, 3u64),
        60 => (2, 1u64),
        _ => panic!("unexpected logical immediate"),
    };
    let repeated = bits * (u64::MAX / ((1 << period) - 1));
    repeated.rotate_right((w >> 16) & 63)
}

impl Cpu {
    fn base(&self, n: usize) -> u64 {
        if n == 31 {
            SP
        } else {
            self.x[n]
        }
    }

    fn compare(&mut self, a: u64, b: u64) {
        self.carry = a >= b;
        self.zero = a == b;
    }

    fn condition(&self, cond: u32) -> bool {
        match cond {
            0 => self.zero,
            8 => self.carry && !self.zero,
            9 => !self.carry || self.zero,
            _ => panic!("unsupported condition"),
        }
    }

    fn load<const N: usize>(&self, addr: u64) -> [u8; N] {
        let bytes = if let Some(i) = addr.checked_sub(DATA) {
            &self.literals[i as usize..]
        } else {
            &self.stack[addr.checked_sub(SP).unwrap() as usize..]
        };
        bytes[..N].try_into().unwrap()
    }

    fn store(&mut self, addr: u64, bytes: &[u8]) {
        let n = bytes.len();
        if addr >= OUTPUT {
            // Enforce exact ordered coverage and reject writes into padding.
            assert_eq!(addr, self.cursor + self.written as u64, "store address");
            let end = self.written + n;
            assert!(end <= 154);
            self.row[self.written..end].copy_from_slice(bytes);
            self.written = end;
        } else {
            let i = addr.checked_sub(SP).unwrap() as usize;
            self.stack[i..i + n].copy_from_slice(bytes);
        }
    }

    fn step(&mut self, w: u32) {
        let pc = self.pc;
        self.pc += 4;
        let d = (w & 31) as usize;
        let n = ((w >> 5) & 31) as usize;
        let m = ((w >> 16) & 31) as usize;
        let a = ((w >> 10) & 31) as usize;
        let shift = (w >> 10) & 63;
        let imm12 = ((w >> 10) & 4095) as u64;
        let lhs = self.x[n];
        let rhs = self.x[m];
        let tag = w >> 24;
        let value = match tag {
            0x52 | 0x72 | 0xd2 | 0xf2 if w & 0x00800000 != 0 => {
                let pos = ((w >> 21) & 3) * 16;
                let narrow = w >> 31 == 0;
                assert!(!narrow || pos < 32);
                let keep = if w & (1 << 29) == 0 { 0 } else { self.x[d] };
                let imm = ((w >> 5) & 65535) as u64;
                let moved = (keep & !(65535u64 << pos)) | (imm << pos);
                if narrow {
                    moved & 0xffffffff
                } else {
                    moved
                }
            }
            0xaa if w & 0xffe0ffe0 == 0xaa0003e0 => rhs,
            0xb2 if w & 0xffc003e0 == 0xb20003e0 => mask(w),
            0x4f if w & 0xfff8fc00 == 0x4f00e400 => {
                let byte = (((w >> 16) & 7) << 5) | ((w >> 5) & 31);
                self.q[d] = u128::from_le_bytes([byte as u8; 16]);
                return;
            }
            _ if w & 0x9f000000 == 0x90000000 => {
                let pages = ((w >> 5 & 0x7ffff) << 2) | ((w >> 29) & 3);
                (pc & !4095).wrapping_add_signed(signed(pages, 21) << 12)
            }
            0x91 if w & 0xffc00000 == 0x91000000 => self.base(n).wrapping_add(imm12),
            0xf1 if w & 0xffc00000 == 0xf1000000 => {
                self.compare(self.base(n), imm12);
                self.base(n).wrapping_sub(imm12)
            }
            0x8b if w & 0xffe00000 == 0x8b000000 => lhs.wrapping_add(rhs << shift),
            0xcb if w & 0xffe0fc00 == 0xcb000000 => lhs.wrapping_sub(rhs),
            0xeb if w & 0xffe0fc1f == 0xeb00001f => {
                self.compare(lhs, rhs);
                return;
            }
            0xca if w & 0xffe00000 == 0xca000000 => lhs ^ (rhs << shift),
            0xca if w & 0xffe00000 == 0xca400000 => lhs ^ (rhs >> shift),
            0x9b if w & 0xffe0fc00 == 0x9b007c00 => lhs.wrapping_mul(rhs),
            0x9b if w & 0xffe0fc00 == 0x9bc07c00 => ((lhs as u128 * rhs as u128) >> 64) as u64,
            0x9b if w & 0xffe08000 == 0x9b008000 => self.x[a].wrapping_sub(lhs.wrapping_mul(rhs)),
            0x9a if w & 0xffe0fc00 == 0x9ac00800 => lhs.checked_div(rhs).unwrap_or(0),
            0x9a if w & 0xffe00c00 == 0x9a800000 => {
                if self.condition(w >> 12 & 15) {
                    lhs
                } else {
                    rhs
                }
            }
            0xd3 if w & 0xffc00000 == 0xd3400000 => {
                let r = w >> 16 & 63;
                if shift == 63 {
                    lhs >> r
                } else {
                    assert_eq!(shift + 1, r);
                    lhs << (64 - r)
                }
            }
            0x93 if w & 0xffe00000 == 0x93c00000 && n == m => lhs.rotate_right(shift),
            0x3d if w & 0xffc00000 == 0x3dc00000 => {
                self.q[d] = u128::from_le_bytes(self.load(self.base(n) + 16 * imm12));
                return;
            }
            0xf9 if w & 0xffc00000 == 0xf9000000 => {
                self.store(self.base(n) + 8 * imm12, &self.x[d].to_le_bytes());
                return;
            }
            0xf9 if w & 0xffc00000 == 0xf9400000 => {
                u64::from_le_bytes(self.load(self.base(n) + 8 * imm12))
            }
            0xf8 if w & 0xffe0fc00 == 0xf8607800 => {
                u64::from_le_bytes(self.load(self.base(n) + 8 * rhs))
            }
            0xf8 | 0x38 | 0x3c
                if matches!(w & 0xffe00c00, 0xf8000000 | 0x38000000 | 0x3c800000) =>
            {
                let addr = self.base(n).wrapping_add_signed(signed(w >> 12, 9));
                match tag {
                    0x38 => self.store(addr, &[self.x[d] as u8]),
                    0xf8 => self.store(addr, &self.x[d].to_le_bytes()),
                    _ => self.store(addr, &self.q[d].to_le_bytes()),
                }
                return;
            }
            0xad | 0xac if matches!(w & 0xffc00000, 0xad000000 | 0xad400000 | 0xac800000) => {
                let off = signed(w >> 15, 7) * 16;
                let base = self.base(n);
                let addr = if tag == 0xac {
                    base
                } else {
                    base.wrapping_add_signed(off)
                };
                if w & (1 << 22) == 0 {
                    self.store(addr, &self.q[d].to_le_bytes());
                    self.store(addr + 16, &self.q[a].to_le_bytes());
                } else {
                    self.q[d] = u128::from_le_bytes(self.load(addr));
                    self.q[a] = u128::from_le_bytes(self.load(addr + 16));
                }
                if tag == 0xac {
                    assert_ne!(n, 31);
                    self.x[n] = base.wrapping_add_signed(off);
                }
                return;
            }
            _ if w & 0xfc000000 == 0x14000000 => {
                self.pc = pc.wrapping_add_signed(signed(w, 26) * 4);
                return;
            }
            0x54 if w & 16 == 0 => {
                if self.condition(w & 15) {
                    self.pc = pc.wrapping_add_signed(signed(w >> 5, 19) * 4);
                }
                return;
            }
            0xb4 => {
                if self.x[d] == 0 {
                    self.pc = pc.wrapping_add_signed(signed(w >> 5, 19) * 4);
                }
                return;
            }
            _ => panic!("unsupported word {w:08x} at {pc:x}"),
        };
        assert_ne!(d, 31);
        self.x[d] = value;
    }
}

fn main() -> io::Result<()> {
    let mut image = [0u8; WORDS * 4];
    let mut literals = [0u8; 48];
    let mut input = io::stdin().lock();
    input.read_exact(&mut image)?;
    input.read_exact(&mut literals)?;
    assert_eq!(input.read(&mut [0u8])?, 0);
    let code: [u32; WORDS] =
        std::array::from_fn(|i| u32::from_le_bytes(image[4 * i..4 * i + 4].try_into().unwrap()));
    let mut cpu = Cpu {
        pc: START,
        x: [0; 32],
        q: [0; 32],
        carry: false,
        zero: false,
        literals,
        stack: std::array::from_fn(|i| (i as u8).wrapping_mul(13) ^ 0xa5),
        cursor: OUTPUT,
        written: 0,
        row: [0; 160],
    };
    cpu.x[0] = OUTPUT;
    cpu.x[19] = 0x1122334455667788;
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut visits = [0u64; WORDS];
    // Emit the physical slot and post-draw RNG state for each iteration.
    // Mutation controls use only the first 64 rows and omit the trailer.
    let sample = std::env::args().nth(1).as_deref() == Some("--sample");
    for i in 0..ROWS {
        cpu.row.fill(i as u8 ^ 0xd3);
        let mut fuel = WORDS;
        loop {
            assert!(fuel != 0);
            fuel -= 1;
            let pc = cpu.pc;
            assert!((START..EXIT).contains(&pc) && pc % 4 == 0, "branch target");
            let index = ((pc - START) / 4) as usize;
            visits[index] += 1;
            cpu.step(code[index]);
            // End each row only after the branch testing SUBS x2.
            if pc == 0x100003904 {
                break;
            }
        }
        assert_eq!(cpu.written, 154);
        assert_eq!(cpu.x[22], OUTPUT);
        assert_eq!(cpu.x[8], ROWS);
        assert_eq!(cpu.x[2], ROWS - (i + 1), "row counter");
        assert_eq!(cpu.pc, if i + 1 == ROWS { EXIT } else { 0x100003908 });
        cpu.cursor += 160;
        cpu.written = 0;
        assert_eq!(cpu.x[10], cpu.cursor + 122, "output cursor");
        output.write_all(&cpu.row)?;
        output.write_all(&cpu.x[3].to_le_bytes())?;
        if sample && i == 63 {
            return output.flush();
        }
    }
    for visits in visits {
        output.write_all(&visits.to_le_bytes())?;
    }
    output.write_all(&cpu.stack)?;
    output.flush()
}
