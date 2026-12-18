//! Replay the bounded generator's two disjoint ARM64 ranges. Only the
//! locally compiled interpreter executes. Registers and stack addresses
//! are synthetic. A direct reference uses ordinary unsigned remainders.
#![forbid(unsafe_code)]
use std::io::{self, Read, Write};

const BASE: u64 = 0x100000cb8;
const TABLE: u64 = 0x10003ea20;
const SP: u64 = 0x200000;
const WIDTH: usize = 65535;
const MONTH: u64 = 1_793_530_800_000;
const RATES: [u64; 5] = [100, 200, 300, 500, 1000];
const SEED: u64 = 0x0123456789abcdef;
const SIZE: usize = 113;

struct Image {
    code: [u32; SIZE],
    literals: [u8; 96],
}

struct Cpu {
    pc: u64,
    x: [u64; 32], // XZR in slot 31, SP for address calculations
    q: [u128; 32],
    ls: bool,
    frame: [u8; 768],
    touched: [bool; 768],
    visits: [u64; SIZE],
}

fn signed(value: u32, width: u32) -> i64 {
    ((value << (32 - width)) as i32 >> (32 - width)) as i64
}

// ORR Rd, XZR, #mask with two- and four-bit repeating elements.
fn mask(w: u32) -> u64 {
    let (period, ones) = match (w >> 10) & 63 {
        57 => (4, 3),
        60 => (2, 1),
        _ => panic!("unsupported logical immediate"),
    };
    ((u64::MAX / ((1 << period) - 1)) * ones).rotate_right((w >> 16) & 63)
}

impl Cpu {
    fn load<const N: usize>(&self, image: &Image, p: u64) -> [u8; N] {
        if let Some(i) = p.checked_sub(TABLE) {
            return image.literals[i as usize..][..N].try_into().unwrap();
        }
        let i = p.checked_sub(SP).unwrap() as usize;
        assert!(
            (i >= 32 && i + N <= 128)
                || (i >= 608 && i + N <= 648 && self.touched[i..i + N].iter().all(|&b| b)),
            "uninitialized or unexpected read"
        );
        self.frame[i..i + N].try_into().unwrap()
    }

    fn store(&mut self, p: u64, data: &[u8]) {
        let i = p.checked_sub(SP).unwrap() as usize;
        let end = i + data.len();
        assert!(self.touched[i..end].iter().all(|&x| !x), "store overlap");
        self.touched[i..end].fill(true);
        self.frame[i..end].copy_from_slice(data);
    }

    fn step(&mut self, image: &Image, w: u32) {
        let pc = self.pc;
        self.pc += 4;
        let d = (w & 31) as usize;
        let n = (w >> 5 & 31) as usize;
        let m = (w >> 16 & 31) as usize;
        let a = (w >> 10 & 31) as usize;
        let shift = w >> 10 & 63;
        let imm = (w >> 10 & 4095) as u64;
        let l = self.x[n];
        let r = self.x[m];
        let base = if n == 31 { SP } else { l };
        let tag = w >> 24;
        let value = match tag {
            0x52 | 0xd2 | 0xf2 if w & 0x00800000 != 0 => {
                let pos = (w >> 21 & 3) * 16;
                assert!(tag != 0x52 || pos < 32);
                let old = if tag == 0xf2 { self.x[d] } else { 0 };
                (old & !(65535u64 << pos)) | (((w >> 5 & 65535) as u64) << pos)
            }
            0xaa if w & 0xffe0ffe0 == 0xaa0003e0 => r,
            0xb2 if w & 0xffc003e0 == 0xb20003e0 => mask(w),
            0x4f if w & 0xfff8fc00 == 0x4f00e400 => {
                let byte = ((w >> 16 & 7) << 5) | (w >> 5 & 31);
                self.q[d] = u128::from_le_bytes([byte as u8; 16]);
                return;
            }
            _ if w & 0x9f000000 == 0x90000000 => {
                let pages = ((w >> 5 & 0x7ffff) << 2) | (w >> 29 & 3);
                (pc & !4095).wrapping_add_signed(signed(pages, 21) << 12)
            }
            0x91 if w & 0xffc00000 == 0x91000000 => base.wrapping_add(imm),
            0xd1 if w & 0xffc00000 == 0xd1000000 => base.wrapping_sub(imm),
            0x8b if w & 0xffe00000 == 0x8b000000 => l.wrapping_add(r << shift),
            0xcb if w & 0xffe0fc00 == 0xcb000000 => l.wrapping_sub(r),
            0xeb if w & 0xffe0fc1f == 0xeb00001f => {
                self.ls = l <= r;
                return;
            }
            0xca if w & 0xffe00000 == 0xca000000 => l ^ (r << shift),
            0xca if w & 0xffe00000 == 0xca400000 => l ^ (r >> shift),
            0x9b if w & 0xffe0fc00 == 0x9b007c00 => l.wrapping_mul(r),
            0x9b if w & 0xffe0fc00 == 0x9bc07c00 => ((l as u128 * r as u128) >> 64) as u64,
            0x9b if w & 0xffe08000 == 0x9b008000 => self.x[a].wrapping_sub(l.wrapping_mul(r)),
            0x9a if w & 0xffe0fc00 == 0x9ac00800 => {
                assert_ne!(r, 0, "zero divisor");
                l / r
            }
            0x9a if w & 0xffe00c00 == 0x9a800000 => {
                let test = match w >> 12 & 15 {
                    8 => !self.ls,
                    9 => self.ls,
                    _ => panic!("unsupported select"),
                };
                if test {
                    l
                } else {
                    r
                }
            }
            0xd3 if w & 0xffc00000 == 0xd3400000 => {
                let rot = w >> 16 & 63;
                if shift == 63 {
                    l >> rot
                } else {
                    assert_eq!(shift + 1, rot);
                    l << (64 - rot)
                }
            }
            0x93 if w & 0xffe00000 == 0x93c00000 && n == m => l.rotate_right(shift),
            0x3d if w & 0xffc00000 == 0x3dc00000 => {
                self.q[d] = u128::from_le_bytes(self.load(image, base + 16 * imm));
                return;
            }
            0x3d if w & 0xffc00000 == 0x3d800000 => {
                self.store(base + 16 * imm, &self.q[d].to_le_bytes());
                return;
            }
            0x79 if w & 0xffc00000 == 0x79000000 => {
                self.store(base + 2 * imm, &(self.x[d] as u16).to_le_bytes());
                return;
            }
            0xf9 if w & 0xffc00000 == 0xf9000000 => {
                self.store(base + 8 * imm, &self.x[d].to_le_bytes());
                return;
            }
            0xf8 if w & 0xffe0fc00 == 0xf8607800 => {
                assert!(r < 5, "tariff index");
                u64::from_le_bytes(self.load(image, base + 8 * r))
            }
            0xf8 | 0x3c if matches!(w & 0xffe00c00, 0xf8000000 | 0x3c800000) => {
                let addr = base.wrapping_add_signed(signed(w >> 12, 9));
                if tag == 0x3c {
                    self.store(addr, &self.q[d].to_le_bytes());
                } else {
                    self.store(addr, &self.x[d].to_le_bytes());
                }
                return;
            }
            0xa9 if w & 0xffc00000 == 0xa9000000 => {
                let addr = base.wrapping_add_signed(signed(w >> 15, 7) * 8);
                self.store(addr, &self.x[d].to_le_bytes());
                self.store(addr + 8, &self.x[a].to_le_bytes());
                return;
            }
            0xad if w & 0xff800000 == 0xad000000 => {
                let addr = base.wrapping_add_signed(signed(w >> 15, 7) * 16);
                if w & (1 << 22) == 0 {
                    self.store(addr, &self.q[d].to_le_bytes());
                    self.store(addr + 16, &self.q[a].to_le_bytes());
                } else {
                    self.q[d] = u128::from_le_bytes(self.load(image, addr));
                    self.q[a] = u128::from_le_bytes(self.load(image, addr + 16));
                }
                return;
            }
            _ if w & 0xfc000000 == 0x14000000 => {
                self.pc = pc.wrapping_add_signed(signed(w, 26) * 4);
                return;
            }
            0x54 if w & 16 == 0 => {
                let take = match w & 15 {
                    8 => !self.ls,
                    9 => self.ls,
                    _ => panic!("unsupported branch"),
                };
                if take {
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

    fn block(&mut self, image: &Image, first: usize, end: usize, start: usize) {
        let from = BASE + 4 * first as u64;
        let until = BASE + 4 * end as u64;
        self.pc = from;
        self.touched.fill(false);
        let mut fuel = end - first;
        while self.pc != until {
            assert!(fuel > 0 && (from..until).contains(&self.pc), "escaped pc");
            fuel -= 1;
            let i = start + ((self.pc - from) / 4) as usize;
            self.visits[i] += 1;
            self.step(image, image.code[i]);
        }
    }

    fn new(image: &Image, seed: u64, poison: u8) -> Self {
        let mut cpu = Self {
            x: [0; 32],
            q: [0; 32],
            pc: 0,
            ls: false,
            frame: std::array::from_fn(|i| (i as u8).wrapping_mul(17) ^ poison),
            touched: [false; 768],
            visits: [0; SIZE],
        };
        cpu.x[21] = seed;
        cpu.x[29] = SP + 752;
        cpu.block(image, 53, 82, 0);
        assert!(
            cpu.touched
                .iter()
                .enumerate()
                .all(|(i, &b)| b == (32..128).contains(&i)),
            "setup footprint"
        );
        cpu
    }

    fn emit(&mut self, image: &Image, i: usize, poison: u8) {
        // Exercise distinct volatile register contents before each row.
        // The stack slot is reused. Neither push_row nor the adapter is
        // executed here. Their register and scratch effects are assumed.
        let byte = poison ^ i as u8;
        self.x[..18].fill(u64::from_le_bytes([byte; 8]));
        self.q.fill(u128::from_le_bytes([byte; 16]));
        self.ls = byte & 1 != 0;
        self.block(image, 101, 185, 29);
    }

    fn slot(&self) -> &[u8] {
        &self.frame[416..576]
    }
}

// Direct reference, using remainders without the compiler's reciprocal
// multipliers, high halves or rotates. History supplies only the physical
// bytes of inactive payloads and padding, never a value used for totals.
#[derive(Default)]
struct Reference {
    state: u64,
    decisions: [u64; 4],
    sums: [u64; 7],
}

impl Reference {
    fn draw(&mut self) -> u64 {
        self.state ^= self.state >> 12;
        self.state ^= self.state << 25;
        self.state ^= self.state >> 27;
        self.state.wrapping_mul(0x2545f4914f6cdd1d)
    }

    fn next(&mut self) -> [u64; 8] {
        if self.draw() % 5 != 0 {
            let n = 1 + self.draw() % 3;
            let f = if self.draw() % 3 == 0 { 0 } else { n * 10 };
            self.decisions[0] += 1;
            self.decisions[3] += u64::from(f == 0);
            self.sums[4] += 1;
            self.sums[5] += n;
            self.sums[6] += f;
            [1, f, f, 0, n, n, f, 11]
        } else {
            let s = RATES[(self.draw() % 5) as usize];
            let c = if self.draw() % 10 == 0 {
                self.decisions[2] += 1;
                self.draw() % s
            } else {
                s
            };
            self.decisions[1] += 1;
            self.sums[0] += 1;
            self.sums[1] += s;
            self.sums[2] += c;
            self.sums[3] += s - c;
            [0, s, c, s - c, 0, 0, 0, 4]
        }
    }
}

fn words(target: &mut [u8], values: &[u64]) {
    for (bytes, value) in target.chunks_exact_mut(8).zip(values) {
        bytes.copy_from_slice(&value.to_le_bytes());
    }
}

fn update(slot: &mut [u8; 160], row: [u64; 8]) {
    let [kind, s, c, w, n, ac, af, _] = row;
    words(slot, &[1 - kind]);
    if kind != 0 {
        words(&mut slot[16..], &[1, 7, MONTH, 1, ac, af]);
        slot[122..154].fill(9);
    } else {
        words(&mut slot[8..], &[MONTH + 1, 0]);
    }
    words(&mut slot[64..], &[7, MONTH, 1, s, c, w, n]);
    slot[120..122].fill(kind as u8);
}

fn project(slot: &[u8]) -> [u64; 8] {
    let field = |i: usize| u64::from_le_bytes(slot[i..i + 8].try_into().unwrap());
    let present = u32::from_le_bytes(slot[16..20].try_into().unwrap()) != 0;
    let same = present && slot[24..48] == slot[64..88];
    let flags = slot[121] | (u8::from(present) << 1) | (slot[0] << 2) | (u8::from(same) << 3);
    [
        slot[120] as u64,
        field(88),
        field(96),
        field(104),
        field(112),
        if present { field(48) } else { 0 },
        if present { field(56) } else { 0 },
        flags as u64,
    ]
}

fn footprint(payment: bool) -> [bool; 768] {
    let mut expected = [false; 768];
    if payment {
        expected[416..424].fill(true);
        expected[432..570].fill(true);
    } else {
        expected[416..440].fill(true);
        expected[480..538].fill(true);
        expected[608..648].fill(true);
    }
    expected
}

fn replay(image: &Image, seed: u64, rows: usize, output: &mut impl Write) -> io::Result<()> {
    let patterns = [0xa5, 0x5a];
    let mut cpus = patterns.map(|p| Cpu::new(image, seed, p));
    let mut slots: [[u8; 160]; 2] = std::array::from_fn(|i| cpus[i].slot().try_into().unwrap());
    let mut reference = Reference {
        state: seed,
        ..Reference::default()
    };
    let masks = [footprint(false), footprint(true)];
    let mut rates = [0u8; 40];
    words(&mut rates, &RATES);
    for start in (0..rows).step_by(WIDTH) {
        let len = WIDTH.min(rows - start);
        let mut states = Vec::with_capacity(len * 8);
        let mut columns = [1, 8, 8, 8, 8, 8, 8, 1].map(|w| Vec::with_capacity(w * len));
        let mut receipts = [(); 2].map(|_| Vec::with_capacity(160 * len));
        for i in start..start + len {
            let row = reference.next();
            for j in 0..2 {
                let cpu = &mut cpus[j];
                cpu.emit(image, i, patterns[j]);
                assert_eq!(cpu.x[21], reference.state, "state at row {i}");
                assert!(
                    cpu.touched == masks[row[0] as usize],
                    "store footprint at row {i}"
                );
                if row[0] == 0 {
                    assert_eq!(cpu.frame[608..648], rates, "tariff at row {i}");
                }
                update(&mut slots[j], row);
                assert!(cpu.slot() == slots[j], "slot at row {i}");
                assert_eq!(project(cpu.slot()), row, "projection at row {i}");
                receipts[j].extend_from_slice(cpu.slot());
            }
            states.extend_from_slice(&cpus[0].x[21].to_le_bytes());
            for (j, value) in project(cpus[0].slot()).into_iter().enumerate() {
                let n = if j == 0 || j == 7 { 1 } else { 8 };
                columns[j].extend_from_slice(&value.to_le_bytes()[..n]);
            }
        }
        output.write_all(&states)?;
        for buf in receipts.iter().chain(&columns) {
            output.write_all(buf)?;
        }
    }
    assert_eq!(cpus[0].visits, cpus[1].visits);
    for x in cpus[0]
        .visits
        .into_iter()
        .chain(reference.decisions)
        .chain(reference.sums)
    {
        output.write_all(&x.to_le_bytes())?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut bytes = [0u8; SIZE * 4];
    input.read_exact(&mut bytes)?;
    let code =
        std::array::from_fn(|i| u32::from_le_bytes(bytes[4 * i..4 * i + 4].try_into().unwrap()));
    let mut literals = [0u8; 96];
    input.read_exact(&mut literals)?;
    assert_eq!(input.read(&mut [0u8])?, 0);
    let image = Image { code, literals };
    let mut output = io::BufWriter::new(io::stdout().lock());
    if std::env::args().nth(1).as_deref() == Some("--sample") {
        replay(&image, SEED, 64, &mut output)?;
    } else {
        for (seed, rows) in [
            (SEED, 1_000_000),
            (0, 1),
            (1, WIDTH - 1),
            (1 << 63, WIDTH),
            (u64::MAX, WIDTH + 1),
        ] {
            replay(&image, seed, rows, &mut output)?;
        }
    }
    output.flush()
}
