//! Interpret the bounded caller's push_row from extracted instruction words.
//! Synthetic addresses separate the helper save area, caller headers, reused
//! receipt and eight backing stores. Stop at a growth BL before its effect.
#![forbid(unsafe_code)]
use std::io::{self, Read, Write};

const ENTRY: u64 = 0x10000701c;
const RETURN: u64 = 0x100000cb8 + 4 * 188;
const SP: u64 = 0x200000;
const HEAD: u64 = SP + 224;
const SLOT: u64 = SP + 416;
const WIDTH: usize = 65535;
const N: usize = 143;
const STRIDE: [usize; 8] = [1, 8, 8, 8, 8, 8, 8, 1];
type Words = [u32; N];
type Visits = [u64; N];
type Row = [u64; 8];

fn word(bytes: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(bytes[off..][..8].try_into().unwrap())
}

// Direct reference independent of the flag ladder and register assignments.
fn expected(slot: &[u8]) -> Row {
    let present = slot[16..20] != [0; 4];
    let same = present && slot[24..48] == slot[64..88];
    [
        slot[120] as u64,
        word(slot, 88),
        word(slot, 96),
        word(slot, 104),
        word(slot, 112),
        if present { word(slot, 48) } else { 0 },
        if present { word(slot, 56) } else { 0 },
        slot[121] as u64 + 2 * u64::from(present) + 4 * slot[0] as u64 + 8 * u64::from(same),
    ]
}

// A bit for each field's starting offset. Even an absent assessment
// causes two payload reads. Account/month mismatch stops the ladder.
fn read_mask(slot: &[u8]) -> u128 {
    let mut mask = 0u128;
    for i in [0, 16, 48, 56, 88, 96, 104, 112, 120, 121] {
        mask |= 1u128 << i;
    }
    if slot[16..20] != [0; 4] {
        for i in [24, 32, 40] {
            mask |= (1u128 << i) | (1u128 << (i + 40));
            if word(slot, i) != word(slot, i + 40) {
                break;
            }
        }
    }
    mask
}

struct Columns {
    headers: [u64; 24], // capacity, base, length, in caller order
    data: [Vec<u8>; 8],
}

impl Columns {
    fn new(cap: [usize; 8], lengths: [usize; 8], fill: u8) -> Self {
        let mut headers = [0; 24];
        for c in 0..8 {
            assert!(lengths[c] <= cap[c] && cap[c] <= WIDTH);
            headers[c * 3] = cap[c] as u64;
            headers[c * 3 + 1] = 0x_1_2000_0000 + 0x100100 * c as u64;
            headers[c * 3 + 2] = lengths[c] as u64;
        }
        Self {
            headers,
            data: std::array::from_fn(|c| vec![fill; cap[c] * STRIDE[c]]),
        }
    }

    fn clear(&mut self) {
        for h in self.headers.chunks_exact_mut(3) {
            h[2] = 0;
        }
    }
}

struct Call<'a> {
    x: [u64; 32], // XZR at 31, SP handled separately
    sp: u64,
    saved: [Option<u64>; 8],
    eq: bool,
    pc: usize,
    reads: u128,
    slot: &'a [u8],
    owner: &'a mut Columns,
    column: usize,
    pending: bool,
}

fn signed(w: u32, bits: u32) -> i64 {
    ((w << (32 - bits)) as i32 >> (32 - bits)) as i64
}

impl Call<'_> {
    fn load(&mut self, addr: u64, n: usize) -> u64 {
        if (HEAD..SLOT).contains(&addr) {
            assert!(n == 8 && addr % 8 == 0, "header load width");
            return self.owner.headers[((addr - HEAD) / 8) as usize];
        }
        let off = addr.checked_sub(SLOT).expect("below receipt") as usize;
        let size = match off {
            0 | 120 | 121 => 1,
            16 => 4,
            24..=112 if off % 8 == 0 => 8,
            _ => panic!("unknown receipt field"),
        };
        assert!(n == size, "receipt load width");
        let bit = 1u128 << off;
        assert!(self.reads & bit == 0, "repeated receipt read");
        self.reads |= bit;
        let mut bytes = [0; 8];
        bytes[..n].copy_from_slice(&self.slot[off..off + n]);
        u64::from_le_bytes(bytes)
    }

    // Every payload store is immediately checked against the current
    // length and original pointer, including width and capacity.
    fn store(&mut self, addr: u64, n: usize, value: u64) {
        let c = self.column;
        assert!(c < 8 && !self.pending, "payload order");
        let [cap, base, len] = self.owner.headers[c * 3..][..3].try_into().unwrap();
        assert!(len < cap, "full column");
        assert!(n == STRIDE[c], "payload width");
        let offset = len as usize * n;
        assert!(addr == base + offset as u64, "payload address");
        self.owner.data[c][offset..][..n].copy_from_slice(&value.to_le_bytes()[..n]);
        self.pending = true;
    }

    fn commit(&mut self, addr: u64, value: u64) {
        let c = self.column;
        assert!(
            self.pending && addr == HEAD + 24 * c as u64 + 16,
            "length address"
        );
        let len = &mut self.owner.headers[3 * c + 2];
        assert!(value == *len + 1, "length step");
        *len = value;
        self.pending = false;
        self.column += 1;
    }

    // Handle signed pre-index, offset and post-index pairs, with a
    // read-before-write check on each saved word.
    fn pair(&mut self, w: u32, d: usize, t: usize, base: u64) {
        let mode = w >> 23 & 3;
        let adjust = signed(w >> 15, 7) * 8;
        let next = base.wrapping_add_signed(adjust);
        let addr = if mode == 1 { base } else { next };
        assert!(
            addr >= SP - 64 && addr <= SP - 16 && addr % 8 == 0,
            "save range"
        );
        let first = ((addr - (SP - 64)) / 8) as usize;
        for (j, reg) in [d, t].into_iter().enumerate() {
            let cell = &mut self.saved[first + j];
            assert!(reg != 31, "save register");
            if w >> 22 & 1 == 0 {
                assert!(cell.replace(self.x[reg]).is_none(), "overlapping save");
            } else {
                self.x[reg] = cell.take().expect("restore source");
            }
        }
        if mode != 2 {
            assert!(w >> 5 & 31 == 31, "frame base");
            self.sp = next;
        }
    }

    fn execute(&mut self, code: &Words, visits: &mut Visits) -> Option<usize> {
        for _ in 0..N {
            let pc = self.pc;
            let w = *code.get(pc).expect("escaped pc");
            visits[pc] += 1;
            self.pc += 1;
            let d = (w & 31) as usize;
            let n = (w >> 5 & 31) as usize;
            let t = (w >> 10 & 31) as usize;
            let m = (w >> 16 & 31) as usize;
            let a = self.x[n];
            let b = self.x[m];
            let base = if n == 31 { self.sp } else { a };
            let imm = (w >> 10 & 4095) as u64;
            let value = match w >> 24 {
                0xa8 | 0xa9 if w >> 23 & 3 != 0 => {
                    self.pair(w, d, t, base);
                    continue;
                }
                0x91 if w & 0x00c00000 == 0 => base.wrapping_add(imm),
                0xaa if w & 0xffe0ffe0 == 0xaa0003e0 => b,
                0x39 | 0xb9 | 0xf9 if w >> 22 & 3 == 1 => {
                    let width = 1 << (w >> 30);
                    self.load(base.wrapping_add(imm * width), width as usize)
                }
                0xf9 if w >> 22 & 3 == 0 => {
                    self.commit(base.wrapping_add(8 * imm), self.x[d]);
                    continue;
                }
                0x38 | 0xf8 if matches!(w & 0xffe0fc00, 0x38206800 | 0xf8207800) => {
                    let width = 1 << (w >> 30);
                    self.store(
                        base.wrapping_add(b.wrapping_mul(width)),
                        width as usize,
                        self.x[d],
                    );
                    continue;
                }
                0xeb if w & 0xffe0fc1f == 0xeb00001f => {
                    self.eq = a == b;
                    continue;
                }
                0x71 if w & 0xffc0001f == 0x7100001f => {
                    self.eq = base as u32 == imm as u32;
                    continue;
                }
                0x1a | 0x9a if w & 0x7fe0ec00 == 0x1a800000 => {
                    let src = if self.eq ^ (w >> 12 & 1 != 0) { a } else { b };
                    if w >> 31 != 0 {
                        src
                    } else {
                        src as u32 as u64
                    }
                }
                0x52 if w & 0xffe00000 == 0x52800000 => (w >> 5 & 65535) as u64,
                0x2a if w & 0xffe08000 == 0x2a000000 => (a as u32 | ((b as u32) << t)) as u64,
                0x32 if w & 0xffc0fc00 == 0x32000000 => {
                    (a as u32 | 1u32.rotate_right(w >> 16 & 31)) as u64
                }
                0x54 if w & 30 == 0 => {
                    if self.eq ^ (w & 1 != 0) {
                        self.pc = (pc as i64 + signed(w >> 5, 19)) as usize;
                    }
                    continue;
                }
                0x34 | 0x35 => {
                    if (self.x[d] as u32 == 0) ^ (w >> 24 == 0x35) {
                        self.pc = (pc as i64 + signed(w >> 5, 19)) as usize;
                    }
                    continue;
                }
                _ if w >> 26 == 0b000101 => {
                    self.pc = (pc as i64 + signed(w, 26)) as usize;
                    continue;
                }
                _ if w >> 26 == 0b100101 => {
                    let c = self.column;
                    assert!(
                        c < 8 && !self.pending && self.x[0] == HEAD + c as u64 * 24,
                        "growth argument"
                    );
                    let target = ENTRY.wrapping_add_signed((pc as i64 + signed(w, 26)) * 4);
                    let expected = if STRIDE[c] == 1 {
                        0x10003a0f4
                    } else {
                        0x100039d40
                    };
                    assert!(target == expected, "growth target");
                    return Some(c);
                }
                0xd6 if w & 0xfffffc1f == 0xd65f0000 => {
                    assert!(self.x[n] == RETURN, "return target");
                    return None;
                }
                _ => panic!("unsupported push word"),
            };
            assert!(d != 31, "destination");
            self.x[d] = value;
        }
        panic!("exhausted fuel")
    }
}

fn push(
    code: &Words,
    visits: &mut Visits,
    owner: &mut Columns,
    slot: &[u8],
    state: u64,
    full: Option<usize>,
) {
    let mut x = std::array::from_fn(|i| state.rotate_left(i as u32) ^ (0x100000001 * i as u64));
    x[31] = 0;
    x[0] = HEAD;
    x[1] = SLOT;
    x[21] = state;
    x[24] = SLOT;
    x[29] = SP + 752;
    x[30] = RETURN;
    let mut headers = owner.headers;
    let mut call = Call {
        x,
        sp: SP,
        saved: [None; 8],
        eq: state & 1 != 0,
        pc: 0,
        reads: 0,
        slot,
        owner,
        column: 0,
        pending: false,
    };
    assert!(call.execute(code, visits) == full, "wrong exit");
    if full.is_none() {
        assert!(call.reads == read_mask(slot), "receipt footprint");
        assert!(call.sp == SP && call.saved == [None; 8], "frame restore");
        assert!(call.x[18..] == x[18..], "register restore");
    }
    let end = full.unwrap_or(8);
    assert!(call.column == end && !call.pending, "missing column");
    for (c, value) in expected(slot).into_iter().take(end).enumerate() {
        let n = STRIDE[c];
        let len = &mut headers[3 * c + 2];
        let off = *len as usize * n;
        assert!(
            owner.data[c][off..][..n] == value.to_le_bytes()[..n],
            "column {c}"
        );
        *len += 1;
    }
    assert!(owner.headers == headers, "wrong headers");
}

fn report(output: &mut impl Write, visits: &Visits) -> io::Result<()> {
    for count in visits {
        output.write_all(&count.to_le_bytes())?;
    }
    Ok(())
}

fn fixture(path: usize, bits: u8, poison: u8) -> [u8; 160] {
    let mut slot = [poison; 160];
    slot[0] = bits & 1;
    slot[120] = bits >> 1 & 1;
    slot[121] = bits >> 2 & 1;
    slot[16..20].copy_from_slice(&u32::from(path != 0).to_le_bytes());
    for (off, n) in [
        (64, 0x1234),
        (72, 9),
        (80, 17),
        (88, u64::MAX),
        (96, 42),
        (104, 1 << 63),
        (112, 0x1020304050607080),
    ] {
        slot[off..off + 8].copy_from_slice(&n.to_le_bytes());
    }
    if path != 0 {
        slot.copy_within(64..88, 24);
        if path < 4 {
            slot[16 + path * 8 + 7] ^= 0x80;
        }
        slot[48..56].copy_from_slice(&0x8877665544332211u64.to_le_bytes());
        slot[56..64].copy_from_slice(&0x0fedcba987654321u64.to_le_bytes());
    }
    slot
}

fn synthetic(code: &Words, output: &mut impl Write) -> io::Result<()> {
    let mut visits = [0; N];
    for path in 0..5 {
        for bits in 0..8 {
            for fill in [0, 0x5a, 0xa5, 0xff] {
                let slot = fixture(path, bits, fill);
                let mut cols = Columns::new(
                    std::array::from_fn(|c| c + 2),
                    std::array::from_fn(|c| c),
                    !fill,
                );
                push(code, &mut visits, &mut cols, &slot, word(&slot, 0), None);
            }
        }
    }
    report(output, &visits)?;
    let mut cold = [0; N];
    for path in 0..5 {
        for c in 0..8 {
            for len in [0, 3] {
                let slot = fixture(path, 7, 0xe3);
                let mut caps = [len + 1; 8];
                caps[c] = len;
                let mut cols = Columns::new(caps, [len; 8], 0x1c);
                push(code, &mut cold, &mut cols, &slot, word(&slot, 0), Some(c));
            }
        }
    }
    report(output, &cold)
}

fn replay(
    code: &Words,
    input: &mut impl Read,
    output: &mut impl Write,
    rows: usize,
) -> io::Result<()> {
    let cap = WIDTH.min(rows);
    let mut owners = [0xa5, 0x5a].map(|p| Columns::new([cap; 8], [0; 8], p));
    let mut visits = [[0; N]; 2];
    for start in (0..rows).step_by(WIDTH) {
        let len = (rows - start).min(WIDTH);
        let mut states = vec![0; len * 8];
        input.read_exact(&mut states)?;
        for j in 0..2 {
            owners[j].clear();
            let mut slot = [0; 160];
            for state in states.chunks_exact(8) {
                input.read_exact(&mut slot)?;
                push(
                    code,
                    &mut visits[j],
                    &mut owners[j],
                    &slot,
                    word(state, 0),
                    None,
                );
            }
        }
        for (c, n) in STRIDE.iter().enumerate() {
            assert!(
                owners[0].headers[3 * c + 2] == len as u64
                    && owners[1].headers[3 * c + 2] == len as u64
            );
            let mut expected = vec![0; len * n];
            input.read_exact(&mut expected)?;
            for owner in &owners {
                assert!(owner.data[c][..len * n] == expected, "live column");
            }
            output.write_all(&owners[0].data[c][..len * n])?;
        }
    }
    input.read_exact(&mut [0; 124 * 8])?;
    assert_eq!(visits[0], visits[1]);
    report(output, &visits[0])
}

fn main() -> io::Result<()> {
    let mut input = io::BufReader::new(io::stdin().lock());
    let mut bytes = [0; N * 4];
    input.read_exact(&mut bytes)?;
    let code = std::array::from_fn(|i| u32::from_le_bytes(bytes[4 * i..][..4].try_into().unwrap()));
    let mut output = io::BufWriter::new(io::stdout().lock());
    synthetic(&code, &mut output)?;
    if let Some(trace) = std::env::args_os().nth(1) {
        let mut rows = io::BufReader::new(std::fs::File::open(trace)?);
        for count in [1_000_000, 1, WIDTH - 1, WIDTH, WIDTH + 1] {
            replay(&code, &mut rows, &mut output, count)?;
        }
        assert_eq!(rows.read(&mut [0])?, 0);
    }
    assert_eq!(input.read(&mut [0])?, 0);
    output.flush()
}
