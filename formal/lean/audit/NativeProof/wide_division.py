"""Check the compiled Makoto emitter against the WideDivision arithmetic model.

From a trusted checkout run with --mutations. Build the production front end
and back end offline. No generated C is executed. Check selected compiler
outputs structurally, then run Lean on the model with additional definitional
equalities and theorem applications. C semantics, the C compiler and the
mapping between statements and formulas remain trusted.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
MODEL = HERE.parent / "WideDivision.lean"
OPS = {"none": (), "div": ("div",), "rem": ("rem",), "pair": ("div", "rem")}


def observe(work):
    """Link the observer with exactly the libraries produced by this Cargo command."""
    cmd = ["cargo", "build", "--locked", "--offline", "--message-format=json",
           "-p", "makoto-front", "-p", "makoto-cgen"]
    libraries = {}
    for line in subprocess.check_output(cmd, cwd=ROOT, text=True).splitlines():
        row = json.loads(line)
        if row["reason"] != "compiler-artifact":
            continue
        name = row["target"]["name"]
        if name in ("makoto_front", "makoto_cgen"):
            [path] = [Path(f) for f in row["filenames"] if f.endswith(".rlib")]
            if name in libraries:
                raise ValueError(f"ambiguous library {name}")
            libraries[name] = path
    exe = work / "observe"
    cmd = ["rustc", "--edition=2021", "-Dwarnings", str(HERE / "wide_division.rs"),
           "-L", f"dependency={libraries['makoto_cgen'].parent / 'deps'}", "-o", str(exe)]
    for name in ("makoto_front", "makoto_cgen"):
        cmd += ["--extern", f"{name}={libraries[name]}"]
    subprocess.run(cmd, cwd=ROOT, check=True)
    subprocess.run([exe], cwd=work, check=True)
    files = {p.stem: p.read_bytes().decode("ascii") for p in work.glob("*.c")}
    expected = {f"{ty}-{op}-{mode}" for ty in ["i128", "u128"] for op in OPS
                for mode in ["Checked", "Release"]}
    if files.keys() != expected:
        raise ValueError("wrong translation unit inventory")
    return files


# Reconstruct the statement sequence in execution order. The same widths,
# first normalization step and correction count parameterize the Lean checks.
RADIX, WORD, BITS = 32, 64, 128
START, CORRECTIONS = 16, 2
LARGE = WORD + RADIX
SIGN = BITS - 1
U = f"mk_u{BITS}"
D = f"uint{RADIX}_t"
W = f"uint{WORD}_t"


def division():
    correction = f"if (r >> {SIGN}) {{ --digit; r += d; }}"
    return f"""
static inline {U} mk_w_udiv({U} n, {U} d) {{
    if (d > (n >> 1)) return n >= d;
    if (d <= UINT{RADIX}_MAX) {{
        {W} high = ({W})(n >> {WORD}), divisor = ({W})d;
        {W} mid = ((high % divisor) << {RADIX}) | ({D})(n >> {RADIX});
        {W} low = ((mid % divisor) << {RADIX}) | ({D})n;
        return (({U})(high / divisor) << {WORD}) | (({U})(mid / divisor) << {RADIX}) | (low / divisor);
    }}
    if (d >> {LARGE}) {{
        {W} q = ({W})(n >> {WORD}) / ({W})(d >> {WORD});
        {U} r = n - d * q;
        if (r >= d) --q;
        return q;
    }}
    int first = n >> {LARGE} ? {RADIX} : 0;
    {W} high = ({W})(n >> (first + {RADIX}));
    {U} q = 0, r = high;
    unsigned shift = {WORD};
    if (!(d >> {WORD})) {{
        q = high / ({W})d;
        r = high % ({W})d;
        shift = {RADIX};
    }}
    {W} top = ({W})(d >> (shift - {RADIX}));
    for (unsigned step = {START}; step; step >>= 1) {{
        if (!(top >> ({WORD} - step))) {{ top <<= step; shift -= step; }}
    }}
    {W} den = top >> {RADIX};
    for (int i = {RADIX}; i >= 0; i -= {RADIX}) {{
        if (i > first) continue;
        r = (r << {RADIX}) | ({D})(n >> i);
        {W} digit = ({W})(r >> shift) / den;
        r -= digit * d;
        {" ".join([correction] * CORRECTIONS)}
        q = (q << {RADIX}) | digit;
    }}
    return q;
}}
static inline {U} mk_w_quotient({U} a, {U} b, int is_signed) {{
    int negative_a = is_signed && (a >> {SIGN}), negative_b = is_signed && (b >> {SIGN});
    {U} q = mk_w_udiv(negative_a ? ({U})0 - a : a, negative_b ? ({U})0 - b : b);
    return negative_a != negative_b ? ({U})0 - q : q;
}}
"""


def route(op):
    symbol = {"div": "/", "rem": "%"}[op]
    value = "mk_w_quotient(a, b, is_signed)"
    if op == "rem":
        value = "a - b * " + value
    return f"""
static inline {U} mk_w_{op}({U} a, {U} b, int is_signed) {{
    if (b == 0) return 0;
    if (!((a | b) >> {WORD})) return ({W})a {symbol} ({W})b;
    return {value};
}}
"""


def contract():
    """Check each modeled operation by definitional equality, then the conclusions."""
    steps, step = "(w, s)", START
    while step:
        steps = f"shiftStep {step} ({steps})"
        step >>= 1
    corrected = "(e, residual r d e)"
    for _ in range(CORRECTIONS):
        corrected = f"correct d ({corrected})"
    return f"""
namespace Makoto.WideDivision

example (x : Nat) : decrement x = (2^{WORD} + x - 1) % 2^{WORD} := rfl
example (n d e : Nat) : residual n d e =
    (2^{BITS} + n - (e * d) % 2^{BITS}) % 2^{BITS} := rfl
example (d : Nat) (p : Nat × Nat) : correct d p =
    (if 2^{SIGN} ≤ p.2 then (decrement p.1, (p.2 + d) % 2^{BITS}) else p) := rfl
example (neg : Bool) (v : BitVec {BITS}) : sign neg v = (if neg then -v else v) := rfl
example (k : Nat) (p : Nat × Nat) : shiftStep k p =
    (if p.1 < 2^({WORD} - k) then ((p.1 <<< k) % 2^{WORD}, p.2 - k) else p) := rfl
example (w s : Nat) : shifts w s = {steps} := rfl
example (width h l : Nat) : pack width h l = ((h <<< {RADIX}) ||| l) % 2^width := rfl

example (n d : Nat) : smallPath n d = (
    let high := n / 2^{WORD} % 2^{WORD}
    let divisor := d % 2^{WORD}
    let mid := pack {WORD} (high % divisor) (n / 2^{RADIX} % 2^{RADIX})
    let low := pack {WORD} (mid % divisor) (n % 2^{RADIX})
    pack {BITS} (pack {BITS} (high / divisor) (mid / divisor)) (low / divisor)) := rfl

example (h d : Nat) : prepare h d =
    (if d / 2^{WORD} = 0 then (h / (d % 2^{WORD}), h % (d % 2^{WORD})) else (0, h)) := rfl
example (d : Nat) : divisorWindow d = (
    let s := if d / 2^{WORD} = 0 then {RADIX} else {WORD}
    shifts ((d / 2^(s - {RADIX})) % 2^{WORD}) s) := rfl
example (d : Nat) (v p : Nat × Nat) (a : Nat) : consume d v p a = (
    let r := pack {BITS} p.2 a
    let e := ((r / 2^v.2) % 2^{WORD}) / (v.1 / 2^{RADIX})
    let z := {corrected}
    (pack {BITS} p.1 z.1, z.2)) := rfl
example (n d : Nat) : mediumPath n d = (
    let first := if n / 2^{LARGE} = 0 then 0 else {RADIX}
    let high := (n / 2^(first + {RADIX})) % 2^{WORD}
    let p := prepare high d
    let v := divisorWindow d
    let middle := if {RADIX} > first then p else consume d v p (n / 2^{RADIX} % 2^{RADIX})
    consume d v middle (n % 2^{RADIX})) := rfl

example (n d : Nat) : udiv n d = (
    if d > n / 2 then if n ≥ d then 1 else 0
    else if d ≤ 2^{RADIX} - 1 then smallPath n d
    else if d / 2^{LARGE} ≠ 0 then
      let e := (n / 2^{WORD} % 2^{WORD}) / (d / 2^{WORD} % 2^{WORD})
      if residual n d e ≥ d then decrement e else e
    else (mediumPath n d).1) := rfl
example (n d : Nat) : unsigned n d = (
    if d = 0 then (0, 0)
    else if (n ||| d) / 2^{WORD} = 0 then
      let a := n % 2^{WORD}
      let b := d % 2^{WORD}
      (a / b, a % b)
    else
      let q := udiv n d
      (q, residual n d q)) := rfl

example {{n d : Nat}} (hn : n < 2^{BITS}) (hd : 0 < d) :
    udiv n d = n / d := udiv_correct hn hd
example {{n d : Nat}} (hn : n < 2^{BITS}) (hd : d < 2^{BITS}) :
    unsigned n d = if d = 0 then (0, 0) else (n/d, n%d) := unsigned_correct hn hd
example {{n d : Nat}} (hn : n < 2^{BITS}) (hd : 0 < d) (negN negD : Bool) :
    sign negN (BitVec.ofNat {BITS} n) -
      sign negD (BitVec.ofNat {BITS} d) * sign (negN != negD) (BitVec.ofNat {BITS} (udiv n d)) =
      sign negN (BitVec.ofNat {BITS} (n%d)) := computedRemainder hn hd negN negD

example (x : BitVec {BITS}) : negative x = decide (x.toNat / 2^{SIGN} ≠ 0) := rfl
example (x : BitVec {BITS}) : magnitude x = (if negative x then -x else x) := rfl
example (a b : BitVec {BITS}) : signedQuotient a b = (
    let q := BitVec.ofNat {BITS} (udiv (magnitude a).toNat (magnitude b).toNat)
    if negative a != negative b then -q else q) := rfl
example (a b : BitVec {BITS}) : signed a b = (
    if b = 0 then (0, 0)
    else if (a.toNat ||| b.toNat) / 2^{WORD} = 0 then
      let x := a.toNat % 2^{WORD}
      let y := b.toNat % 2^{WORD}
      (BitVec.ofNat {BITS} (x/y), BitVec.ofNat {BITS} (x%y))
    else
      let q := signedQuotient a b
      (q, a - b*q)) := rfl
example (a b : BitVec {BITS}) : signedFault a b =
    decide (b = 0 ∨ (a = BitVec.ofNat {BITS} (2^{SIGN}) ∧ b = ~~~(0 : BitVec {BITS}))) := rfl
example (a b : BitVec {BITS}) : checkedSigned a b =
    (if signedFault a b then none else some ((signed a b).1.toInt, (signed a b).2.toInt)) := rfl

example (a b : BitVec {BITS}) : signed a b =
    (if b = 0 then (0, 0) else (a.sdiv b, a.srem b)) := signed_correct a b
example : signed (BitVec.intMin {BITS}) (-1) =
    (BitVec.intMin {BITS}, 0) := signed_overflow
example (a b : BitVec {BITS}) : checkedSigned a b =
    (if b.toInt = 0 ∨ (a.toInt = -(2^{SIGN}) ∧ b.toInt = -1) then none
     else some (a.toInt.tdiv b.toInt, a.toInt.tmod b.toInt)) := checkedSigned_correct a b

end Makoto.WideDivision
"""


def check_lean(work, lean_bin):
    source = MODEL.read_text(encoding="utf-8")
    probe = work / "WideDivisionAudit.lean"
    probe.write_text(source + contract(), encoding="utf-8")
    pin = (MODEL.parents[1] / "lean-toolchain").read_text(encoding="ascii")
    (work / "lean-toolchain").write_text(pin, encoding="ascii")
    lean = lean_bin / "lean" if lean_bin else "lean"
    version = subprocess.check_output([lean, "--version"], cwd=work, text=True)
    if not version.startswith(f"Lean (version {pin.strip().split(':v')[-1]},"):
        raise ValueError(f"unexpected Lean version {version!r}")
    subprocess.run([lean, "-DwarningAsError=true", probe.name], cwd=work, check=True)
    return sha256(source.encode()).hexdigest()


# Work with complete statement sequences. Elide only ordinary block comments
# and indentation. Keep punctuation, token boundaries and casts. Reject C
# translation phases that could splice lines or turn text into directives.
def statements(source):
    if re.search(r"[^\t\n -~]|\?\?|%:|\\[ \t]*\n|#|//", source):
        raise ValueError("unexpected C translation feature")
    # Keep string literals intact, including every byte of each diagnostic.
    parts = re.split(r'("(?:[^"\\\n]|\\[0-7]{3})*"|/\*.*?\*/)', source, flags=re.S)
    words = []
    for i, part in enumerate(parts):
        if i % 2:
            if part.startswith('"'):
                words.append(part)
        elif re.search(r"""['"\\]|/\*|\*/""", part):
            raise ValueError("malformed C comment or literal")
        else:
            words.extend(part.split())
    return " ".join(words)


def compare(label, actual, expected):
    a, b = statements(actual), statements(expected)
    if a != b:
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"{label} at offset {i}. Got {a[i:i+65]!r}, expected {b[i:i+65]!r}")


def helpers(ops):
    if not ops:
        return ""
    return division() + "".join(map(route, ops))


# Only the common includes, platform assertions and main wrapper are
# identified by digest. All arithmetic and fault paths are reconstructed.
HEADER = "0baefe673d3409f9c1b2e846a6445d250dc4dcfb4bf95268478265d59ac2e6e5"
MAIN = "5e63827455d1db89d76eea2a7c6f22b42a609bf25239dbbe6ee0b880a9d3362b"
PROBE = f"static uint8_t mk_fn5({U} v0, {U} v1)"
FAULT = """static _Noreturn void mk_checked_fault(const char *message, size_t length, int status) {
    (void)fwrite(message, 1, length, stderr);
    exit(status);
}
"""


def caller(ops, signed, checked):
    lines = [PROBE + " {", "(void)&v0;", "(void)&v1;"]
    result = len(ops) + 2
    for i in range(2, result + 1):
        ty = "uint8_t" if i == result else U
        lines.extend([f"{ty} v{i};", f"(void)&v{i};"])
    a, b = f"(({U})(v0))", f"(({U})(v1))"
    for i, op in enumerate(ops):
        if checked:
            condition = f"{b} == 0"
            if signed:
                condition += f" || ({a} == (({U})1 << {SIGN}) && {b} == ~({U})0)"
            start = 37 + 9 * i
            message = f"main::probe#s{i}.div_zero.1 src/main.mkt:{start}..{start + 5}\n"
            literal = "".join(f"\\{ord(c):03o}" for c in message)
            lines.extend([f"if (({condition})) {{",
                          f'mk_checked_fault("{literal}", {len(message)}, 103);', "}"])
        lines.append(f"v{i+2} = mk_w_{op}({a}, {b}, {int(signed)});")
    lhs, rhs = [(0, 1), (2, 0), (2, 3)][len(ops)]
    lines.extend([f"v{result} = ((v{lhs}) == (v{rhs}));", f"return v{result};", "}"])
    return "\n".join(lines)


def check_unit(name, unit):
    ty, case, mode = name.split("-")
    ops, checked = OPS[case], mode == "Checked"
    prefix, typedef, rest = unit.partition("typedef unsigned __int128")
    middle, main, tail = rest.partition("static uint8_t mk_fn6(void) {")
    if not (typedef and main and sha256(prefix.encode()).hexdigest() == HEADER
            and sha256(tail.encode()).hexdigest() == MAIN):
        raise ValueError("different C entry or header")
    # mk_s128 belongs to the generated struct namespace. The prelude
    # checks the signed width directly without declaring that alias.
    declarations = f"""typedef unsigned __int128 {U};
_Static_assert(sizeof({U}) == {BITS//8} && sizeof(__int128) == {BITS//8}, "{BITS}-bit integer widths");
{PROBE};
static uint8_t mk_fn6(void);
"""
    if checked and ops:
        declarations += FAULT
    before, fn, body = (typedef + middle).partition(PROBE + " {")
    compare("helpers", before, declarations + helpers(ops))
    compare("caller", fn + body, caller(ops, ty == "i128", checked))


# Deliberately preserve syntax in the arithmetic controls. Each must fail
# at the intended comparison, even if no test operand reached that branch.
EDITS = (
    ("integer carrier", "unsigned __int128 mk_u128", "unsigned __int128 mk_u127"),
    ("struct name collision", "mk_u128;", "mk_u128; typedef __int128 mk_s128;"),
    ("signed width", "sizeof(__int128) == 16", "sizeof(__int128) == 8"),
    ("unit quotient", "d > (n >> 1)", "d >= (n >> 1)"),
    ("small threshold", "d <= UINT32_MAX", "d < UINT32_MAX"),
    ("high half", "(uint64_t)(n >> 64), divisor", "(uint32_t)(n >> 64), divisor"),
    ("second digit", "(high % divisor) << 32", "(high % divisor) << 31"),
    ("last digit", "(uint32_t)n;", "(uint64_t)n;"),
    ("quotient packing", "(mk_u128)(mid / divisor)", "(uint32_t)(mid / divisor)"),
    ("large threshold", "if (d >> 96)", "if (d >> 95)"),
    ("quotient estimate", "(uint64_t)(d >> 64);", "(uint64_t)(d >> 63);"),
    ("residual", "n - d * q", "n - d + q"),
    ("large correction", "if (r >= d)", "if (r > d)"),
    ("first digit", "n >> 96 ? 32 : 0", "n >> 96 ? 0 : 32"),
    ("prefix", "first + 32", "first + 31"),
    ("prefix divisor", "if (!(d >> 64))", "if (!(d >> 63))"),
    ("initial shift", "unsigned shift = 64", "unsigned shift = 63"),
    ("upper word", "d >> (shift - 32)", "d >> (shift - 31)"),
    ("normalization steps", "step = 16", "step = 8"),
    ("normalization test", "64 - step", "63 - step"),
    ("scale", "shift -= step", "shift += step"),
    ("denominator", "top >> 32", "top >> 33"),
    ("digit order", "if (i > first)", "if (i >= first)"),
    ("digit cast", "(uint32_t)(n >> i)", "(uint64_t)(n >> i)"),
    ("digit estimate", "(uint64_t)(r >> shift)", "(uint32_t)(r >> shift)"),
    ("digit product", "r -= digit * d", "r -= digit * (uint64_t)d"),
    ("accumulation", "q << 32", "q << 31"),
    ("dividend sign", "is_signed && (a >> 127)", "is_signed && (a >> 126)"),
    ("divisor sign", "is_signed && (b >> 127)", "is_signed && (b >> 126)"),
    ("quotient sign", "negative_a != negative_b", "negative_a == negative_b"),
    ("remainder product", "a - b * mk_w_quotient", "b - a * mk_w_quotient"),
)


def mutations(files):
    pair = "i128-pair-Checked"
    count = 0

    def refuse(name, label, before, after, reason="helpers"):
        nonlocal count
        text = files[name]
        if before == after or text.count(before) != 1:
            raise ValueError("missing or ambiguous edit " + label)
        try:
            check_unit(name, text.replace(before, after))
        except ValueError as exc:
            if not str(exc).startswith(reason):
                raise
            count += 1
        else:
            raise ValueError("accepted changed " + label)

    for label, before, after in EDITS:
        refuse(pair, label, before, after)
    correction = "if (r >> 127) { --digit; r += d; }"
    refuse(pair, "number of corrections", correction + "\n        " + correction, correction)
    refuse("u128-div-Checked", "insert comment in fault text", r'"\155', r'"/* */\155', "caller")
    refuse("u128-none-Release", "extra dependency", PROBE + " {", route("div") + PROBE + " {")
    for op, symbol in [("div", "/"), ("rem", "%")]:
        name = f"u128-{op}-Checked"
        refuse(name, "zero return", "if (b == 0)", "if (a == 0)")
        refuse(name, "word route", "(a | b) >> 64", "(a & b) >> 64")
        refuse(name, "word operands", f"(uint64_t)a {symbol}", f"(uint32_t)a {symbol}")
        refuse(name, "guarded divisor", "(v1)) == 0", "(v0)) == 0", "caller")
        name = f"i128-{op}-Checked"
        refuse(name, "signed overflow", "1 << 127", "1 << 126", "caller")
        refuse(name, "signed flag", "(v1)), 1);", "(v1)), 0);", "caller")
        refuse(name, "fault status", ", 103);", ", 102);", "caller")
        name = f"i128-{op}-Release"
        refuse(name, "operator", f"v2 = mk_w_{op}(", "v2 = mk_w_quotient(", "caller")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--lean-bin", type=Path, help="directory containing Lean 4.30.0")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="wide-division-") as tmp:
        work = Path(tmp)
        files = observe(work)
        for name, unit in sorted(files.items()):
            check_unit(name, unit)
        print("Matched", len(files), "complete checked and release C units.")
        if args.mutations:
            print("Rejected", mutations(files), "altered C units.")
        digest = check_lean(work, args.lean_bin.resolve() if args.lean_bin else None)
        print("Lean model SHA-256", digest)


if __name__ == "__main__":
    main()
