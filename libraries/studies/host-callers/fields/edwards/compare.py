"""Run the pinned Edwards executable definitions as a private 0.2 binary."""

import argparse
from hashlib import sha256, sha512
from itertools import islice
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
P = 2**255 - 19
L = 2**252 + 27742317777372353535851937790883648493
S = 2**255
MASK = 2**256 - 1
D = -121665 * pow(121666, -1, P) % P
MANIFEST = """[package]
name = "curve_probe"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
io = true
time = true
"""
PINS = {
    "src/edwards.mkt": "901d163c54402a68e375144bb09861931c11d3db1092272bd0f984affddd648d",
    "src/edwards.spec.mkt": "92d0cc15e260f15ca9bb54d8dfa82a06d5c94c25eee8a2b09eef9c7126972924",
    "conformance/compare.py": "f81ace32cdc9743cdc41ae4c2fe1f804800c0fb14c8bd2a22a7047772ca4bb9b",
    "conformance/src/main.mkt": "8b915bb9ae3f0e8a33129425fc6833d4578f83f9a5e42399418119b5dde62b65",
    "conformance/Cargo.lock": "02405fb940ba4025560e365177d9bbddfb859c1584a5e493f23f4379aab5756f",
    "conformance/Cargo.toml": "4e41abb707f7472feb2eeea231d47268840bc42229a3e7c25e20a5440eab4f2a",
    "conformance/reference.rs": "5984899c93c72b215d919977c95d2f6b0e5a6749401ae13c7253754e934f5203",
}


def source(package):
    for name, digest in PINS.items():
        if sha256((package / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"wrong source pin for {name}")
    text = (package / "src/edwards.mkt").read_text()
    # Private helpers use ORDER and the recursive predicates declared before the API.
    support, api = (package / "src/edwards.spec.mkt").read_text().split("/// Iroha admission", 1)
    definitions, tests = text.split("#[test]", 1)
    # Make all six operations private to this probe. Preserve each body verbatim.
    support = support.replace("pub spec fn ", "spec fn ")
    contracts = re.findall(r"^(pub fn [^\n]+)\n(    ensures [^;]+);$", api, re.M)
    for header, clauses in contracts:
        if definitions.count(header + " {") != 1:
            raise ValueError(f"missing executable for {header}")
        definitions = definitions.replace(header + " {", header[4:] + "\n" + clauses + "\n{")
    exported = len(contracts)
    tests = tests.replace("#[test]", "")
    names = re.findall(r"^fn (\w+)\(\) \{", tests, re.M)
    tests = tests.replace("() {", "() -> bool {").replace("\n}", "\n    true\n}")
    tests, checks = re.subn(r"^    assert (.*);$", r"    if !(\1) { return false; }", tests, flags=re.M)
    if (exported, len(names), checks) != (6, 7, 9):
        raise ValueError("unexpected executable or test scope")
    calls = [f"    let ok{i} = {name}();" for i, name in enumerate(names)]
    passed = " && ".join(f"ok{i}" for i in range(len(names)))
    tests += "\nfn run_checks() -> bool {\n" + "\n".join(calls) + "\n    " + passed + "\n}\n"
    fill = (package / "conformance/src/main.mkt").read_text().split("fn main()", 1)[0]
    return support + definitions + tests + fill + (HERE / "driver.mkt").read_text()


def build(kamotsu, root, main, env):
    (root / "src").mkdir()
    (root / "Kamotsu.toml").write_text(MANIFEST)
    (root / "src/main.mkt").write_text(main)
    subprocess.run([kamotsu, "build"], cwd=root, env=env, check=True)
    return root / "target/debug/curve_probe"


def environment(root):
    env = dict(os.environ, PATH="/usr/bin:/bin:/usr/sbin:/sbin", KAMOTSU_JOBS="3",
               RUST_MIN_STACK="16777216", HOME=str(root), ELAN_HOME=str(root / "no-elan"),
               KAMOTSU_EVIDENCE_CACHE="off")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    return env


def le(n, size=32):
    return n.to_bytes(size, "little")


def integer(data):
    return int.from_bytes(data, "little")


def field_vectors():
    # Raw, unnormalized inputs exercise the full u64 and u32 carrier ranges.
    full = 2**64 - 1
    for word in [0, full, 2**32 - 1, full - (2**32 - 1), 1, 2**32]:
        yield le(word, 8) * 10
    mask = [2**(26 - i % 2) - 1 for i in range(10)]
    for delta in [-19, -18, -17, 0, 1, 19]:
        yield b"".join(le(x + (delta if i == 0 else 0), 4) + le(x, 4) for i, x in enumerate(mask))
    # A carry out of bit 255 plus a near-maximal low part forces another wrap.
    yield b"".join(le(x + (2**25 if i == 9 else 0), 8) for i, x in enumerate(mask))
    for i in range(10):
        row = [0] * 10
        row[i] = full
        yield b"".join(le(x, 8) for x in row)
    for i in range(256):
        yield sha512(b"field0" + bytes([i])).digest() + sha512(b"field1" + bytes([i])).digest()[:16]


def cases_for(compare):
    cases = list(compare["vectors"](True))
    if len(cases) != 148:
        raise ValueError("unexpected Dalek vector count")
    edges = [0, 1, 2, 8, 9, 19, 255, 256, 2**128, L - 1, L, L + 1, 2**254,
             P - 1, P, P + 1, S - 1, S, S + 9, MASK - 1, MASK]
    for i, x in enumerate(edges):
        cases.append((f"constant {i}", le(x) * 5, None))
        cases.append((f"boundary {i}", le(x) + le(MASK - x) + le(MASK) + le(x, 64), None))
    cases.append(("largest 512-bit input", le(MASK) * 3 + le(2**512 - 1, 64), None))
    for i in range(64):
        seed = b"edwards arithmetic" + bytes([i])
        data = b"".join(sha512(seed + bytes([j])).digest() for j in range(3))
        cases.append((f"sample {i}", data[:160], None))
    if len(cases) != 255 or any(len(data) != 160 for _, data, _ in cases):
        raise ValueError("unexpected probe dimensions")
    return cases


def run_probe(exe, env, cases, fields):
    payload = bytes([len(cases)]) + b"".join(data + field for (_, data, _), field in zip(cases, fields, strict=True))
    # Force the final encoding fold on every out-of-range y under both
    # sign bits, its predecessor, and one unsaturated byte per position.
    values = [P - 1, *range(P, S)] + [S - 1 - (1 << (8 * i)) for i in range(1, 32)]
    inputs = [x | sign for sign in (0, S) for x in values]
    payload += bytes([len(inputs)]) + b"".join(le(x) for x in inputs)
    raw = subprocess.check_output([exe], input=payload, cwd=exe.parent, env=env)
    expected = b"".join(f"{b}\n".encode() for x in inputs for b in le((x & S) | ((x % S) % P)))
    if not raw.endswith(expected):
        raise ValueError("incorrect y reduction or sign bit")
    print(f"Matched {len(inputs)} encoding boundaries with both sign bits")
    return raw[:-len(expected)]


def add(left, right):
    # Use affine Edwards coordinates, independent of the extended limbs.
    x, y = left
    u, v = right
    term = D * x * y * u * v % P
    return (x * v + y * u) * pow(1 + term, -1, P) % P, (y * v + x * u) * pow(1 - term, -1, P) % P


def base_powers():
    y = 4 * pow(5, -1, P) % P
    x2 = (y * y - 1) * pow(D * y * y + 1, -1, P) % P
    x = pow(x2, (P + 3) // 8, P)
    if x * x % P != x2:
        x = x * pow(2, (P - 1) // 4, P) % P
    if x * x % P != x2:
        raise ValueError("base point construction failed")
    point = (P - x if x % 2 else x, y)
    for _ in range(256):
        yield point
        point = add(point, point)


def basepoint(n, powers):
    point = (0, 1)
    for bit, power in enumerate(powers):
        if n & (1 << bit):
            point = add(point, power)
    x, y = point
    return y | ((x & 1) << 255)


def montgomery(n, u):
    # Track the consecutive pair directly. Digit branches are in this
    # public-vector oracle only. The Makoto source performs masked swaps.
    u = (u % S) % P
    scalar = n & (S - 8) | (S // 2)
    pair = [(1, 0), (u, 1)]
    for shift in reversed(range(255)):
        index = (scalar >> shift) & 1
        x, z = pair[index]
        y, w = pair[1 - index]
        plus = (x + z) ** 2 % P
        minus = (x - z) ** 2 % P
        delta = plus - minus
        pair[index] = (plus * minus % P, delta * (minus + 121666 * delta) % P)
        pair[1 - index] = ((x * y - z * w) ** 2 % P, u * (z * y - x * w) ** 2 % P)
    x, z = pair[0]
    return x * pow(z, P - 2, P) % P


def limbs(lanes):
    return sum(lane << ((51 * i + 1) // 2) for i, lane in enumerate(lanes)) % P


def arithmetic(data, field, powers):
    a, b, c = [integer(data[i:i + 32]) for i in range(0, 96, 32)]
    wide = integer(data[96:])
    lanes = [integer(field[i:i + 8]) for i in range(0, 80, 8)]
    first = limbs([x % 2**32 for x in lanes])
    second = limbs([x // 2**32 for x in lanes])
    return {
        "reduce_scalar": wide % L,
        "scalar_mul_add": (a * b + c) % L,
        "basepoint_bytes": basepoint(a, powers),
        "montgomery_mul_clamped": montgomery(a, b),
        "normalize_wide": limbs(lanes),
        "normalize(first)": first,
        "normalize(second)": second,
        "plus": (first + second) % P,
        "minus": (first - second) % P,
        "product": first * second % P,
    }


def check_row(name, row, expected, reference, numbers):
    predicates = row[0]
    if predicates not in ("00", "01", "10", "11"):
        raise ValueError(f"{name}: malformed predicate result")
    for label, pair in [("known answer", expected), ("supplied reference", reference)]:
        if pair is not None and pair != predicates:
            raise ValueError(f"{name}: {label} expected {pair}, got {predicates}")
    for i, (operation, value) in enumerate(numbers.items()):
        start = 1 + 32 * i
        octets = row[start:start + 32]
        if octets != [str(x) for x in le(value)]:
            raise ValueError(f"{name}: {operation} expected {le(value).hex()}, got {octets}")


def controls(name, row, known, rust, numbers):
    # Every column must matter. Change each predicate and one high byte of
    # each 32-byte output independently in a known-answer row.
    changes = [(0, "01"), (0, "10")]
    for i in range(len(numbers)):
        index = (i + 1) * 32
        changes.append((index, str(int(row[index]) ^ 1)))
    for index, value in changes:
        mutated = row.copy()
        mutated[index] = value
        try:
            check_row(name, mutated, known, rust, numbers)
        except ValueError:
            continue
        raise RuntimeError(f"unnoticed mutation at {index}")
    print(f"Rejected {len(changes)} altered probe results")


def compare_all(output, cases, fields, references):
    lines = output.decode("ascii").splitlines()
    width = 1 + 32 * 10
    if len(lines) != 1 + width * len(cases) or lines[0] != "1":
        raise ValueError("wrong result count or failed runtime test")
    print("All 7 test bodies passed (9 conditions evaluated at runtime)")
    powers = list(base_powers())
    for i, ((name, data, known), field) in enumerate(zip(cases, fields, strict=True)):
        start = 1 + i * width
        row = lines[start:start + width]
        rust = references[i] if references is not None else None
        numbers = arithmetic(data, field, powers)
        check_row(name, row, known, rust, numbers)
        if i == 0:
            controls(name, row, known, rust, numbers)
    size = len(cases)
    print(f"Matched {size * 4} scalar, basepoint and Montgomery results and {size * 6} field results")
    print(f"Matched {sum(expected is not None for _, _, expected in cases)} known predicate pairs")
    if references is not None:
        print(f"Matched {size} predicate pairs against the supplied reference")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--reference", type=Path, help="binary built from conformance/reference.rs")
    args = parser.parse_args()
    package = args.package.resolve()
    main_source = source(package)
    compare = runpy.run_path(str(package / "conformance/compare.py"))
    cases = cases_for(compare)
    if len(cases) != 255 or sum(expected is not None for _, _, expected in cases) != 100:
        raise ValueError("Review the Edwards comparison inventory")
    fields = list(islice(field_vectors(), len(cases)))
    references = None
    if args.reference:
        print(f"Reference executable SHA-256 {sha256(args.reference.read_bytes()).hexdigest()}", flush=True)
        references = compare["run"]([args.reference.resolve()], cases)
        if len(references) != len(cases):
            raise ValueError("Wrong reference result count")
    with tempfile.TemporaryDirectory(prefix="edwards-probe-") as directory:
        root = Path(directory)
        env = environment(root)
        exe = build(args.kamotsu.resolve(), root, main_source, env)
        output = run_probe(exe, env, cases, fields)
        compare_all(output, cases, fields, references)


if __name__ == "__main__":
    main()
