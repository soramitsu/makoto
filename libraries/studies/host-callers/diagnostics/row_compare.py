"""Compare generated C for the direct and pinned packed single-row selectors."""
from collections import Counter
import ctypes as ct
import hashlib
import json
from random import Random
import re
import shutil

if __package__:
    from .wire_compare import Buffer, Word, compare_readers, section
else:
    from wire_compare import Buffer, Word, compare_readers, section
from libraries.studies.qualification import qualify_export, reject_zero_weights, require


MANIFEST = """[package]
name = "rows"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[library]
modules = ["keyed_lookup", "state_rows_query", "prior"]
"""
ORIGINAL = "f9880be256d270fd6bfc93baba2344480420f0c3f442c1c05835971435182291"


def examples(spec, name):
    pair = [line for line in spec.splitlines() if line.startswith(f"example {name}(")]
    require(len(pair) == 2, f"Expected a positive and negative example for {name}")
    return "\n".join(pair) + "\n"


def prepare(trial, prior, work):
    """Isolate the two selectors and the linked validator. Neither selector uses host calls."""
    package = work / "rows"
    out = package / "src"
    out.mkdir(parents=True)
    (package / "Kamotsu.toml").write_text(MANIFEST)
    data = trial / "iroha_data_model/src"
    decl = (data / "keyed_lookup.spec.mkt").read_text()
    impl = (data / "keyed_lookup.mkt").read_text()
    # The two spans are private locals in valid_requests. Carry the original
    # type into this module to avoid a dependency on unrelated Norito readers.
    span = (trial / "norito/src/payload.spec.mkt").read_text()
    start = span.index("#[derive(Copy)]\npub struct Span {")
    (out / "keyed_lookup.spec.mkt").write_text(
        span[start:span.index("\n}", start) + 2] + "\n" +
        section(decl, "#[derive(Copy)]\npub struct Requests", "/// Up to 32 authenticated") +
        section(decl, "spec fn table_byte", "example profile_id()") +
        section(decl, "const EMPTY_REQUEST:", "const EMPTY_CUT:") + examples(decl, "valid_requests"))
    (out / "keyed_lookup.mkt").write_text(
        section(impl, "fn less(", "fn selected(") +
        section(impl, "// Both validation", "fn rows_field("))

    current = trial / "iroha/src"
    body = (current / "state_rows_query.mkt").read_text()
    spec = (current / "state_rows_query.spec.mkt").read_text()
    (out / "state_rows_query.mkt").write_text(
        body[:body.index("// The checked runtime")] +
        section(body, "pub fn selection_batch(", "fn prepare_batch("))
    (out / "state_rows_query.spec.mkt").write_text(
        spec[:spec.index("/// Send a signed lookup")] +
        section(spec, "/// Encode a canonical", "/// Send one bounded") +
        section(spec, "const ONE_ROW:", "example selection(") +
        examples(spec, "selection") + examples(spec, "selection_batch"))

    # Keep the pinned packing algorithm. Both paths use the trial's row
    # writer. The separate JSON comparison checks its byte contents.
    raw = (prior / "src/state_rows_query.mkt").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == ORIGINAL, "Review the original packed selector")
    packed = section(raw.decode(), "pub fn selection(", "// The checked runtime")
    copy = section(body, "fn copy_part(", "spec fn rows_fit(")
    executable = re.sub(r"^ +(?:requires|ensures|invariant) .*\n", "", copy, flags=re.M)
    require(executable.replace("usize\n{", "usize {") == raw.decode().split("pub fn selection(")[0],
            "Unexpected change to copy_part")
    (out / "prior.mkt").write_text(copy + packed.replace(
        "let encoded = selection_batch(", "let encoded = state_rows_query::selection_batch("))
    original_spec = (prior / "src/state_rows_query.spec.mkt").read_text()
    # Re-establish the previous trial contract on the pinned body, including
    # the length bound needed to exclude Some(1) for an empty output buffer.
    prior_decl = original_spec[:original_spec.index("/// Send a signed lookup")]
    (out / "prior.spec.mkt").write_text(prior_decl.replace(") -> Option<usize>;", """) -> Option<usize>
    ensures match result {
        Some(n) => n <= out.len() && n <= 65536,
        None => out == old(out),
    };""") + examples(spec, "selection"))
    shutil.copyfile(current / "state_rows_query.proof.mkt", out / "state_rows_query.proof.mkt")
    return package


def expected(table, tn, key, kn):
    if (not 1 <= tn <= min(256, len(table)) or not 0 <= kn <= min(4096, len(key))
            or not re.fullmatch(rb"[a-zA-Z0-9_.]+", table[:tn])):
        return None
    row = {"table": table[:tn].decode("ascii"), "key_hex": key[:kn].hex()}
    return json.dumps({"rows": [row]}, separators=(",", ":")).encode("ascii")


def cases():
    for b in range(256):
        for pos in range(3):
            name = bytearray(b"a_B")
            name[pos] = b
            yield "alphabet", bytes(name) + b"/", 3, b"\xff\x00", 1
        yield "octet", b"world.assets", 12, bytes([0, b, 255]), 3
    maximum = (1 << 64) - 1
    for tn in (0, 1, 255, 256, 257, 258, maximum):
        for kn in (0, 1, 4095, 4096, 4097, 4098, maximum):
            yield "limit", b"A" * 257, tn, bytes(range(256)) * 16 + b"!", kn
    rng = Random(0x524f5753)
    alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_."
    for _ in range(4096):
        n, k = rng.randrange(1, 257), rng.randrange(513)
        table = bytes(rng.choices(alphabet, k=n))
        key = rng.randbytes(k)
        yield "prefix", table + b"/", n, key + b"\xff", k
        yield "short", table, n + 1, key, k
        yield "short", table, n, key, k + 1


def run(lib):
    functions = {}
    for module in ("prior", "state_rows_query"):
        fn = getattr(lib, f"makoto_4rows_{len(module)}{module}_selection")
        fn.argtypes = [ct.POINTER(Buffer), ct.c_uint64, ct.POINTER(Buffer), ct.c_uint64, ct.POINTER(Buffer)]
        fn.restype = Word
        functions[module] = fn
    counts = Counter()
    for kind, table, tn, key, kn in cases():
        body = expected(table, tn, key, kn)
        # Invalid inputs must be refused even with ample capacity. On valid inputs,
        # exercise the exact limit, both sides of it and the empty destination.
        caps = (0, 8500) if body is None else (0, len(body) - 1, len(body), len(body) + 7)
        name = (ct.c_uint8 * len(table)).from_buffer_copy(table)
        raw = (ct.c_uint8 * len(key)).from_buffer_copy(key)
        for cap in caps:
            written = body if body is not None and len(body) <= cap else None
            before = b"\xa5" * (cap + 8)
            after = before if written is None else written + before[len(written):]
            for module, fn in functions.items():
                out = (ct.c_uint8 * len(before)).from_buffer_copy(before)
                result = fn(Buffer(name, len(name)), tn, Buffer(raw, len(raw)), kn, Buffer(out, cap))
                require(result.tag == int(written is not None) and
                        (written is None or result.value == len(written)) and
                        bytes(out) == after and bytes(name) == table and bytes(raw) == key,
                        f"Unexpected {module} {kind} result at {tn}/{kn}, capacity {cap}")
            counts[kind] += 1
    require(counts == {"alphabet": 1920, "octet": 1024, "limit": 122, "prefix": 16384, "short": 16384},
            f"Incomplete row comparisons {counts}")
    print(f"{sum(counts.values())} single-row cases matched both encoders and compact JSON ({dict(counts)})")


def qualify(tool, package, env, sanitize):
    qualify_export(tool, package, env, goals=263, cases=8, profile="makoto-linear/4",
                   capabilities=[], native=sanitize, sanitize=sanitize)
    reject_zero_weights(tool, package, env, "state_rows_query::write_row#s22.bounds.1")


if __name__ == "__main__":
    compare_readers(__doc__, "iroha", prepare, run, release=qualify)
