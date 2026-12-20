"""Compare the checked Makoto Norito JSON forms (iroha_json) with Rust Iroha.

Known answers:
- AccountId: the I105 literals and canonical bytes of Iroha's
  fixtures/account/address_vectors.json at Niue's pinned revision db4e1e46
  (the copy in iroha_data_model/conformance/account_address, unchanged), and
  its negative cases. JSON form: `FastJsonWrite`/`JsonDeserialize for
  AccountId` (crates/iroha_data_model/src/account.rs): a JSON string of the
  canonical literal, read with `parse_string` (escapes decoded).
- AssetDefinitionId: definition literals pinned by Rust tests (niue-core and
  niue-fi-core tests, the derived NZD definitions of niue-core/src/lib.rs),
  as listed in iroha_data_model/conformance/account_address/compare.py; the
  UUID is the Base58 payload's bytes 1..17.
- AssetId: the literal grammar of crates/iroha_data_model/src/asset/id.rs
  (`parse_literal_parts` trims, `#dataspace:<u64>`).
- Quantity and Numeric: crates/iroha_primitives/src/numeric.rs, whose JSON
  reader refuses any text that differs from `Display` of the parsed value
  (no exponent, sign '+', leading zero or trailing fractional zero).
- NetworkId: the literals of Iroha fixtures/norito_rpc/
  transaction_fixtures.manifest.json and niue-core/tests/fixtures/
  retail_fee_native_policy_v1.json (same list as the account_address compare).
- ChainId: `validate_chain_id` (crates/iroha_primitives/src/chain_id.rs).
- Niue fixtures: niue-fi-core/fixtures/iroha/balances.json quantity and
  definition. The account ids of niue-fi-core/fixtures/iroha/accounts.json
  are printed as observations only (they use full-width katakana).

Every refusal names the Rust rule it follows from.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
LIBRARIES = HERE.parents[2]
if not (LIBRARIES / "iroha_data_model").is_dir():
    # Run from a development copy outside libraries/ (check.sh DEV_DIR).
    LIBRARIES = Path.home() / "soramitsudev/makoto/libraries"
NAME = next(line.split('"')[1] for line in (HERE / "Kamotsu.toml").read_text().splitlines()
            if line.startswith("name = "))
LATIN = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

PINNED_NETWORK = ["hash:32C903E5B3497E34C2B844EBFE8A39C19E6CF8F95D44C1FFB8BA9DCB42F91149#A2F0",
                  "hash:1313131313131313131313131313131313131313131313131313131313131313#9CE1"]
PINNED_DEFINITIONS = ["62Fk4FPcMuLvW5QjDGNF2a4jAmjM", "5dHF5UNffENuEg9mhjYwY1jcZ1K5",
                      "74RoJXQciTej42qpeY5DCK5aJjoL", "7jaUwtjho8A4e9VxyrpYq92Nqpfz",
                      "7cgpbDVabB1g8uax9JkhGckEHwfe", "4eaant86faGEgeH21U4qTTfpvwSb"]


def unbase58(text):
    n = 0
    for c in text:
        n = n * 58 + LATIN.index(c)
    raw = n.to_bytes((n.bit_length() + 7) // 8, "big")
    return bytes(len(text) - len(text.lstrip("1"))) + raw


def record(op, data, discriminant=0):
    assert len(data) < 65536
    return bytes([op]) + discriminant.to_bytes(2, "big") + len(data).to_bytes(2, "big") + data


def js(text):
    """The JSON string token serde_json and Norito write: raw UTF-8, minimal escapes."""
    return json.dumps(text, ensure_ascii=False).encode()


def escaped(text):
    """The same string with every non-ASCII character as a \\u escape."""
    return json.dumps(text, ensure_ascii=True).encode()


def jline(text):
    return "J " + js(text).hex()


def cases(vectors, niue):
    positive = [c for c in vectors["cases"]["positive"] if c["encodings"]["i105"]["prefix"] == 753]
    accounts = [(c["encodings"]["i105"]["string"], bytes.fromhex(c["encodings"]["canonical_hex"][2:]))
                for c in positive]
    for i105, canon in accounts:
        yield f"account {i105[:12]}", record(1, js(i105), 753), "A " + canon.hex()
        yield f"account escaped {i105[:12]}", record(1, escaped(i105), 753), "A " + canon.hex()
        yield f"account spaced token {i105[:12]}", record(1, b" " + js(i105) + b"\n", 753), "A " + canon.hex()
        yield f"account write {i105[:12]}", record(2, canon, 753), jline(i105)
        # parse_string: only a JSON string is an AccountId.
        yield f"account bare {i105[:12]}", record(1, i105.encode(), 753), "E"
        yield f"account array {i105[:12]}", record(1, b"[" + js(i105) + b"]", 753), "E"
        # The literal's chain sentinel names 753.
        yield f"account other discriminant {i105[:12]}", record(1, js(i105), 369), "E"
        yield f"account write truncated {i105[:12]}", record(2, canon[:-1], 753), "E"
    for case in vectors["cases"]["negative"]:
        if case.get("format") == "i105":
            yield f"account negative {case['case_id']}", record(1, js(case["input"]), case.get("expected_prefix", 753)), "E"
    for bad in [b"null", b"753", b"true", b'""', b'"sora"']:
        yield f"account refused {bad!r}", record(1, bad, 753), "E"

    uuids = []
    for text in PINNED_DEFINITIONS:
        payload = unbase58(text)
        assert len(payload) == 21 and payload[0] == 1, text
        u = payload[1:17]
        uuids.append(u)
        yield f"definition {text}", record(3, js(text)), "D " + u.hex()
        yield f"definition escaped {text}", record(3, b'"\\u00' + text[:1].encode().hex().encode() + text[1:].encode() + b'"'), "D " + u.hex()
        yield f"definition write {text}", record(4, u), jline(text)
        # parse_address_literal: canonical Base58 only.
        yield f"definition lower {text}", record(3, js(text.lower())), "E"
        yield f"definition bare {text}", record(3, text.encode()), "E"
        yield f"definition short {text}", record(3, js(text[:-1])), "E"
    yield "definition write not v4", record(4, bytes(16)), "E"

    for (i105, canon), u in zip(accounts, uuids):
        d = PINNED_DEFINITIONS[uuids.index(u)]
        base = f"{d}#{i105}"
        good = "I " + u.hex() + " " + canon.hex()
        yield f"asset {d}", record(5, js(base), 753), good + " 0 0"
        yield f"asset escaped {d}", record(5, escaped(base), 753), good + " 0 0"
        yield f"asset scoped {d}", record(5, js(base + "#dataspace:7"), 753), good + " 1 7"
        yield f"asset trimmed {d}", record(5, js(" " + base + "\t"), 753), good + " 0 0"
        yield f"asset write {d}", record(6, u + b"\0" + bytes(8) + canon, 753), jline(base)
        yield f"asset write scoped {d}", record(6, u + b"\1" + (1000).to_bytes(8, "big") + canon, 753), jline(base + "#dataspace:1000")
        for bad in [d, f"{d}#", f"#{i105}", f"{base}#", f"{base}#dataspace:-1", f"{base}#lane:1"]:
            yield f"asset refused {bad[-16:]!r}", record(5, js(bad), 753), "E"
        yield f"asset bare {d}", record(5, base.encode(), 753), "E"

    for text in ["0", "1", "1000000", "0.5", "125.5", "12345678901234567890.123456789",
                 "1" + "0" * 150]:
        yield f"quantity {text[:24]}", record(7, js(text)), jline(text)
        yield f"numeric {text[:24]}", record(8, js(text)), "N 0 " + jline(text)
        if text != "0":
            yield f"numeric negative {text[:24]}", record(8, js("-" + text)), "N 1 " + jline("-" + text)
            # Quantity is non-negative (Quantity::try_from_numeric).
            yield f"quantity negative {text[:24]}", record(7, js("-" + text)), "E"
    # Non-canonical spellings: Display strips trailing fractional zeros and
    # never writes an exponent, '+' or a leading zero.
    for text in ["125.00", "1.0", "01", "00", "+1", "1e3", ".5", "5.", "-0", "-0.0", " 1", "1 ", "0x10", ""]:
        yield f"quantity refused {text!r}", record(7, js(text)), "E"
        yield f"numeric refused {text!r}", record(8, js(text)), "E"
    # A JSON number is not a Numeric (parse_string).
    yield "quantity number", record(7, b"1000000"), "E"
    yield "numeric number", record(8, b"-5"), "E"

    for text in PINNED_NETWORK:
        body = bytes.fromhex(text[5:69])
        yield f"network {text[:12]}", record(9, js(text)), "H " + body.hex()
        yield f"network write {text[:12]}", record(10, body), jline(text)
        # parse_hash_literal: upper-case hex and the literal's CRC-16.
        if text[5:69] != text[5:69].lower():  # an all-digit body has no lower case
            yield f"network lower {text[:12]}", record(9, js(text[:5] + text[5:69].lower() + text[69:])), "E"
        yield f"network crc {text[:12]}", record(9, js(text[:-1] + ("0" if text[-1] != "0" else "1"))), "E"
    yield "network write unmarked", record(10, bytes(32)), "E"

    for text in ["taira", "minamoto", "00000000-0000-0000-0000-000000000000", "a", "A.b_c:d-e",
                 "x" * 128]:
        yield f"chain {text[:16]}", record(11, js(text)), "C " + text.encode().hex()
        yield f"chain write {text[:16]}", record(12, text.encode()), jline(text)
    for text in ["", "-a", "a-", "a b", "a/b", "x" * 129, "\u00e9"]:
        yield f"chain refused {text[:16]!r}", record(11, js(text)), "E"
        yield f"chain write refused {text[:16]!r}", record(12, text.encode()), "E"

    # Niue fixtures (balances.json): the quantity and the definition.
    balances = json.loads((niue / "niue-fi-core/fixtures/iroha/balances.json").read_text(encoding="utf-8"))
    for item in balances["items"]:
        q = item["quantity"]
        yield f"niue balance quantity {q}", record(7, js(q)), jline(q)
        a = item["asset_id"]
        u = unbase58(a)[1:17]
        yield f"niue balance definition {a}", record(3, js(a)), "D " + u.hex()


def observations(niue):
    accounts = json.loads((niue / "niue-fi-core/fixtures/iroha/accounts.json").read_text(encoding="utf-8"))
    for item in accounts["items"]:
        yield f"niue accounts.json id {item['id'][:12]}", record(1, js(item["id"]), 753)


HEAVY = {1, 2, 5, 6}  # operations that decode or render an I105 literal


def interpret(package, kamotsu, records):
    """Run records through `kamotsu run`; None when the interpreter's step
    limit (10,000,000 steps per run) stops it."""
    done = subprocess.run([kamotsu.resolve(), "--package", package, "run"],
                          input=b"".join(records), capture_output=True)
    out = [line for line in done.stdout.decode().splitlines() if not line.startswith(" ")]
    if done.returncode != 0:
        if b"K0507" in done.stderr or b"K0507" in done.stdout:
            return None
        print("\n".join(out[-5:]))
        print(done.stderr.decode()[-2000:])
        raise SystemExit(f"kamotsu run exited with {done.returncode}")
    if len(out) != len(records):
        raise SystemExit(f"expected {len(records)} lines from the interpreter, got {len(out)}")
    return out


def interpreted(package, kamotsu, records):
    """All records through `kamotsu run` (reference interpreter). Each run is
    limited to 10,000,000 steps, so the records go in chunks, halved when a
    chunk exceeds the limit."""
    lines = []
    pending = []
    chunk = []
    for r in records:
        chunk.append(r)
        if len(chunk) == (3 if r[0] in HEAVY else 60):
            pending.append(chunk)
            chunk = []
    if chunk:
        pending.append(chunk)
    while pending:
        chunk = pending.pop(0)
        out = interpret(package, kamotsu, chunk)
        if out is not None:
            lines.extend(out)
        elif len(chunk) == 1:
            lines.append("STEP LIMIT")
        else:
            half = len(chunk) // 2
            pending[:0] = [chunk[:half], chunk[half:]]
    return lines


def run(package, kamotsu, records, mode):
    """Native build and run (default). When the build is refused (for
    example the frozen compiler's mk_s128 fault, C0712, NOTES.md) and mode
    is "auto", fall back to the interpreter. Prints which one ran."""
    if mode != "interpreter":
        built = subprocess.run([kamotsu.resolve(), "--package", package, "build"],
                               capture_output=True)
        if built.returncode == 0:
            print(f"runner: native build of {package} by {kamotsu}")
            native = subprocess.run([package / "target/debug" / NAME], input=b"".join(records),
                                    capture_output=True, env={**os.environ, "PATH": ""}, check=True)
            return native.stdout.decode().splitlines()
        errors = [line for line in built.stdout.decode().splitlines() + built.stderr.decode().splitlines()
                  if line.startswith("error")]
        print("runner: native build refused: " + "; ".join(errors[:3]))
        if mode == "native":
            raise SystemExit("native build refused and --native given")
    print(f"runner: reference interpreter (`kamotsu run`) of {package}")
    return interpreted(package, kamotsu, records)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vectors", type=Path,
                        default=LIBRARIES / "iroha_data_model/conformance/account_address/address_vectors.json",
                        help="Iroha fixtures/account/address_vectors.json")
    parser.add_argument("--niue", type=Path, default=LIBRARIES.parents[1] / "niue-payments",
                        help="niue-payments checkout (read only)")
    parser.add_argument("--package", type=Path, default=HERE,
                        help="this driver, or a copy whose dependency paths name a closure")
    parser.add_argument("--kamotsu", type=Path, required=True)
    runner = parser.add_mutually_exclusive_group()
    runner.add_argument("--native", action="store_true",
                        help="native build only; fail when the build is refused")
    runner.add_argument("--interpreter", action="store_true",
                        help="the reference interpreter only (slow; step limit per run)")
    args = parser.parse_args()
    vectors = json.loads(args.vectors.read_text(encoding="utf-8"))
    labelled = list(cases(vectors, args.niue))
    observed = list(observations(args.niue))
    records = [r for _, r, _ in labelled] + [r for _, r in observed]
    mode = "native" if args.native else "interpreter" if args.interpreter else "auto"
    lines = run(args.package, args.kamotsu, records, mode)
    if len(lines) != len(labelled) + len(observed):
        raise ValueError(f"expected {len(labelled) + len(observed)} lines, got {len(lines)}")
    failures = [(label, want, got) for (label, _, want), got in zip(labelled, lines) if want != got]
    for label, want, got in failures[:20]:
        print(f"MISMATCH {label}: want {want[:80]} got {got[:80]}")
    for (label, _), got in zip(observed, lines[len(labelled):]):
        print(f"OBSERVED {label}: {got[:80]}")
    if failures:
        raise SystemExit(f"{len(failures)} of {len(labelled)} cases differ")
    print(f"All {len(labelled)} cases matched the Rust fixtures and rules.")


if __name__ == "__main__":
    main()
