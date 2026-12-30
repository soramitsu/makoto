#!/usr/bin/env python3
"""Compare two independent Makoto implementations of Niue receipt serialization.

The standard library model decodes the two receipt structs. The serde_json
client checks both object schemas before writing the original payload span.
Signature validation and receipt issuance are outside this serialization test.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import struct
from typing import NamedTuple

generic = runpy.run_path(str(Path(__file__).with_name("check-services-json.py")))
ROOT, require = generic["ROOT"], generic["require"]
FIXTURE = "niue-core/tests/fixtures/historical/browser-native-fee-authority-signature.json"
FIXTURE_HASH = "52eadf87d115e5a8cd51338e8e3a8df69df6f59449dc5a5e2f2d39161df46a85"
INPUTS = "e9f95348564486e9226ee728c067db0e2e35384d2c566f83c631b5f3413dd334"
REFERENCE = "52f6392a188452c94f4921325c23dbe845be48f665c404adae9a4cd5832cc7eb"
# Browser-safe integers are a writer constraint, narrower than the u64 reader.
SAFE = (1 << 53) - 1
U64 = (1 << 64) - 1


class Case(NamedTuple):
    label: str
    document: bytes
    payload: bytes = b""
    error: int = 0


def pack(value, *, sort=False):
    return json.dumps(value, ensure_ascii=False, sort_keys=sort, separators=(",", ":")).encode()


def cases(raw):
    require(sha256(raw).hexdigest() == FIXTURE_HASH, "changed Niue receipt fixture")
    receipt = json.loads(raw)
    payload = receipt["payload"]
    base = pack(payload)
    require(len(payload) == 20 and pack(receipt) == raw and raw.count(base) == 1, "unexpected receipt layout")

    def write(label, body, error=0):
        return Case(label, raw.replace(base, body), body, error)

    yield write("historical", base)
    yield write("reversed", pack(dict(reversed(payload.items()))))
    yield write("whitespace", json.dumps(payload, indent=2).encode())
    yield write("escaped key", base.replace(b'"schema"', br'"sch\u0065ma"'))
    yield write("unicode", pack(dict(payload, verifier_origin="é 𐀀\n\0\"\\")))
    yield write("escaped unicode", json.dumps(dict(payload, network_id="é 𐀀")).encode())
    for boundary in (0, SAFE):
        values = {key: boundary if type(v) is int else v for key, v in payload.items()}
        yield write("all integers " + str(boundary), pack(values))
    yield Case("truncated envelope", raw[:-1], error=3)
    yield Case("trailing data", raw + b" null", error=10)
    for scope, obj in (("envelope", receipt), ("payload", payload)):
        def change(label, changed, reason):
            return Case(scope + "." + label, raw.replace(pack(obj), changed), error=reason)

        yield change("unknown", pack(dict(obj, extra=None)), 16)
        for key, value in obj.items():
            name = pack(key)
            prefix = name + b":"
            member = prefix + pack(value)
            source = pack(obj)
            require(source.count(member) == 1, "ambiguous fixture field " + key)
            yield change(key + ".missing", pack({k: v for k, v in obj.items() if k != key}), 17)
            yield change(key + ".wrong_type", source.replace(member, prefix + b"null"), 12)
            escaped = b'"\\u%04x' % ord(key[0]) + name[2:]
            for spelling, duplicate in (("literal", name), ("escaped", escaped)):
                pair = member + b"," + duplicate + b":" + pack(value)
                yield change(key + ".duplicate." + spelling, source.replace(member, pair), 15)
            if type(value) is not int:
                continue
            for number in (0, SAFE, SAFE + 1, U64):
                body = source.replace(member, prefix + pack(number))
                yield write(f"{key}.{number}", body, 13 if number > SAFE else 0)
            # The u64 reader reports overflow as ERR_FLOAT. The receipt
            # driver rejects a leading minus before calling the reader.
            for token, reason in ((str(U64 + 1), 14), ("-1", 13), ("-0", 13),
                                  ("1.5", 14), ("1.0", 14), ("1e1", 14)):
                yield change(key + "." + token, source.replace(member, prefix + token.encode()), reason)


def compare(rows, references, native):
    require(len(rows) == len(references) == len(native), "wrong receipt response count")
    require(len({r.label for r in rows}) == len(rows) and rows, "empty or duplicate case inventory")
    counts = Counter()
    report = []
    for row, reference, actual in zip(rows, references, native, strict=True):
        label, document, body, error = row
        if not body or error:
            expected = "range" if body else "read"
            prefix = "write " if body else ""
            rejection = re.fullmatch(prefix + r"err ([1-9][0-9]*) (0|[1-9][0-9]*)", actual)
            require(reference == expected and rejection and int(rejection[1]) == error
                    and int(rejection[2]) <= len(body or document),
                    f"{label} expected {expected} rejection {error}, got {reference!r} and {actual!r}")
            counts[expected] += 1
        else:
            # Only accepted, duplicate-free objects reach this independent encoding.
            canonical = pack(json.loads(body), sort=True)
            expected = "ok " + canonical.hex()
            flag = "S" if body == canonical else "s"
            require(reference == expected and actual == "write " + expected + " ICLV" + flag,
                    f"{label} canonical payload bytes or consistency checks differ")
            counts["written"] += 1
        report.append(dict(label=label, input_sha256=sha256(document).hexdigest(),
                           reference=reference, makoto=actual))
    return counts, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    generic["arguments"](parser)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--niue-payments", type=Path, default=ROOT.parent / "niue-payments")
    source.add_argument("--fixture", type=Path, help="pinned historical receipt file without a Git checkout")
    args = parser.parse_args()
    raw = (args.fixture.read_bytes() if args.fixture else
           generic["git"](args.niue_payments, "show", generic["NIUE"] + ":" + FIXTURE))
    rows = list(cases(raw))
    payload = b"".join(struct.pack(">I", len(r.document)) + r.document for r in rows)
    require(len(rows) == len({r.document for r in rows}) == 150
            and sha256(payload).hexdigest() == INPUTS, "changed typed receipt corpus")
    vectors = b"".join(generic["corpus"].record("t", r.document) for r in rows)
    reference, native, identities = generic["run_drivers"](args, "typed", payload, vectors, REFERENCE)
    counts, report = compare(rows, reference, native)
    require(counts == {"written": 18, "read": 122, "range": 10}, f"unexpected counts {counts}")
    if args.report:
        with args.report.open("x") as out:
            json.dump(dict(niue=generic["NIUE"], kasumi=generic["KASUMI"], fixture=FIXTURE_HASH, inputs=INPUTS,
                           counts=counts, results=report, **identities), out, indent=2)
            out.write("\n")
    print(f"typed Niue receipts: {len(rows)} agree, {counts['written']} canonical payloads, "
          f"{counts['read']} reader refusals, {counts['range']} writer range refusals")


if __name__ == "__main__":
    main()
