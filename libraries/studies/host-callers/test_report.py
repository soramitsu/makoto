"""Offline regression tests for the trial source inventory and coverage counts."""
import base64
from contextlib import redirect_stdout
import gzip
import hashlib
from io import StringIO
import json
import lzma
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import export, report
    from .diagnostics import check
    from .diagnostics import authority, ciphers, shared
    from .diagnostics import block_compare, peer_bytes, peer_compare, signer_compare
    from .diagnostics import row_compare, version_compare, wire_compare
    from .diagnostics.check import check_comparisons, compile_driver
else:
    import export
    import report
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
    from diagnostics import check
    from diagnostics import authority, ciphers, shared
    from diagnostics import block_compare, peer_bytes, peer_compare, signer_compare
    from diagnostics import row_compare, version_compare, wire_compare
    from diagnostics.check import check_comparisons, compile_driver

from libraries.studies import qualification


NUMERIC_SCHEMAS = ("07c039457363b9e1d36bbd31d93dec4a", "ba2ffed52e4d8ee16f17efefe1828524",
                   "e4769984c81ce0e8b678f2eb06274ee3")
DIAGNOSTICS = Path(__file__).parent / "diagnostics"
TREE = "sha256:ae313fcfaaf698f9e01c04b8690c2f229f5e188edc077b563752401ab47fa7e3"


def row(name, replayed, goal="a"):
    return {"id": name, "class": "assert", "goal_digest": goal, "replayed": replayed,
            "translation": "direct" if replayed else None,
            "evidence_profile": "makoto-linear/4" if replayed else None,
            "open_reason": None if replayed else "no evidence"}


def xz_checksum(data):
    """Read liblzma's little-endian CRC-64 from the single block preceding the XZ index."""
    stream = lzma.compress(data, check=lzma.CHECK_CRC64, preset=0)
    index_size = 4 * (1 + int.from_bytes(stream[-8:-4], "little"))
    end = len(stream) - 12 - index_size
    return stream[end - 8:end]


def table(name, key):
    """Read one program's rows from the table that compare.sh uses."""
    rows = (line.split("\t") for line in (DIAGNOSTICS / "comparisons.tsv").read_text().splitlines())
    return [value for program, kind, value in rows if (program, kind) == (name, key)]


def comparisons(name):
    """Return the exact number of calls required for each operation."""
    found = {}
    for value in table(name, "output"):
        operation, count = re.fullmatch(r"(.+) matched (\d+) calls? with contracts checked", value).groups()
        found[operation] = int(count)
    return found


def archived(name, *labels):
    """Read the recorded cases of an independent generator, bound to their digest."""
    data = gzip.decompress((DIAGNOSTICS / "cases" / f"{name}.txt.gz").read_bytes())
    if [hashlib.sha256(data).hexdigest()] != table(name, "cases"):
        raise ValueError(f"Changed cases for {name}")
    lines = data.decode().splitlines()
    return [line for line in lines if not labels or line.split(" ", 1)[0] in labels]


class InterfaceCases(unittest.TestCase):
    def test_coverage_must_match_the_released_rule_even_when_every_goal_replays(self):
        measured = row("bytes::read#s1.bounds.1", True)
        measured["evidence_profile"] = "makoto-linear/4-contiguous/1"
        coverage = {"base": "base", "profile": "makoto-linear/4", "obligations": [measured],
                    "translation_counts": {"direct": 1}, "open_reasons": {}}
        cert = {"id": measured["id"], "goal": measured["goal_digest"], "base": "base",
                "profile": measured["evidence_profile"], "translation": "direct"}
        raw = json.dumps(cert).encode()
        address = report.digest("evidence", raw)
        goal = {"id": cert["id"], "goal": cert["goal"], "evidence": address}
        receipt = {"base": cert["base"], "obligations": [goal]}
        with TemporaryDirectory() as tmp:
            directory = Path(tmp) / "library.evidence"
            directory.mkdir()
            path = directory / address.removeprefix("sha256:")
            path.write_bytes(raw)
            qualification.check_evidence(directory, coverage, receipt)
            for key, value in (("translation", "expanded"), ("evidence_profile", coverage["profile"]),
                               ("id", "other"), ("goal_digest", "changed")):
                with self.subTest(key=key), self.assertRaisesRegex(RuntimeError, "certificate differ"):
                    changed = coverage | {"obligations": [measured | {key: value}]}
                    qualification.check_evidence(directory, changed, receipt)
            with self.assertRaisesRegex(RuntimeError, "certificate differ"):
                qualification.check_evidence(directory, coverage, receipt | {"base": "old"})
            with self.assertRaisesRegex(RuntimeError, "certificate differ"):
                qualification.check_evidence(directory, coverage | {"base": "old"}, receipt)
            for counts in ({"expanded": 1}, {"direct": True}, {"direct": 1, "other": 0}):
                with self.assertRaisesRegex(RuntimeError, "proof counts"):
                    qualification.check_evidence(directory, coverage | {"translation_counts": counts}, receipt)
            link = Path(tmp) / "alias.evidence"
            link.symlink_to(directory, target_is_directory=True)
            with self.assertRaisesRegex(RuntimeError, "local evidence directory"):
                qualification.check_evidence(link, coverage, receipt)
            original = Path(tmp) / "saved"
            path.rename(original)
            path.symlink_to(original)
            with self.assertRaisesRegex(RuntimeError, "regular certificate"):
                qualification.check_evidence(directory, coverage, receipt)
            path.unlink()
            path.write_bytes(raw + b" ")
            with self.assertRaisesRegex(RuntimeError, "digest"):
                qualification.check_evidence(directory, coverage, receipt)
            path.unlink()
            with self.assertRaisesRegex(RuntimeError, "inventory"):
                qualification.check_evidence(directory, coverage, receipt)
            path.write_bytes(raw)
            (path.parent / "extra").write_bytes(raw)
            with self.assertRaisesRegex(RuntimeError, "inventory"):
                qualification.check_evidence(directory, coverage, receipt)

    def test_standalone_coverage_rejects_duplicate_ids_and_boolean_counts(self):
        measured = row("bytes::read#s1.bounds.1", True)
        coverage = {"package": "bytes", "open": 0, "replayed": 1, "total": 1,
                    "definition_admission_error": None, "unadmitted_definitions": [], "obligations": [measured]}
        qualification.check_coverage("bytes", coverage, 1)
        for key in ("open", "total", "replayed"):
            with self.subTest(key=key), self.assertRaisesRegex(RuntimeError, "incomplete"):
                qualification.check_coverage("bytes", coverage | {key: bool(coverage[key])}, 1)
        duplicate = coverage | {"obligations": [measured, measured], "total": 2, "replayed": 2}
        with self.assertRaisesRegex(RuntimeError, "incomplete"):
            qualification.check_coverage("bytes", duplicate, 2)

    def test_source_edits_require_the_original_goal_order_and_classes(self):
        with TemporaryDirectory() as tmp:
            package = Path(tmp) / "lib"
            path = package / "src/codec.mkt"
            path.parent.mkdir(parents=True)
            original = "fn encode() -> u8 {\n    7\n}\n"
            path.write_text(original)
            first = "codec::encode#s1.bounds.1"
            second = "codec::encode#s3.postcondition.1"
            report = {"obligations": [row(first, True) | {"class": "bounds"}, row(second, True) | {"class": "postcondition"}]}
            edits = [("codec", "encode", "7", "8", "s3.postcondition.1")]
            goals = [{"kind": "obligation", "id": first, "status": "proved", "class": "bounds"},
                     {"kind": "obligation", "id": second, "status": "open", "class": "postcondition"}]

            def prove(command, *, cwd, **kwargs):
                self.assertEqual(command[-2:], ["--item", "codec::encode"])
                self.assertNotEqual(cwd, package)
                self.assertEqual((cwd / "src/codec.mkt").read_text(), original.replace("7", "8"))
                messages = emitted + [{"kind": "diagnostic", "code": "K0201"}]
                return SimpleNamespace(returncode=1, stdout="\n".join(map(json.dumps, messages)))

            with patch.object(qualification.subprocess, "run", side_effect=prove), redirect_stdout(StringIO()):
                emitted = goals
                qualification.check_source_edits("tool", package, {}, report, edits)
                for emitted in (goals[::-1], goals[1:], [goals[0], goals[1] | {"class": "bounds"}]):
                    with self.assertRaisesRegex(RuntimeError, "Changed obligation"):
                        qualification.check_source_edits("tool", package, {}, report, edits)
                emitted = [goals[0], goals[1] | {"status": "proved"}]
                with self.assertRaises(ValueError):
                    qualification.check_source_edits("tool", package, {}, report, edits)
                self.assertEqual(path.read_text(), original)

    def test_false_witness_reaches_the_checker_and_leaves_the_release_intact(self):
        goal = "test::copy#s5.bounds.1"

        def address(data):
            return "sha256:" + hashlib.sha256(b"makoto.evidence.v1\0" + data).hexdigest()

        with TemporaryDirectory() as tmp:
            package = Path(tmp) / "test"
            folder = package / "target/release"
            evidence = folder / "test.evidence"
            evidence.mkdir(parents=True)
            (package / "Kamotsu.lock").write_bytes(b"original")
            witness = {"id": goal, "translation": "direct", "weights": [[1, 5], [2]]}
            raw = json.dumps(witness).encode()
            (evidence / address(raw)[7:]).write_bytes(raw)
            record = {"id": goal, "class": "bounds", "evidence": address(raw)}
            (folder / "test.ofuda").write_text(json.dumps({"obligations": [record]}))
            before = qualification.snapshot(package)

            def verify(command, **kwargs):
                self.assertEqual(kwargs["cwd"], package)
                changed = command[-2]
                self.assertNotEqual(changed.parent, folder)
                updated = json.loads(changed.read_bytes())["obligations"][0]
                files = list(changed.with_suffix(".evidence").iterdir())
                self.assertEqual(len(files), 1)
                blob = files[0].read_bytes()
                self.assertEqual(updated["evidence"], address(blob))
                self.assertEqual(files[0].name, address(blob)[7:])
                self.assertEqual(json.loads(blob), witness | {"weights": [[0, 0], [2]]})
                return SimpleNamespace(returncode=code, stdout=json.dumps(diagnostic), stderr="")

            with patch.object(qualification.subprocess, "run", side_effect=verify), redirect_stdout(StringIO()):
                diagnostic = {"code": "K0402", "message": goal, "notes": ["K0207"]}
                code = 1
                qualification.reject_zero_weights("tool", package, {}, goal)
                for code, reason in ((0, "K0207"), (1, "wrong hash")):
                    diagnostic["notes"] = [reason]
                    with self.assertRaisesRegex(RuntimeError, "arithmetic rejection"):
                        qualification.reject_zero_weights("tool", package, {}, goal)
            self.assertEqual(before, qualification.snapshot(package))
            self.assertEqual(list(Path(tmp).iterdir()), [package])


class BoundaryCases(unittest.TestCase):
    def test_world_windows_have_independent_headers_and_cover_every_small_split(self):
        schema = hashlib.sha256(b"norito:v1:type-name\0iroha.sumeragi.world-state-snapshot.v1").digest()[:16]
        endpoints, invalid = set(), set()
        contiguous, split = 0, 0
        for row in archived("boundaries", "window"):
            label, raw, lo, hi, cuts, encoded = row.split()
            self.assertEqual(label, "window")
            data = bytes.fromhex(raw) if raw != "-" else b""
            start, end = int(lo), int(hi)
            joins = list(map(int, cuts.split(",")))
            self.assertEqual(joins, sorted(set(joins)))
            self.assertTrue(all(0 <= j <= len(data) for j in joins))
            if len(data) == 4 and max(start, end) <= 4:
                self.assertEqual(joins, list(range(5)))
                endpoints.add((start, end))
            if start <= end <= len(data):
                body = data[start:end]
                frame = bytes.fromhex(encoded)
                self.assertEqual(frame[:23], b"NRT0\0\0" + schema + b"\0")
                self.assertEqual(frame[23:31], len(body).to_bytes(8, "little"))
                self.assertEqual(frame[31:39], xz_checksum(body) if body else bytes(8))
                self.assertEqual(frame[39:], b"\x02" + body)
                runs = 3
            else:
                self.assertEqual(encoded, "-")
                invalid.add((start, end))
                runs = 1
            contiguous += runs
            split += runs * len(joins)
        self.assertEqual(endpoints, {(a, b) for a in range(5) for b in range(5)})
        limit = 2**64 - 1
        self.assertTrue({(5, 5), (4, 5), (0, limit), (limit, 0), (limit, limit)} <= invalid)
        # Six malformed joins and eight existing full-payload split calls.
        self.assertEqual((contiguous, split + 6 + 8), (67, 349))

    def test_decimal_width_transitions_and_twos_complement_extremes(self):
        actual = {}
        for line in archived("boundaries", "decimal"):
            tag, kind, raw, text = line.split()
            self.assertEqual(tag, "decimal")
            width = int(kind[1:]) // 8
            signed = kind[0] == "i"
            value = int.from_bytes(int(raw, 16).to_bytes(width, "big"), "big", signed=signed)
            self.assertEqual(bytes.fromhex(text), str(value).encode())
            actual.setdefault(kind, []).append(value)
        self.assertEqual(set(actual), {"u64", "i64", "u128", "i128"})
        for kind, values in actual.items():
            bits = int(kind[1:])
            signed = kind.startswith("i")
            limit = 1 << (bits - signed)
            expected = {0, 1, limit - 1, -limit if signed else 0}
            power = 10
            while power < limit:
                expected.update([power - 1, power])
                if signed:
                    expected.update([1 - power, -power])
                power *= 10
            self.assertCountEqual(values, expected, kind)

    def test_timestamps_and_nonces_agree_in_signed_bytes_and_headers(self):
        stamps = {"GET": [], "POST": []}
        for line in archived("boundaries", "GET", "POST"):
            method, stamp, *fields = line.split()
            network, path, account, challenge, signature, digest, message, headers = map(bytes.fromhex, fields)
            stamps[method].append(int(stamp))
            clock = str(int(stamp)).encode()
            get = method == "GET"
            nonce = challenge[:12].hex().encode() if get else base64.b64encode(challenge[:12], altchars=b"-_")
            body = hashlib.sha256(b"" if get else b"request body").hexdigest().encode()
            self.assertEqual(digest, hashlib.sha256(b"request body").digest())
            # The binary network identifier itself contains a newline.
            self.assertEqual(message.rsplit(b"\n", 5), [
                b"iroha.app.request.network.v1\0" + network + method.encode(), path, b"", body, clock, nonce,
            ])
            expected = [b"X-Iroha-Account: " + account, b"X-Iroha-Signature: " + base64.b64encode(signature),
                        b"X-Iroha-Timestamp-Ms: " + clock, b"X-Iroha-Nonce: " + nonce]
            if get:
                expected.append(b"X-Iroha-Finality-Challenge: " + challenge.hex().encode())
            self.assertEqual(headers.split(b"\r\n"), expected + [b""])
            if int(stamp) == 2**64 - 1:
                self.assertEqual(len(path), 1024)
        for values in stamps.values():
            self.assertCountEqual(values, [1, 2**64 - 1] + [n for k in range(1, 20) for n in (10**k - 1, 10**k)])

    def test_block_driver_counts_each_length_octet_and_peer_truncation(self):
        # The driver flips each length octet separately, including the outer
        # length that grows one label before the inner length does.
        length_octets = 126 * 2 + 3 + 4
        peer_size = 1 + 8 + 2 * 33
        self.assertEqual(comparisons("blocks"), {
            "chain_id::encode": 128 * 2 + 5, "chain_id::decode": 128 * 4 + length_octets,
            "peer_id::write_ed25519": 4 * 2, "peer_id::ed25519_key": 4 * (2 + peer_size + 11 + 32),
        })

    def test_domain_driver_checks_each_prefix_and_retries_every_refusal(self):
        # A terminating byte works only for genesis width 4 or odd-tag network width 37.
        retries = 127 + 128 + 127
        batches = 3 * 3 * 3  # data, cursor ranges, remaining counts
        self.assertEqual(comparisons("domain"), {
            "signed_payload::start": 3, "signed_payload::push": 768 + retries, "payload::read_length": 256,
            "asset_amount_isi::next": batches, "asset_amount_isi::batch_gas": batches,
        })

    def test_split_response_ranges_and_resealed_mutations(self):
        self.assertEqual(xz_checksum(b"123456789"), bytes.fromhex("fa3919dfbbc95d99"))
        accepted, rejected = [], []
        for line in archived("boundaries", "packet"):
            _, raw, _, _, _, cuts, spans = line.split()
            wire = bytes.fromhex(raw)
            valid = (len(wire) == 40 + int.from_bytes(wire[23:31], "little")
                     and xz_checksum(wire[40:]) == wire[31:39])
            if spans == "-":
                rejected.append(valid)
                continue
            self.assertTrue(valid)
            start, stop, world, end, keys, tail = map(int, spans.split(","))
            accepted.append(stop - start)
            self.assertEqual(wire[start:stop], bytes(range(97, 97 + stop - start)))
            self.assertEqual(wire[world:end], bytes(range(129)))
            self.assertEqual(wire[keys:tail], b"Contract keys")
            joins = set(map(int, cuts.split(",")))
            self.assertTrue({0, 39, 40, world - 2, world - 1, world, len(wire)} <= joins)
        self.assertCountEqual(accepted, [42, 47])
        self.assertCountEqual(rejected, [False] * 2 + [True] * 7)

    def test_epoch_generation_binds_ordered_keys_and_frame_binds_proofs(self):
        seen = []
        for line in archived("formation", "epoch"):
            _, count, mode, last, *columns = line.split()
            n = int(count)
            seen.append((n, int(mode)))
            self.assertEqual(int(last), 0xfedcba9876543210 if int(mode) else 2**64 - 1)
            keys, proofs, generation, frame, digest = map(bytes.fromhex, columns)
            self.assertEqual((len(keys), len(proofs), len(frame)), (48 * n, 96 * n, 338 + 215 * n))
            roster = [keys[i:i + 48] for i in range(0, len(keys), 48)]
            self.assertEqual(roster, sorted(set(roster)))
            prefix = b"iroha:validator-generation:v1\0\1\0" + bytes(range(32)) + bytes(8)
            self.assertEqual(generation, hashlib.sha256(prefix + n.to_bytes(4, "little") + keys).digest())
            self.assertIn(generation, frame)
            self.assertEqual(frame[31:39], xz_checksum(frame[40:]))
            members = frame[-33 - n * 215:-33]
            for i, key in enumerate(roster):
                member = members[215 * i:215 * (i + 1)]
                self.assertEqual(member[15:111:2], key)
                self.assertEqual(member[-96:], proofs[96 * i:96 * (i + 1)])
            h = hashlib.blake2b(b"iroha:native-validator-epoch:v1\0" + frame, digest_size=32).digest()
            self.assertEqual(digest, h[:-1] + bytes([h[-1] | 1]))
        self.assertCountEqual(seen, [(4, 0), (7, 1), (31, 1)])


class ReferenceCases(unittest.TestCase):
    def test_peer_authority_frames_match_the_two_rust_commitments(self):
        sender = bytes.fromhex("b425c1f66c96a8b9425833a023ad8fbd96747f2c37c169fc"
                               "9db3e730f5bc1945170999ba2ee2455f993fc642b117f13b")
        receiver = bytes.fromhex("ad6c0a98d68484700e8f69143d02ad5c63054acb959353ff"
                                 "a64c5b6178390090d5aac78a50bf8499baa32f9797037b87")
        for bind, size, expected in [
            (False, 465, "f42bb3670e437cbe35708dea5a93ad8196ebca8d97487492a82569bf8cb1a51f"),
            (True, 531, "1eab62665796edbb97c708c2dfd870521215e046c8f04a8e29e37b7fd6056739"),
        ]:
            wire = authority.frame(bytes([161]) * 32, sender, receiver,
                                   bytes([51]) * 32, bytes([85]) * 32, bytes([119]) * 32, bind)
            self.assertEqual(len(wire), size)
            marked = bytearray(hashlib.blake2b(wire, digest_size=32).digest())
            marked[-1] |= 1
            self.assertEqual(marked.hex(), expected)

    def test_version_diagnostic_headers_cross_each_length_separately(self):
        for n, outer, inner in ((0, "0d", "08"), (114, "7f", "7a"), (115, "8001", "7b"),
                                (119, "8401", "7f"), (120, "8601", "8001"),
                                (16369, "ff7f", "f97f"), (16370, "808001", "fa7f")):
            head = bytes.fromhex("01fe" + outer + "01000000" + inner) + n.to_bytes(8, "little")
            self.assertEqual(version_compare.header(n, 254), head)
            data = b"_" + head + bytes(n) + b"_"
            self.assertEqual(version_compare.expected_read(data, 1, len(data) - 1),
                             (254, 1 + len(head), len(data) - 1))
            self.assertIsNone(version_compare.expected_read(data, 1, len(data)))
            self.assertIsNone(version_compare.expected_read(data, 1, len(data) - 2))
        # An overlong inner prefix adds a byte while the outer length remains canonical.
        for wire in ("01fe0e010000008800", "01fe8d000100000008", "8100fe0d0100000008"):
            data = bytes.fromhex(wire) + bytes(8)
            self.assertIsNone(version_compare.expected_read(data, 0, len(data)))

    def test_peer_id_oracle_requires_exact_tags_lengths_and_prefixes(self):
        for tag, (_, width) in enumerate(peer_compare.READERS):
            changes = 0
            head = bytes([10 + 2 * width, width + 1]) + bytes(7) + bytes([1, tag])
            for kind, data, start, end, expected in peer_compare.cases(tag, width):
                record = data[start:end]
                valid = (len(record) == end - start == 11 + 2 * width and record[:11] == head
                         and record[11::2] == bytes([1]) * width and (tag != 1 or record[12] in (2, 3)))
                self.assertEqual(expected, record[12::2] if valid else None)
                changes += kind == "substitution"
            self.assertEqual(changes, (11 + 2 * width) * 255)

    def test_single_row_oracle_checks_both_extents_and_exact_lowercase_bytes(self):
        for b in range(256):
            raw = bytes([b])
            expected = row_compare.expected(raw + b"/", 1, b"\xab\x01", 1)
            if raw.isalnum() or b in b"_.":
                self.assertEqual(expected, b'{"rows":[{"table":"' + raw + b'","key_hex":"ab"}]}')
            else:
                self.assertIsNone(expected)
        for tn, kn in ((0, 1), (2, 1), (1, 2), (2**64 - 1, 1), (1, 2**64 - 1)):
            self.assertIsNone(row_compare.expected(b"a", tn, b"x", kn))
        table = b"z" * 257
        key = b"\xf0" * 4097
        self.assertEqual(len(row_compare.expected(table, 256, key, 4096)), 8484)
        self.assertIsNone(row_compare.expected(table, 257, key, 0))
        self.assertIsNone(row_compare.expected(table, 1, key, 4097))

    def test_shared_comparisons_reject_the_previous_short_header_suite(self):
        for peer, cases in ((True, (20, 68)), (False, (15, 48))):
            expected = shared.comparisons(peer)
            summary = f"{cases[0]} tests, {cases[1]} examples"
            rows = [f"{op} matched {n} cases" for op, n in expected.items()]
            output = "\n".join([summary, *rows])
            check_comparisons(output, expected, cases=cases)
            if not peer:
                self.assertEqual(expected["httparse::header_end"], 685)
                self.assertEqual(expected["httparse::response"], 338)
                with self.assertRaises(ValueError):
                    check_comparisons(output.replace("685 cases", "169 cases"), expected, cases=cases)
                with self.assertRaises(ValueError):
                    check_comparisons(output.replace("338 cases", "337 cases"), expected, cases=cases)
            with self.assertRaises(ValueError):
                check_comparisons(output, shared.comparisons(not peer), cases=cases)

    def test_minimal_block_digest_requires_five_exact_absent_fields(self):
        valid = set()
        for data, start, end, accepted in block_compare.digest_cases():
            if end - start <= 10:
                self.assertEqual(accepted, end - start == 10 and data[start:end] == b"\x01\x00" * 5)
            if accepted:
                valid.add(data[start:end])
        self.assertEqual(len(valid), 32)

    def test_compiled_option_oracle_checks_exact_extent_and_positive_words(self):
        total = 0
        for layout in range(3):
            for width in (*range(10), 2**64 - 1):
                for data, start, end, expected in wire_compare.option_cases(layout, width):
                    total += 1
                    result = None
                    if start < end <= len(data):
                        field = data[start:end]
                        if field == b"\0":
                            result = 0
                        elif width in (2, 4, 8):
                            prefix = b"\x01" + width.to_bytes(8 if layout == 0 else 1, "little")
                            if field.startswith(prefix) and len(field) == len(prefix) + width:
                                result = int.from_bytes(field[-width:], "little") or None
                    self.assertEqual(result, expected, (layout, width, data, start, end))
        self.assertEqual(total, 40455)

    def test_signer_extraction_requires_unique_ordered_boundaries(self):
        extract = signer_compare.section
        self.assertEqual(extract("head\nfirst\nbody\nlast\ntail", "first", "last"), "first\nbody\n")
        for body in ("first", "last", "last first", "first first last", "first last last"):
            with self.subTest(body=body), self.assertRaisesRegex(RuntimeError, "signer section"):
                extract(body, "first", "last")

    def test_compiled_signature_oracle_covers_every_byte_substitution_once(self):
        original = bytes((157 * i + 3) % 256 for i in range(64))
        header = bytes.fromhex("88014000000000000000")
        base = header + b"".join(bytes((1, byte)) for byte in original)
        changes = set()
        for kind, wire, expected in wire_compare.signature_cases():
            if kind != "substitution":
                continue
            self.assertEqual(len(wire), 138)
            changed, = [i for i, (x, y) in enumerate(zip(wire, base)) if x != y]
            self.assertNotIn((changed, wire[changed]), changes)
            changes.add((changed, wire[changed]))
            valid = wire[:10] == header and wire[10::2] == bytes([1]) * 64
            self.assertEqual(expected, wire[11::2] if valid else None)
        self.assertEqual(len(changes), 138 * 255)

    def test_numeric_frame_signed_limits_and_noncanonical_decimals(self):
        rows = [line.split() for line in archived("numeric_frame")]
        verdicts = {}
        for kind, start, end, data, valid in rows:
            lo, hi = int(start), int(end)
            if lo <= hi <= len(data) // 2:
                verdicts.setdefault((int(kind), data[2 * lo:2 * hi]), valid == "1")
        minimum = bytes.fromhex(
            "4e525430000007c039457363b9e1d36bbd31d93dec4a000c00000000000000"
            "5bc414dbaaf80bde00080000000000000000000080")
        self.assertIs(verdicts[0, minimum.hex()], True)

        def frame(kind, raw, scale):
            body = len(raw).to_bytes(4, "little") + raw
            if kind:
                body += bytes([scale])
            schema = bytes.fromhex(NUMERIC_SCHEMAS[kind])
            return (b"NRT0\0\0" + schema + b"\0" + len(body).to_bytes(8, "little")
                    + xz_checksum(body) + b"\0" + body).hex()

        self.assertEqual(frame(0, (-2**63).to_bytes(8, "little", signed=True), 0), minimum.hex())
        for kind, raw, scale, valid in ((1, b"\xf6", 1, False), (1, b"\xff", 28, True),
                                        (2, b"\xff", 0, False), (2, b"\x01", 29, False)):
            self.assertIs(verdicts[kind, frame(kind, raw, scale)], valid)
        self.assertIs(verdicts[1, frame(0, b"\x01", 0)], False)

    def test_numeric_frame_reference_windows(self):
        cases = archived("numeric_frame")
        self.assertEqual(len(cases), 3288)
        windows = set()
        for case in cases:
            kind, start, end, data, valid = case.split()
            lo, hi, buf = int(start), int(end), bytes.fromhex(data)
            if valid == "1":
                self.assertTrue(0 <= lo < hi <= len(buf))
                self.assertEqual(buf[lo:lo + 4], b"NRT0")
                self.assertEqual(buf[lo + 6:lo + 22].hex(), NUMERIC_SCHEMAS[int(kind)])
                self.assertEqual(hi - lo - 40, int.from_bytes(buf[lo + 23:lo + 31], "little"))
                windows.add((kind, lo > 0))
        self.assertEqual(windows, {(kind, offset) for kind in "012" for offset in (True, False)})

    def test_merkle_model_includes_full_and_empty_blocks(self):
        leaves = archived("streams", "leaf")
        self.assertEqual(len(leaves), 68)
        for line, size in zip(leaves[-3:], [0, 128, 256]):
            _, data, digest, _ = line.split()
            raw = bytes.fromhex(data.replace("-", ""))
            self.assertEqual(len(raw), size)
            h = hashlib.blake2b(raw, digest_size=32).digest()
            self.assertEqual(bytes.fromhex(digest), h[:-1] + bytes([h[-1] | 1]))

    def test_noncanonical_encodings_keep_consistent_embedded_hashes(self):
        rows = archived("kem", "kem")
        self.assertEqual(len(rows), 3)
        for size, row in zip([800, 1184, 1568], rows):
            _, _, public, expanded, low, high = row.split()
            pk = bytes.fromhex(public)
            sk = bytes.fromhex(expanded)
            self.assertEqual(len(pk), size)
            self.assertEqual(len(sk), 2 * size + 32)
            self.assertEqual(sk[size - 32:-64], pk)
            self.assertEqual(sk[-64:-32], hashlib.sha3_256(pk).digest())
            for pair, digest in [((3329, 3328), low), ((3328, 3329), high)]:
                head = (pair[0] + (pair[1] << 12)).to_bytes(3, "little")
                self.assertEqual(hashlib.sha3_256(head + pk[3:]).hexdigest(), digest)

    def test_peer_records_match_published_aead_vectors(self):
        # RFC 8439 section 2.8.2 and draft-irtf-cfrg-xchacha section A.1.
        key = bytes(range(128, 160))
        aad = bytes.fromhex("50515253c0c1c2c3c4c5c6c7")
        message = (b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip "
                   b"for the future, sunscreen would be it.")
        for nonce, prefix, tag in (
            (bytes.fromhex("070000004041424344454647"), "d31a8d34648e60db", "1ae10b594f09e26a7e902ecbd0600691"),
            (bytes(range(64, 88)), "bd6d179d3e83d43b", "c0875924c1c7987947deafd8780acf49"),
        ):
            record = peer_bytes.seal(key, nonce, aad, message)
            self.assertEqual(len(record), len(message) + 16)
            self.assertEqual(record[:8].hex(), prefix)
            self.assertEqual(record[-16:].hex(), tag)

    def test_stream_and_authenticator_known_answers(self):
        self.assertEqual(ciphers.chacha(bytes(32), bytes(16)).hex(),
                         "76b8e0ada0f13d90405d6ae55386bd28bdd219b8a08ded1aa836efcc8b770dc7"
                         "da41597c5157488d7724e03fb8d84a376a43b8f41518a11cc387b669b2ee6586")
        self.assertEqual(ciphers.chacha(bytes(32), b"\x01" + bytes(15))[0], 0x9f)
        key = bytes.fromhex("85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b")
        self.assertEqual(ciphers.poly1305(key, b"Cryptographic Forum Research Group").hex(),
                         "a8061dc1305136c6c22b8baf0c0127a9")

    def test_prebuilt_driver_must_report_every_operation_once(self):
        output = "3 tests, 4 examples\nread matched 2 calls\nwrite matched 1 case\n"
        expected = {"read": 2, "write": 1}
        check_comparisons(output, expected)
        check_comparisons("5 tests, 14 examples\ntotal matched 1248 calls\n", {"total": 1248})
        for broken in ("", output * 2, output.splitlines()[0], output.replace("2 calls", "1 calls"),
                       output.replace("2 calls", "0 calls"), output.replace("read", "digest"),
                       output.partition("\n")[2], output + "write matched 1 case\n", output + "read stopped\n",
                       "\n".join(output.splitlines()[:2])):
            with self.assertRaises(ValueError):
                check_comparisons(broken, expected)

    def test_stream_examples_and_comparisons_must_both_run(self):
        header = "19 tests, 60 examples\n"
        body = "sm4_ccm::verify_tag matched 175 calls\n"
        expected = {"sm4_ccm::verify_tag": 175}
        check_comparisons(header + body, expected, cases=(19, 60))
        for broken in (body, header, header * 2 + body, header + body + header,
                       header.replace("19", "20") + body, header.replace("60", "59") + body,
                       header.replace("60 examples", "60") + body, header + body.replace("175", "98")):
            with self.subTest(broken=broken), self.assertRaises(ValueError):
                check_comparisons(broken, expected, cases=(19, 60))

    def test_checksum_variants_and_maximum_code_lengths(self):
        codes = {}
        for line in shared.checksums():
            _, variant, prefix, data, tail, encoded = line.split()
            codes[variant, bytes.fromhex(prefix), data] = bytes.fromhex(encoded)
            self.assertEqual(len(bytes.fromhex(tail)), 6)
        self.assertEqual(len(codes), 84)
        self.assertEqual(codes["0", b"a", "-"], b"a12uel5l")
        self.assertEqual(codes["1", b"a", "-"], b"a1lqfn3a")
        self.assertEqual(max(map(len, codes.values())), 1023)

    def test_geometry_mutations_preserve_the_frame_checksum(self):
        offers = [line.split() for line in shared.credit() if line.startswith("offer ")]
        self.assertEqual(len(offers), 68)
        self.assertEqual(sum(int(fields[1]) for fields in offers), 2)
        for fields in offers:
            wire = bytes.fromhex(fields[-1])
            self.assertEqual(len(wire), 304)
            self.assertEqual(int.from_bytes(wire[31:39], "little"), shared.crc64(wire[40:]))
            values = list(map(int, fields[2:-1]))
            counts, primary, private, maximum = (values[i:i + 6] for i in range(0, 24, 6))
            ok = (all(0 < x < 2**61 for x in counts)
                  and all(0 < x <= 2147483643 for x in maximum)
                  and all(n >= x + 580 for n, x in zip(primary, maximum))
                  and private[0] >= 3 * (maximum[0] + 580)
                  and private[4:] == [0, 0])
            self.assertEqual(int(fields[1]), ok)


class ExportCases(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for package, module in [("iroha_p2p", "peer"), ("iroha_config", "config")]:
            folder = self.root / package
            (folder / "src").mkdir(parents=True)
            manifest = f'[package]\nname = "{package}"\n[library]\nmodules = ["{module}"]\n'
            manifest += '[toolchain]\nmakoto = "0.2.0"\nproof_profile = "makoto-linear/4"\n'
            if package == "iroha_p2p":
                manifest += '[dependencies]\niroha_config = { path = "../iroha_config" }\n'
            (folder / "Kamotsu.toml").write_bytes(manifest.encode())
        (self.root / "iroha_p2p/src/peer.mkt").write_bytes(b"fn run() {}\n")
        dep = self.root / "iroha_config"
        (dep / "src/config.mkt").write_bytes(b"fn read() {}\n")
        (dep / "src/config.spec.mkt").write_bytes(b"// spec\n")
        (dep / "src/config.proof.mkt").write_bytes(b"// proof\n")
        (dep / "Kotowari.toml").write_bytes(b"[policy]\n")
        (dep / "proofs/config").mkdir(parents=True)
        (dep / "proofs/config/read.proof").write_bytes(b"proof\n")

    def test_closed_tests_selects_only_the_root(self):
        before = {f: f.read_bytes() for f in self.root.rglob("*") if f.is_file()}
        export.select_closed_tests(self.root, "iroha_p2p")
        root = self.root / "iroha_p2p/Kamotsu.toml"
        before[root] = before[root].replace(b"makoto-linear/4", b"makoto-linear/5")
        self.assertEqual(before, {f: f.read_bytes() for f in before})
        self.assertNotEqual(report.inventory(self.root)[2], TREE)
        with self.assertRaisesRegex(ValueError, "Expected the original"):
            export.select_closed_tests(self.root, "iroha_p2p")
        root.write_bytes(before[root].replace(b"makoto-linear/5", b"makoto-linear/6"))
        with self.assertRaisesRegex(ValueError, "explicit 0.2.0"):
            export.select_closed_tests(self.root, "iroha_p2p")

    def test_current_tree_covers_both_libraries(self):
        self.assertEqual(report.inventory(self.root), ("iroha_p2p", {"peer"}, TREE))
        for file in self.root.glob("*/**/*"):
            if file.is_file():
                with self.subTest(file=file):
                    original = file.read_bytes()
                    file.write_bytes(original + b"\n")
                    self.assertNotEqual(report.inventory(self.root)[2], TREE)
                    file.write_bytes(original)

    def test_driver_can_be_built_beside_an_exported_package_of_the_same_name(self):
        (self.root / "blake3").mkdir()
        with patch("subprocess.run") as run:
            driver = compile_driver(self.root, "blake3", self.root / "iroha_p2p", TREE)
        self.assertEqual(run.call_args.args[0],
                         ["sh", check.HERE / "driver.sh", self.root / "iroha_p2p", TREE, driver, "blake3"])
        driver.touch(exist_ok=False)

    def test_driver_without_runtime_contracts_or_passing_tests_is_refused(self):
        driver = self.root / "answers"
        tests = self.root / "answers-tests"
        good = "echo Makoto runtime check failed; exit 101"
        for control, suite, error in [(good, "exit 0", None), ("exit 0", "exit 0", ValueError),
                                      ("echo another error; exit 101", "exit 0", ValueError),
                                      (good, "exit 101", subprocess.CalledProcessError)]:
            driver.write_text(f'#!/bin/sh\nif [ "$1" = --contract-control ]; then {control}; fi\necho "$2" && cat\n')
            tests.write_text(f"#!/bin/sh\n{suite}\n")
            for path in (driver, tests):
                path.chmod(0o755)
            with self.subTest(control=control, suite=suite):
                if error:
                    with self.assertRaises(error):
                        check.run_driver(driver, "bytes", TREE, b"cases\n", self.root)
                else:
                    self.assertEqual(check.run_driver(driver, "bytes", TREE, b"cases\n", self.root),
                                     "bytes\ncases\n")


if __name__ == "__main__":
    unittest.main()
