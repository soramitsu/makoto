"""Offline regression tests for the trial source inventory and coverage counts."""
import base64
from contextlib import redirect_stdout
import csv
import hashlib
from io import StringIO
import json
import lzma
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import report
    from .diagnostics.blake3 import reference_bytes
    from .diagnostics import blocks, boundaries, ciphers, formation, indices, lattice, shared, streams, transactions
    from .diagnostics import arithmetic, controls, domain, field_hash, interface_cases, peer_bytes
    from .diagnostics.check import (check_baseline, check_comparisons, check_linked, check_record_comparisons,
                                    compile_driver, open_inventory, regression_files)
else:
    import report
    from diagnostics.blake3 import reference_bytes
    from diagnostics import blocks, boundaries, ciphers, formation, indices, lattice, shared, streams, transactions
    from diagnostics import arithmetic, controls, domain, field_hash, interface_cases, peer_bytes
    from diagnostics.check import (check_baseline, check_comparisons, check_linked, check_record_comparisons,
                                    compile_driver, open_inventory, regression_files)

from libraries.studies import qualification


TREE = "sha256:78f0e85b9704c4c00470873d49bd71446b56cabd463f66a325abb12418fbdc11"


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

    def test_field_vectors_bind_both_generators_to_the_original_outputs(self):
        rows = field_hash.vector_data().splitlines()
        self.assertEqual(len(rows), 384)
        for row in rows:
            ghash, polyval = row.split()
            self.assertEqual((len(ghash), len(polyval)), (32, 64))
        for key in ("GHASH", "POLYVAL"):
            with patch.object(field_hash, key, "0" * 64), self.assertRaisesRegex(RuntimeError, "RustCrypto"):
                field_hash.vector_data()

    def test_only_the_one_shot_bound_can_change(self):
        old = "requires data.len() <= 2305843009213693951"
        new = "requires data.len() <= 2305843009213693952"
        edits = [case[2:4] for case in controls.INTERFACES if case[:2] == ("sm3", "digest")]
        self.assertEqual(edits, [(old, new)])
        head = "pub fn digest(data: &[u8]) -> [u8; 32]\n    "
        prefix = "pub fn update(data: &[u8]) -> bool\n    " + old + "\n"
        tail = "\n    ensures result == finished(appended(EMPTY, data, 0, data.len()));\n"
        digest = head + old + tail
        changed = controls.mutate(prefix + digest, "sm3", "digest", old, new)
        self.assertEqual(changed, prefix + head + new + tail)
        for invalid in (prefix, prefix + digest * 2, head + old + "0" + tail, head + old + ";\n"):
            with self.assertRaisesRegex(RuntimeError, "one-shot"):
                controls.mutate(invalid, "sm3", "digest", old, new)

    def test_decimal_review_covers_implementation_and_specification(self):
        data = {"itoa.mkt": b"original", "itoa.proof.mkt": b"lemmas", "itoa.spec.mkt": b"contract"}
        pins = {name: hashlib.sha256(body).hexdigest() for name, body in data.items()}
        with patch.dict(arithmetic.PINS, pins):
            arithmetic.validate(data)
            for name in data:
                with self.assertRaisesRegex(ValueError, name):
                    arithmetic.validate(data | {name: data[name] + b" edit"})

    def test_interface_probes_reject_partial_or_undecided_runs(self):
        queries = "12 tests, 60 examples and 60869 checks held\n"
        signed = "".join(f"ed25519_dalek::{method} Returned(Bool(true)), 5 steps, 2 held, 0 unknown\n"
                         for method in ("verify_strict", "verify_prime_order_range"))
        interface_cases.validate("queries", queries)
        interface_cases.validate("ed_rfc", signed)
        for bad in ("", signed.splitlines()[0], signed.replace("0 unknown", "1 unknown"),
                    signed.replace("true", "false"), signed.replace("verify_prime_order_range", "verify_strict")):
            with self.assertRaises(RuntimeError):
                interface_cases.validate("ed_rfc", bad)
        for bad in ("", queries.replace("60", "59"), queries.replace("60869", "0")):
            with self.assertRaises(RuntimeError):
                interface_cases.validate("queries", bad)


class BoundaryCases(unittest.TestCase):
    def test_decimal_width_transitions_and_twos_complement_extremes(self):
        actual = {}
        for line in boundaries.decimal_cases():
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
        for line in boundaries.requests():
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

    def test_compact_lengths_change_at_inner_and_outer_boundaries(self):
        for field in (boundaries.field, formation.field):
            for n, prefix in [(0, b"\0"), (127, b"\x7f"), (128, b"\x80\x01"),
                              (16383, b"\xff\x7f"), (16384, b"\x80\x80\x01")]:
                self.assertEqual(field(b"A" * n), prefix + b"A" * n)
            for n, prefix in [(126, b"\x7f\x7e"), (127, b"\x80\x01\x7f"), (128, b"\x82\x01\x80\x01")]:
                self.assertEqual(field(field(b"A" * n)), prefix + b"A" * n)

    def test_block_driver_counts_each_length_octet_and_peer_truncation(self):
        # The Rust driver flips each length octet separately, including the outer
        # length that grows one label before the inner length does.
        length_octets = 126 * 2 + 3 + 4
        peer_size = 1 + 8 + 2 * 33
        expected = {"chain_id::encode": 128 * 2 + 5, "chain_id::decode": 128 * 4 + length_octets,
                    "peer_id::write_ed25519": 4 * 2, "peer_id::ed25519_key": 4 * (2 + peer_size + 11 + 32)}
        for name in ("iroha", "iroha_p2p"):
            with (
                patch("sys.argv", ["blocks.py", "."]),
                patch.object(blocks, "inventory", return_value=(name, {}, TREE)),
                patch.object(blocks, "run_comparisons") as run,
                redirect_stdout(StringIO()),
            ):
                blocks.main()
            run.assert_called_once_with("blocks", None, Path.cwd() / name, TREE, b"", expected)

    def test_domain_driver_checks_each_prefix_and_retries_every_refusal(self):
        # A terminating byte works only for genesis width 4 or odd-tag network width 37.
        retries = 127 + 128 + 127
        batches = 3 * 3 * 3  # data, cursor ranges, remaining counts
        expected = {"signed_payload::start": 3, "signed_payload::push": 768 + retries,
                    "payload::read_length": 256, "asset_amount_isi::next": batches,
                    "asset_amount_isi::batch_gas": batches}
        with (
            patch("sys.argv", ["domain.py", "."]),
            patch.object(domain, "inventory", return_value=("iroha", {}, TREE)),
            patch.object(domain, "run_comparisons") as run,
            redirect_stdout(StringIO()),
        ):
            domain.main()
        run.assert_called_once_with("domain", None, Path.cwd() / "iroha", TREE, b"", expected)

    def test_split_response_ranges_and_resealed_mutations(self):
        self.assertEqual(xz_checksum(b"123456789"), bytes.fromhex("fa3919dfbbc95d99"))
        accepted, rejected = [], []
        for line in boundaries.carriers():
            if not line.startswith("packet "):
                continue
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

    def test_fee_and_executed_wire_hashes_cross_two_blake_blocks(self):
        lengths = {"fee": [], "certificate": []}
        for line in transactions.cases():
            kind, size, digest, raw = line.split()
            wire = bytes.fromhex(raw)
            if kind == "fee":
                n = int(size) - 40
                width = 1 if n < 128 else 2
                self.assertEqual(len(wire), n + width)
                self.assertEqual(wire[0] >= 128, width == 2)
                self.assertEqual((wire[0] & 127) + (wire[1] << 7 if width == 2 else 0), n)
                preimage = bytes(4) + wire
            else:
                self.assertEqual(wire[24:40], b"\xa5" * 16)
                body = wire[41:] + b"\x01\x00"
                preimage = wire[:24] + len(body).to_bytes(8, "little") + xz_checksum(body) + wire[40:41] + body
                self.assertEqual(len(preimage), int(size))
            lengths[kind].append(len(preimage))
            h = hashlib.blake2b(preimage, digest_size=32).digest()
            self.assertEqual(bytes.fromhex(digest), h[:-1] + bytes([h[-1] | 1]))
        for sizes in lengths.values():
            self.assertEqual(len(set(sizes)), 12)
            self.assertTrue({127, 128, 129, 255, 256, 257} <= set(sizes))

    def test_epoch_generation_binds_ordered_keys_and_frame_binds_proofs(self):
        seen = []
        for line in formation.epoch_cases():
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
    def test_consensus_driver_must_run_all_comparisons_and_both_vote_outcomes(self):
        if __package__:
            from .diagnostics import consensus
        else:
            from diagnostics import consensus

        lines = [
            "10 tests, 54 examples and 34822 checks held",
            "sumeragi::exact_signers_prefix matched 2275 cases (99 accepted, 45392 checks held)",
            "sumeragi::global_authority_prefix matched 261 cases (10 accepted, 82468 checks held)",
            "qc_wire::decode matched 354 cases (8 accepted, 151623 checks held)",
            "epoch_boundary::authenticated_body matched 55 cases (6 accepted, 204870 checks held)",
            "Matched 24 vote digests and rejected 10 malformed frames (250082 checks held)",
        ]
        output = "\n".join(lines) + "\n"
        consensus.check_transcript(output)
        for broken in ("", output + lines[-1], "\n".join(lines[:-1]), output.replace(lines[1], lines[2]),
                       output.replace("54 examples", "44 examples"), output.replace("2275 cases", "2274 cases"),
                       output.replace("10 accepted", "9 accepted"), output.replace("151623 checks", "0 checks"),
                       output.replace("55 cases", "54 cases"), output.replace("24 vote", "23 vote"),
                       output.replace("10 malformed", "0 malformed"), output.replace("250082 checks", "0 checks")):
            with self.subTest(transcript=broken), self.assertRaisesRegex(ValueError, "consensus"):
                consensus.check_transcript(broken)

    def test_keccak_domain_and_padding_at_the_rate_boundary(self):
        self.assertEqual(streams.keccak256(b"").hex(),
                         "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
        for size in (0, 1, 135, 136, 137, 271, 272):
            data = bytes(i % 256 for i in range(size))
            self.assertEqual(streams.keccak256(data, 6), hashlib.sha3_256(data).digest())

    def test_merkle_model_includes_full_and_empty_blocks(self):
        leaves = list(streams.merkle_cases())
        self.assertEqual(len(leaves), 68)
        for line, size in zip(leaves[-3:], [0, 128, 256]):
            _, data, digest, _ = line.split()
            raw = bytes.fromhex(data.replace("-", ""))
            self.assertEqual(len(raw), size)
            h = hashlib.blake2b(raw, digest_size=32).digest()
            self.assertEqual(bytes.fromhex(digest), h[:-1] + bytes([h[-1] | 1]))

    def test_noncanonical_encodings_keep_consistent_embedded_hashes(self):
        rows = list(streams.kem_cases())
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

    def test_argon_rank_extremes_and_lane_restrictions(self):
        self.assertEqual(indices.relative(indices.LIMIT, 0), indices.LIMIT - 1)
        self.assertEqual(indices.relative(indices.LIMIT, indices.LIMIT), 1)
        self.assertEqual(indices.reference(2, 4, 0, 0, 1, 2, 0), 16)
        self.assertEqual(indices.reference(2, 4, 0, 1, 1, 0, 0), 2)
        with self.assertRaisesRegex(RuntimeError, "reference window"):
            indices.reference(2, 4, 0, 0, 1, 1, 0)

    def test_lattice_fixtures_require_the_reviewed_bytes(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for rel, read, kind in [("ml_dsa/conformance/known-answers.bin", lattice.signatures, "ML-DSA"),
                                    ("ml_kem/conformance/known_answers.json", lattice.known_answers, "ML-KEM")]:
                path = root / rel
                path.parent.mkdir(parents=True)
                path.write_bytes(b"changed")
                with self.assertRaisesRegex(RuntimeError, kind):
                    list(read(root))

    def test_record_driver_must_check_contracts_on_every_case(self):
        expected = "1172 single and 60 batch replies matched (6 accepted, 1232 with contracts, "
        checked = expected + "10589186 checks held)"
        check_record_comparisons(checked + "\n", expected)
        for broken in ("", checked.replace("1232", "65"), checked.replace("6 accepted", "0 accepted"),
                       checked.replace("10589186", "0"), checked + " trailing text"):
            with self.assertRaisesRegex(ValueError, "full record comparison"):
                check_record_comparisons(broken, expected)

    def test_prebuilt_driver_must_report_every_operation_once(self):
        output = "read matched 2 calls (6 checks held)\nwrite matched 1 case (7 checks held)\n"
        expected = {"read": 2, "write": 1}
        check_comparisons(output, expected)
        check_comparisons("1248 calls matched with 8 checks held", {"total": 1248})
        for broken in ("", output * 2, output.splitlines()[0], output.replace("2 calls", "1 calls"),
                       output.replace("6 checks", "0 checks"), output.replace("read", "digest")):
            with self.assertRaises(ValueError):
                check_comparisons(broken, expected)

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


class TrialReport(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for package, module in [("iroha_p2p", "peer"), ("iroha_config", "config")]:
            folder = self.root / package
            (folder / "src").mkdir(parents=True)
            manifest = f'[package]\nname = "{package}"\n[library]\nmodules = ["{module}"]\n'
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
        self.data = dict(package="iroha_p2p", source_tree=TREE, profile="makoto-linear/4",
                         definition_admission_error=None, unadmitted_definitions=[],
                         total=2, replayed=1, open=1, translation_counts={"direct": 1},
                         open_reasons={"no evidence": 1},
                         obligations=[row("peer::run#s1.assert.1", True),
                                      row("config::read#s1.assert.1", False)])

    def summary(self, complete=False, module=(), **changes):
        (self.root / "coverage.json").write_text(json.dumps(self.data | changes))
        with redirect_stdout(StringIO()) as output:
            report.summarize(SimpleNamespace(export=self.root, previous=None, shared_with=None,
                                             module=module, require_complete=complete))
        return output.getvalue()

    def test_linked_goals_and_strict_mode(self):
        self.assertIn("1/2 including dependencies, 1/1 in the root modules", self.summary())
        with self.assertRaisesRegex(ValueError, "1 open"):
            self.summary(complete=True)
        with self.assertRaisesRegex(ValueError, "Expected coverage for iroha_p2p"):
            self.summary(package="iroha_config")
        for changes in [{"total": 1}, {"replayed": True}, {"unadmitted_definitions": ["config::read"]},
                        {"obligations": [self.data["obligations"][0]] * 2}]:
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.summary(**changes)

    def test_replay_counts_require_corresponding_evidence_and_reasons(self):
        done, pending = self.data["obligations"]
        for changes in [
            {"translation_counts": {"direct": True}},
            {"translation_counts": {"tree": 1}},
            {"open_reasons": {}},
            {"open_reasons": {"no evidence": 1, "other": 0}},
            {"obligations": [done | {"evidence_profile": ""}, pending]},
            {"obligations": [done | {"translation": None}, pending]},
            {"obligations": [done, pending | {"translation": "direct"}]},
            {"obligations": [done, pending | {"evidence_profile": "makoto-linear/4"}]},
            {"obligations": [done, pending | {"open_reason": " "}]},
        ]:
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.summary(**changes)
        completed = pending | {"open_reason": None, "replayed": True}
        with self.assertRaisesRegex(ValueError, "Missing replay details"):
            self.summary(complete=True, obligations=[done, completed], replayed=2, open=0,
                         translation_counts={"direct": 2}, open_reasons={})

    def test_module_details_keep_the_full_gate(self):
        output = self.summary(module=["peer", "config"])
        self.assertIn("peer replayed 1/1, open by class none", output)
        self.assertIn("config replayed 0/1, open by class 1 assert", output)
        with self.assertRaisesRegex(ValueError, "1 open"):
            self.summary(complete=True, module=["peer"])
        with self.assertRaisesRegex(ValueError, "No obligations"):
            self.summary(module=["conf"])

    def test_current_tree_covers_both_libraries(self):
        self.assertEqual(report.inventory(self.root), ("iroha_p2p", {"peer"}, TREE))
        for file in self.root.glob("*/**/*"):
            if file.is_file():
                with self.subTest(file=file):
                    original = file.read_bytes()
                    file.write_bytes(original + b"\n")
                    with self.assertRaisesRegex(ValueError, "Source tree mismatch"):
                        self.summary()
                    file.write_bytes(original)

    def test_changed_goals_retirements_and_regressions(self):
        old = {k: row(k, False) for k in ["closed", "changed", "retired"]}
        new = {"closed": row("closed", True), "changed": row("changed", True, "b"),
               "new": row("new", False)}
        with redirect_stdout(StringIO()) as output:
            report.compare(old, new)
            self.assertIn("1 unchanged goals closed, 1 previously open IDs replayed", output.getvalue())
            self.assertIn("1 retired while open, 1 new open IDs, 0 reopened", output.getvalue())
            with self.assertRaisesRegex(ValueError, "reopened"):
                report.compare(new, old)

    def test_open_changes_distinguishes_replays_from_retirements_even_on_regression(self):
        before = {k: row(k, k == "reopened") for k in ("gained", "reopened", "retired", "pending")}
        after = {k: row(k, k == "gained", "b") for k in ("gained", "new", "pending", "reopened")}
        after["gained"]["class"] = "bounds"
        path = self.root / "changes.tsv"
        with redirect_stdout(StringIO()), self.assertRaisesRegex(ValueError, "reopened"):
            report.compare(before, after, open_changes=path)
        with path.open() as stream:
            self.assertEqual(list(csv.reader(stream, delimiter="\t"))[1:], [
                ["gained", "open", "assert", "a", "replayed", "bounds", "b"],
                ["new", "absent", "", "", "open", "assert", "b"],
                ["reopened", "replayed", "assert", "a", "open", "assert", "b"],
                ["retired", "open", "assert", "a", "absent", "", ""],
            ])
        with redirect_stdout(StringIO()), self.assertRaises(FileExistsError):
            report.compare(after, after, open_changes=path)

    def test_shared_requires_the_same_class_and_all_outcomes_open(self):
        keys = ["mod::same", "mod::changed", "mod::different_class", "mod::proved"]
        reports = {name: {k: row(k, False) for k in keys} for name in ("client", "config", "peer")}
        reports["peer"]["mod::changed"] = row("mod::changed", False, "b")
        reports["config"]["mod::different_class"]["class"] = "bounds"
        reports["client"]["mod::proved"] = row("mod::proved", True)
        with redirect_stdout(StringIO()) as output:
            report.shared(reports)
        self.assertIn("2 common open IDs with matching classes, 1 with identical goal", output.getvalue())
        self.assertIn("mod (2)", output.getvalue())

    def test_configuration_rejects_traded_gaps_and_changed_inventories(self):
        rows = {r["id"]: r for r in self.data["obligations"]}
        first, second = rows
        baseline = {
            "ordered_ids_and_classes": hashlib.sha256(
                f"{first}\tassert\n{second}\tassert\n".encode()).hexdigest(),
            "open_assertions": [second], "unpaired": ["config::read"], "tests": 1, "examples": 2,
        }
        cases = "all cases\t1 tests\t2 examples\t42 steps\t3 checks held"
        lines = ["inventory", "O0913\tmissing\tconfig::read", cases]
        check_baseline(rows, lines, baseline)
        check_baseline(rows | {second: row(second, True)}, ["inventory", cases], baseline)
        traded = {first: row(first, False), second: row(second, True)}
        with self.assertRaisesRegex(ValueError, "New open"):
            check_baseline(traded, lines, baseline)
        with self.assertRaisesRegex(ValueError, "specification"):
            check_baseline(rows, ["inventory", "O0914\tmissing\tpeer::run", cases], baseline)
        with self.assertRaisesRegex(ValueError, "case counts"):
            check_baseline(rows, lines[:-1], baseline)
        for altered in (dict(reversed(list(rows.items()))), {first: rows[first]},
                        rows | {first: rows[first] | {"class": "bounds"}}):
            with self.assertRaisesRegex(ValueError, "IDs and classes"):
                check_baseline(altered, lines, baseline)

    def test_all_regressions_selects_the_correct_program_once_per_scope(self):
        self.assertEqual(regression_files("iroha_config", "all"), ["configuration.json"])
        for name in ("iroha", "iroha_p2p"):
            files = ["records.json", "consensus.json", f"shared-{name}.json",
                     f"streams-{name}.json", f"boundaries-{name}.json", f"interfaces-{name}.json"]
            self.assertEqual(regression_files(name, "all"), files)
            self.assertEqual(regression_files(name, "boundaries"), files[-2:-1])
            self.assertEqual(regression_files(name, "interfaces"), files[-1:])
            diagnostics = Path(__file__).parent / "diagnostics"
            covered = set()
            for filename in files:
                document = json.loads((diagnostics / filename).read_bytes())
                self.assertTrue(document["modules"])
                self.assertEqual(len(set(document["modules"])), len(document["modules"]))
                covered.update(document["modules"])
                for key in document["unpaired"] + document.get("open_goals", document.get("open_assertions", [])):
                    self.assertIn(key.partition("::")[0], document["modules"])
            remainder = json.loads((diagnostics / f"linked-{name}.json").read_bytes())
            self.assertNotIn("modules", remainder)
            self.assertRegex(remainder["ordered_ids_and_classes"], r"^[0-9a-f]{64}$")
            self.assertIs(type(remainder["public_functions"]), int)
            self.assertGreater(remainder["public_functions"], 0)
            for field in ("unpaired", "open_goals"):
                self.assertEqual(remainder[field], sorted(set(remainder[field])))
                for key in remainder[field]:
                    self.assertNotIn(key.partition("::")[0], covered)
        for name, scope in (("iroha_config", "boundaries"), ("iroha_p2p", "configuration"),
                            ("unknown", "all"), ("iroha", "missing")):
            with self.assertRaises(ValueError):
                regression_files(name, scope)

    def test_all_regressions_cover_unselected_modules_and_the_public_surface(self):
        keys = ("shared::one#s1.assert.1", "other::two#s5.assert.1", "other::three#s8.assert.1")
        rows = {key: row(key, key == keys[2]) for key in keys}
        scopes = [{"modules": ["shared"], "open_assertions": [keys[0]], "unpaired": ["shared::one"]}]
        remainder = {
            "ordered_ids_and_classes": hashlib.sha256(
                "".join(f"{key}\tassert\n" for key in keys).encode()).hexdigest(),
            "open_goals": [keys[1]], "unpaired": ["other::two"], "public_functions": 3,
        }
        lines = ["caller\t3 goals\t3 public functions", "O0913\tmissing\tshared::one",
                 "O0914\tmissing\tother::two"]
        check_linked(rows, lines, scopes, remainder)
        improved = rows | {keys[1]: row(keys[1], True)}
        check_linked(improved, lines[:1], scopes, remainder)
        with self.assertRaisesRegex(ValueError, "New open"):
            check_linked(improved | {keys[2]: row(keys[2], False)}, lines, scopes, remainder)
        with self.assertRaisesRegex(ValueError, "specification gap"):
            check_linked(rows, lines + ["O0913\tmissing\tother::three"], scopes, remainder)
        with self.assertRaisesRegex(ValueError, "public function"):
            check_linked(rows, ["caller\t3 goals\t2 public functions"], scopes, remainder)
        with self.assertRaisesRegex(ValueError, "module baseline"):
            check_linked(rows, lines, scopes, remainder | {"open_goals": list(keys[:2])})
        with self.assertRaisesRegex(ValueError, "every module"):
            check_linked(rows, lines, scopes, remainder | {"modules": ["shared"]})
        with self.assertRaisesRegex(ValueError, "IDs and classes"):
            check_linked(dict(reversed(rows.items())), lines, scopes, remainder)

    def test_record_regressions_are_scoped_to_whole_modules(self):
        key = "keyed_schema::reopen#s1.assert.1"
        baseline = {
            "ordered_ids_and_classes": hashlib.sha256(f"{key}\tassert\n".encode()).hexdigest(),
            "open_assertions": [], "unpaired": [], "modules": ["keyed_schema"],
        }
        rows = {key: row(key, True), "keyed_schema_client::read": row("other", False)}
        lines = ["inventory", "O0913\tmissing\tkeyed_schema_client::read"]
        check_baseline(rows, lines, baseline)
        with self.assertRaisesRegex(ValueError, "IDs and classes"):
            check_baseline({}, lines, baseline)
        with self.assertRaisesRegex(ValueError, "New open"):
            check_baseline({key: row(key, False)}, lines, baseline)
        for code, category in [("O0913", "missing"), ("O0914", "open")]:
            with self.assertRaisesRegex(ValueError, "specification"):
                check_baseline(rows, lines + [f"{code}\t{category}\tkeyed_schema::reopen"], baseline)

    def test_consensus_baseline_keeps_each_allowed_gap_in_its_module(self):
        keys = ["sumeragi::read_roster#s47.invariant_preserved.3", "qc_wire::test#s1.assert.1"]
        rows = {keys[0]: row(keys[0], True) | {"class": "invariant_preserved"}, keys[1]: row(keys[1], False)}
        baseline = {
            "modules": ["qc_wire", "sumeragi"],
            "ordered_ids_and_classes": hashlib.sha256(
                f"{keys[0]}\tinvariant_preserved\n{keys[1]}\tassert\n".encode()).hexdigest(),
            "unpaired": ["qc_wire::verify"], "open_assertions": keys[1:],
        }
        lines = ["inventory", "O0913\tmissing\tqc_wire::verify", "O0914\tmissing\tsumeragi_client::verify"]
        check_baseline(rows, lines, baseline)
        check_baseline(rows | {keys[1]: row(keys[1], True)}, ["inventory"], baseline)
        with self.assertRaisesRegex(ValueError, "specification"):
            check_baseline(rows, lines + ["O0914\tmissing\tsumeragi::verify"], baseline)
        with self.assertRaisesRegex(ValueError, "New open"):
            check_baseline(rows | {keys[0]: rows[keys[0]] | {"replayed": False}}, lines, baseline)

    def test_stream_inventory_preserves_individual_postconditions(self):
        first, second = ("hex::encode#s2.postcondition.1", "hex::encode#s2.postcondition.2")
        rows = {key: row(key, key == second) | {"class": "postcondition"} for key in (first, second)}
        baseline = {
            "modules": ["hex"], "open_goals": [first], "unpaired": [],
            "ordered_ids_and_classes": hashlib.sha256(
                f"{first}\tpostcondition\n{second}\tpostcondition\n".encode()).hexdigest(),
        }
        check_baseline(rows, ["inventory"], baseline)
        with self.assertRaisesRegex(ValueError, "New open"):
            check_baseline({key: item | {"replayed": key == first} for key, item in rows.items()},
                           ["inventory"], baseline)

    def test_blake3_driver_can_be_built_beside_the_exported_package(self):
        (self.root / "blake3").mkdir()
        (self.root / "target/release").mkdir(parents=True)
        with patch("subprocess.run") as run:
            driver = compile_driver(self.root, "blake3")
        rustc = run.call_args.args[0]
        self.assertEqual(rustc[rustc.index("-o") + 1], driver)
        driver.touch(exist_ok=False)

    def test_rust_outputs_and_bundled_vectors_must_both_match(self):
        path = Path(__file__).parent / "diagnostics/blake3_vectors.txt"
        data = path.read_bytes()
        self.assertEqual(reference_bytes(path), data)
        self.assertEqual(reference_bytes(path, data), data)
        changed = data[:-1] + bytes([data[-1] ^ 1])
        with self.assertRaisesRegex(RuntimeError, "outputs differ"):
            reference_bytes(path, changed)
        copy = self.root / "changed.txt"
        copy.write_bytes(changed)
        with self.assertRaisesRegex(RuntimeError, "Review the bundled"):
            reference_bytes(copy, data)

    def test_open_inventory_rejects_omissions_reordering_and_proved_ids(self):
        keys = ["peer::run#s1.assert.1", "config::read#s1.assert.1", "peer::proved#d.spec_wf.1"]
        rows = {key: row(key, key == keys[-1]) for key in keys}
        lines = [f"open goal\t{keys[0]}\ttest\tsrc/peer.mkt:12:1",
                 f"open goal\t{keys[1]}\tfunction\tsrc/config.mkt:4:2"]

        def inventory(entries):
            return list(open_inventory("iroha_p2p", {"peer"}, rows, ["inventory", *entries]))

        records = inventory(lines)
        self.assertEqual(records[0][1:4], ("root", "test", "src/peer.mkt:12:1"))
        self.assertEqual(records[1][1:4], ("dependency", "function", "src/config.mkt:4:2"))
        for altered in (lines[1:], lines[::-1], lines * 2, lines + [f"open goal\t{keys[-1]}\tfunction\tgenerated"]):
            with self.assertRaisesRegex(ValueError, "Wrong open goal inventory"):
                inventory(altered)


if __name__ == "__main__":
    unittest.main()
