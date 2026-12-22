"""Negative controls for C execution records. These tests compile no model."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from struct import pack
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

if __package__:
    from . import regenerated_compare as compare, regenerated_run as run
else:
    import regenerated_compare as compare
    import regenerated_run as run


def tiny():
    # BL +4, B.EQ +8 (falls through), B +4, RET X30.
    words = pack("<4I", 0x94000001, 0x54000040, 0x14000001, 0xd65f03c0)
    trial = SimpleNamespace(live=[None, None, (0, words)],
                            pcs=[pack("<4I", 0, 4, 8, 12)],
                            plan={"base": 0, "segments": [{"stop": 0x340000000}]},
                            request=lambda _: bytes(816))
    return trial


class RecordTests(unittest.TestCase):
    def test_transfers(self):
        self.assertEqual(run.action(0x17ffffff, 4), (run.DIRECT, 0))
        self.assertEqual(run.action(0xb4000041, 0), (None, 8))
        self.assertEqual(run.action(0x37000041, 0), (None, 8))
        self.assertIsNone(run.action(0x91000400, 8))
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            run.action(0x54000020, 0)
        with self.assertRaisesRegex(ValueError, "unsupported"):
            run.action(0xd61f0000, 0)  # BR X0 is outside this retail path.

    def test_samples(self):
        trial = tiny()
        prior, now, taken = run.branch_samples(trial, [0])
        self.assertEqual(prior, bytes([8, 8, 0, 8, 8]))
        self.assertEqual(now, bytes([11, 8, 0, 9, 10]))
        self.assertEqual(taken, {"DIRCALL": 1, "DIR": 1, "RET": 1})
        trial.pcs[0] = pack("<2I", 0, 8)
        with self.assertRaisesRegex(ValueError, "different immediate"):
            run.branch_samples(trial, [0])

    def test_restarts(self):
        # One empty chunk. One chunk ends without taking a branch. The
        # RET in the fourth chunk immediately overwrites the carried hint.
        streams = [bytes(xs) for xs in ([11, 4, 8], [11], [11, 4, 4],
                                        [11, 4, 10, 2], [11, 4, 9])]
        merged, corrected = run.stitch(streams)
        self.assertEqual(merged, bytes([11, 4, 8, 0, 0, 0, 10, 2, 2, 9]))
        self.assertEqual(corrected, [0, 0, 2, 1, 1])
        self.assertEqual(run.stitch([]), (bytes([11]), []))
        for invalid in (b"", bytes([8]), bytes([3]), bytes([43])):
            with self.assertRaisesRegex(ValueError, "wrong restart byte"):
                run.stitch([*streams, invalid])

    def test_stitch_coverage(self):
        trial = tiny()
        trial.plan["segments"][0]["steps"] = 4
        with self.assertRaisesRegex(ValueError, "wrong projected partition"):
            run.check_stitch(trial, None, [{"steps": 4}])

    def test_direct_comparison(self):
        old = bytes([8, 8, 0, 8, 0, 8])
        new = bytes([11, 8, 0, 9, 1, 10])
        parts = [new[:4], bytes([11, 4, 10])]
        summary = compare.aligned(parts, new, True)
        self.assertEqual(summary["changed_fallthroughs"], [0, 1])
        self.assertEqual(summary["continuous_kind_samples"],
                         dict(DIRCALL=2, DIR=2, RET=1, RESET=1, UNKNOWN=0))
        self.assertEqual(compare.aligned([old[:4], old[3:]], old, False)["last"], 8)
        self.assertEqual(compare.difference(old, new), 4)
        for wrong in (old[:-1], old+b"\0", old[:1]+b"\0"+old[2:], old[:-1]+b"\x18"):
            with self.assertRaisesRegex(ValueError, "different branch flags"):
                compare.difference(wrong, new)
        with self.assertRaisesRegex(ValueError, "wrong process opening"):
            compare.aligned(parts, old, False)
        with self.assertRaisesRegex(ValueError, "samples disagree"):
            compare.aligned(parts, new[:4]+bytes([4, 10]), True)
        with self.assertRaisesRegex(ValueError, "samples disagree"):
            compare.aligned(parts, b"".join(parts), True)
        with self.assertRaisesRegex(ValueError, "unrecognized branch"):
            compare.aligned([bytes([11, 15])], bytes([11, 15]), True)

    def test_nonconsecutive_recordings(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            report = {"uninterrupted": False, "observations": []}
            parts = [bytes([11, 8]), bytes([11, 4, 10])]
            for index, part in zip([0, 32], parts, strict=True):
                sub = root/str(index)
                sub.mkdir()
                (sub/"branches.bin").write_bytes(part)
                report["observations"].append(dict(segments=[index], steps=len(part)-1,
                                                   branch_sha256=run.digest(part)))
            self.assertEqual(list(compare.recordings(root, report)), parts)
            (root/"32/branches.bin").write_bytes(bytes([11, 4, 8]))
            with self.assertRaisesRegex(ValueError, "different input branches.bin"):
                list(compare.recordings(root, report))

    def test_provenance(self):
        report = run.versions(False) | {"uninterrupted": False}
        inputs = report["runtime_sources"] | {"rts.c": compare.WRAPPED_RTS["snapshot"]}
        inputs.update({name: run.digest(data) for name, data in run.observer_inputs(False).items()})
        inputs.update({"armv9.c": run.sail.MODEL, **compare.ABI})
        build = dict(inputs=inputs, object_sha256="a"*64, executable_sha256="b"*64)
        with TemporaryDirectory() as directory:
            base = Path(directory)
            path = base/"build.json"
            path.write_bytes(compare.canonical(build))
            self.assertEqual(compare.provenance(base, report)[0], build)
            path.write_bytes(compare.canonical(build)+b" ")
            with self.assertRaisesRegex(ValueError, "wrong build record"):
                compare.provenance(base, report)
            for key, why in [("armv9.c", "model"), ("sail.h", "runtime"), ("rts.c", "runtime"),
                             ("regenerated_run.h", "observer"), ("step_stream.h", "observer"),
                             ("vector_sail.c", "observer"), ("kind.h", "ABI")]:
                path.write_bytes(compare.canonical(build | {"inputs": inputs | {key: "0"*64}}))
                with self.assertRaisesRegex(ValueError, "different "+why):
                    compare.provenance(base, report)
            path.write_bytes(compare.canonical(build | {"object_sha256": "invalid"}))
            with self.assertRaisesRegex(ValueError, "bad build digest"):
                compare.provenance(base, report)

    def test_unexpected_skip(self):
        trial = tiny()
        trial.live[2] = (0, bytes(16))
        trial.pcs[0] = pack("<2I", 0, 8)
        with self.assertRaisesRegex(ValueError, "different fallthrough"):
            run.branch_samples(trial, [0])

    def test_wrong_profile_and_hidden_bits(self):
        trial = tiny()
        _, now, _ = run.branch_samples(trial, [0])
        with TemporaryDirectory() as folder:
            root = Path(folder)
            (root/"bank.bin").write_bytes(bytes(784))
            (root/"branches.bin").write_bytes(now)
            (root/"control.bin").write_bytes(run.controls(5))
            result = run.check_observations(root, trial, [0], True)
            self.assertEqual(result["final"], "RET")
            with self.assertRaisesRegex(ValueError, "raw branch"):
                run.check_observations(root, trial, [0], False)
            for index, mask in ((0, 1), (1, 8), (2, 16), (3, 32), (4, 1)):
                with self.subTest(index=index):
                    edited = bytearray(now)
                    edited[index] ^= mask
                    (root/"branches.bin").write_bytes(edited)
                    with self.assertRaisesRegex(ValueError, "raw branch"):
                        run.check_observations(root, trial, [0], True)
            (root/"branches.bin").write_bytes(now)
            (root/"control.bin").write_bytes(run.controls(4))
            with self.assertRaisesRegex(ValueError, "different controls"):
                run.check_observations(root, trial, [0], True)
            (root/"control.bin").write_bytes(run.controls(5))
            (root/"bank.bin").write_bytes(bytes(783)+b"x")
            with self.assertRaisesRegex(ValueError, "initial register"):
                run.check_observations(root, trial, [0], True)

    def test_headers(self):
        first = pack("<QI4B", 4, 0x94000001, 1, 1, 1, 2) + bytes(1+9*3)
        second = bytes(16)
        data = first+second
        with patch.object(run, "PACKETS", sha256(data).hexdigest()):
            self.assertEqual(list(run.packet_spans(BytesIO(data), [1, 1])), [first, second])
            for bad, reason in (
                    (data[:-1], "short packet header"),
                    (first[:-1], "short packet body"),
                    (data+b"x", "trailing packet"),
                    (b"x"+data[1:], "different instruction"),
                    (data[:13]+b"A"+data[14:], "bad packet extent"),
                    (data[:14]+b"\2"+data[15:], "bad packet extent"),
                    (data[:15]+b"b"+data[16:], "bad packet extent")):
                with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                    list(run.packet_spans(BytesIO(bad), [1, 1]))

    def test_misaligned_chunks(self):
        # A packet body straddles 4 MiB. This must not skip any event bytes.
        packet = pack("<QI4B", 4, 0, 2, 1, 0, 1)+bytes(20)
        data = packet*120000
        with patch.object(run, "PACKETS", sha256(data).hexdigest()):
            self.assertEqual(list(run.packet_spans(BytesIO(data), [116508, 3492])),
                             [packet*116508, packet*3492])

    def test_recording(self):
        def packet(pc):
            return pack("<QI4B", pc, 0, 1, 1, 0, 1)+bytes([128])+bytes(18)

        trial = SimpleNamespace(plan={"segments": [{"steps": 1}, {"steps": 1}]})
        first, last = packet(4), packet(8)
        both = first+last
        with (TemporaryDirectory() as directory, patch.object(run.split, "N", 2),
              patch.object(run.whole, "STEPS", 2), patch.object(run, "PACKET_BYTES", len(both)),
              patch.object(run, "PACKETS", sha256(both).hexdigest())):
            base = Path(directory)
            (base/"run").mkdir()
            (base/"run/instructions.bin").write_bytes(both)
            (base/"instructions.bin").write_bytes(both)
            for i, packet in enumerate([first, last]):
                (base/str(i)).mkdir()
                (base/str(i)/"instructions.bin").write_bytes(packet)
            results = run.packet_check(base, trial, base, [0, 1], True)
            self.assertEqual(results, run.packet_check(base, trial, base, [0, 1], False))
            self.assertEqual(results[1]["offset"], len(first))
            with self.assertRaisesRegex(ValueError, "wrong checked packet coverage"):
                run.packet_check(base, trial, base, [1, 0], False)
            for offset in (0, 8, 16, 17, 25, 26, 34):
                with self.subTest(offset=offset):
                    bad = bytearray(last)
                    bad[offset] ^= 1
                    (base/"1/instructions.bin").write_bytes(bad)
                    with self.assertRaisesRegex(ValueError, "bank mismatch in segment 1"):
                        run.packet_check(base, trial, base, [1], False)
            (base/"instructions.bin").write_bytes(last+first)
            with self.assertRaisesRegex(ValueError, "bank mismatch in segment 0"):
                run.packet_check(base, trial, base, [0, 1], True)
            (base/"instructions.bin").write_bytes(first)
            with self.assertRaisesRegex(ValueError, "wrong instruction stream size"):
                run.packet_check(base, trial, base, [0, 1], True)
            # The entire reference must be authentic, including any skipped segments.
            (base/"run/instructions.bin").write_bytes(first+first)
            with self.assertRaisesRegex(ValueError, "different instruction archive"):
                run.packet_check(base, trial, base, [0], False)

    def test_runtime(self):
        with self.assertRaisesRegex(ValueError, "changed observation site"):
            run.instrument(b"uint64_t read_mem(uint64_t address) { return 0; }")
        with TemporaryDirectory() as directory:
            base = Path(directory)
            real = base/"original"
            real.write_bytes(b"data")
            (base/"symlink").symlink_to(real)
            with self.assertRaisesRegex(ValueError, "invalid input"):
                run.pinned(base/"symlink", 20, run.digest(b"data"))
            with self.assertRaisesRegex(ValueError, "different input"):
                run.pinned(real, 20, run.digest(b"changed"))

    def test_modes(self):
        self.assertEqual(run.cases("callers"), list(range(0, 33, 2)))
        self.assertEqual(run.cases("tail")[-2:], [31, 32])
        self.assertEqual(run.cases("segments"), list(range(33)))
        with self.assertRaisesRegex(ValueError, "unsupported mode"):
            run.cases("partial")


if __name__ == "__main__":
    unittest.main()
