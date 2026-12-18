"""Independent checks of resource framing and the scratch-buffer splits."""
from collections import defaultdict
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from contracts import frame_reference as frame


class FrameReference(unittest.TestCase):
    def test_crc64_xz_and_empty_frame(self):
        self.assertEqual(frame._crc64(b"123456789"), 0x995dc9bbdf1939fa)
        data = frame._frame(b"example", b"")
        self.assertEqual(len(data), 40)
        self.assertEqual(data[:6], b"NRT0\0\0")
        self.assertEqual(data[22:], bytes(17) + b"\x02")

    def test_nested_lengths(self):
        cases = defaultdict(set)
        raw = frame._render(cases, ((bytes(127),),))
        self.assertEqual(raw, bytes(40) + b"\x80\x01\x7f" + bytes(127))
        self.assertEqual(set(cases), {"encoder::begin_field", "encoder::write_field", "encoder::finish_field"})
        self.assertEqual(frame._field(bytes(128)), b"\x80\x01" + bytes(128))

    def test_spans_and_unused_tail_bytes(self):
        packet = b"123World456"
        self.assertEqual(frame._span(packet, b"World"), (3, 8))
        with self.assertRaises(ValueError):
            frame._span(packet + packet, b"World")
        for join in range(len(packet) + 1):
            tail = packet[join:] + b"junk"
            self.assertEqual(frame._join(packet, tail, join, len(packet)), packet)
            self.assertIsNone(frame._join(packet, tail, join, join + len(tail) + 1))
        self.assertIsNone(frame._join(packet, b"", len(packet) + 1, 0))


if __name__ == "__main__":
    unittest.main()
