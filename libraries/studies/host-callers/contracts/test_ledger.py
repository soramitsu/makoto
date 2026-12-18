"""Checks on the independent compact ledger and Merkle equations."""
from hashlib import blake2b
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from contracts import ledger_reference as ledger


class LedgerReference(unittest.TestCase):
    def test_account_layout_and_extent(self):
        key = bytes(range(32))
        record = ledger._account(key)
        self.assertEqual(len(record), 79)
        self.assertEqual(record[:5], b"\0\0\0\0\x4a")
        self.assertEqual(int.from_bytes(record[5:13], "little"), 33)
        self.assertEqual(record[13::2], b"\x01" * 33)
        self.assertEqual(record[14::2], b"\x00" + key)
        for size in (31, 33):
            with self.assertRaises(ValueError):
                ledger._account(bytes(size))
        with self.assertRaises(ValueError):
            ledger._field(bytes(128))
        cases = ledger.equations()["account_id::ed25519_key"]
        self.assertEqual(len(cases), 84)
        (success,) = [row for row in cases if " => (Some(" in row]
        self.assertIn("255],79) => ", success)

    def test_merkle_split_matches_whole_levels(self):
        def marked(data):
            value = bytearray(blake2b(data, digest_size=32).digest())
            value[-1] |= 1
            return bytes(value)

        with self.assertRaises(ValueError):
            ledger._merkle_root([])
        leaves = []
        for i in range(33):
            leaves.append(bytes([2 * i + 1]) * 32)
            level = [marked(b"iroha:merkle:leaf:v1\0" + leaf) for leaf in leaves]
            while len(level) > 1:
                pairs = zip(level[::2], level[1::2])
                tail = level[-1:] if len(level) % 2 else []
                level = [marked(b"iroha:merkle:internal:v1\0" + a + b) for a, b in pairs] + tail
            self.assertEqual(ledger._merkle_root(leaves), level[0], len(leaves))


if __name__ == "__main__":
    unittest.main()
