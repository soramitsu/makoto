"""Offline checks for complete transfer probe output."""
import unittest

if __package__:
    from .transfer import check_transcript
else:
    from transfer import check_transcript


TRANSCRIPT = """8 linked tests and 24 examples passed (41949 checks held)
1160 instruction and cursor cases matched, including all truncations and one low-bit edit per byte
217 compact amounts matched, including unrepresentable scales and redundant sign bytes
660 quantity width and framing cases matched
396 compact fields and 2772 enum tags matched, including cursor state, truncations and trailers
794 route, context and fee acceptance decisions matched
All 65,536 UUID version and variant pairs matched (1024 accepted), 1445108 dynamic checks held across the probes
"""


class Transfer(unittest.TestCase):
    def test_complete_transcript(self):
        check_transcript(TRANSCRIPT)

    def test_strengthened_tree_requires_each_additional_check(self):
        new = TRANSCRIPT.replace("41949", "44372").replace("1445108", "1524084")
        check_transcript(new, strengthened=True)
        for output in [TRANSCRIPT, new.replace("44372", "41949"), new.replace("1524084", "1445108")]:
            with self.assertRaises(ValueError):
                check_transcript(output, strengthened=True)
        with self.assertRaises(ValueError):
            check_transcript(new)

    def test_reject_missing_or_duplicate_groups(self):
        for line in TRANSCRIPT.splitlines(keepends=True):
            for replacement in ("", line * 2):
                with self.subTest(line=line, replacement=replacement), self.assertRaises(ValueError):
                    check_transcript(TRANSCRIPT.replace(line, replacement))

    def test_reject_partial_counts(self):
        for count in ("41949 checks", "794 route", "1024 accepted", "1445108 dynamic"):
            with self.subTest(count=count), self.assertRaises(ValueError):
                check_transcript(TRANSCRIPT.replace(count, "1 " + count.split()[1]))


if __name__ == "__main__":
    unittest.main()
