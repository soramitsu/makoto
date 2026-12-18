"""Recover the original BLAKE2 tests for comparison and runtime instrumentation."""
import re

TEST = re.compile(r"^#\[test\]\nfn (\w+)\(\) \{(.*?)^}\n", re.M | re.S)

# List the exact additional facts so a change to an upstream loop cannot
# disappear when we recover the original test bodies.
HINTS = {
    "streaming_block_edges_and_forks": (4, (
        "state.bytes as int <= n as int",
        "n <= 385 ==> state == stream_state(pattern_hash(n as int), pattern_words(n as int), n as int)",
        "n <= 385 ==> input == pattern_input(n as int)",
        "n == 386 ==> state == stream_state(pattern_hash(385), pattern_words(385), 385)",
        "state.bytes == (if n < 385 { n } else { 385 })",
    )),
    "streamed_512_crosses_a_full_block": (2, (
        "initial.inner.bytes as int <= i as int",
        "initial.inner.bytes == i",
        "i <= 129",
        "i <= 128 ==> initial.inner.h == START512 && initial.inner.words == packed(data, 0, i as int)",
        "i == 129 ==> initial.inner.h == blocks(data, 64, 1) && initial.inner.words == packed(data, 128, 1)",
    )),
    "personalized_256_resumes_after_a_full_block": (1, ("i <= 129", "data == ramp(i as int)")),
    "range_updates_match_byte_pushes_at_every_block_join_and_refuse_atomically":
        (0, ("expected.bytes as int <= i as int",)),
}
PROOF = re.compile(
    r"^( +)proof \{\n"
    r"(?:\1    (?:assert |edge_digest\(|pattern_step\()[^;{}\n]+(?:\n\1        == [^;{}\n]+)?;\n)+"
    r"\1\}\n", re.M)


def original_tests(source):
    """Remove only the reviewed test annotations, leaving implementation proofs intact."""
    seen = set()

    def restore(match):
        name = match[1]
        if name not in HINTS:
            return match[0]
        expected, facts = HINTS[name]
        text, blocks = PROOF.subn("", match[0])
        for fact in facts:
            line = f"        invariant {fact}\n"
            if text.count(line) != 1:
                raise ValueError(f"Review BLAKE2 invariant in {name}: {fact}")
            text = text.replace(line, "")
        if blocks != expected or name in seen:
            raise ValueError(f"Review BLAKE2 proof annotations in {name}")
        seen.add(name)
        return text

    result = TEST.sub(restore, source)
    if seen != HINTS.keys():
        raise ValueError(f"Missing BLAKE2 tests {HINTS.keys() - seen}")
    return result
