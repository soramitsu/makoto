"""Compare Argon2id reference addresses against the original integer formula."""
import argparse
from pathlib import Path

if __package__:
    from .check import run_comparisons
else:
    from check import run_comparisons
from libraries.studies.qualification import require
from report import inventory


LIMIT = 2**32 - 1


def relative(available, random):
    """Compute the rank directly, before the change to complementary high words."""
    squared = (random & LIMIT) ** 2 // 2**32
    return available - 1 - available * squared // 2**32


def reference(lanes, segment, pass_no, part, lane, index, random):
    # Only the first slice of the first pass is restricted to its own lane.
    target = lane if pass_no == part == 0 else (random >> 32) % lanes
    length = 4 * segment
    eligible = (part if pass_no == 0 else 3) * segment
    if target == lane:
        eligible += index - 1
    elif index == 0:
        eligible -= 1
    require(1 <= eligible < length, "Invalid Argon2id reference window")
    rank = relative(eligible, random)
    require(0 <= rank < eligible, "Invalid Argon2id relative position")
    start = 0 if pass_no == 0 else (part + 1) * segment
    return length * target + (start + rank) % length


def vectors():
    words = [0, 1, 2**16 - 1, 2**16, 2**31, LIMIT - 1, LIMIT]
    for count in [1, 2, 3, 127, 128, 129, 2**31, LIMIT - 1, LIMIT]:
        for low in words:
            yield count, low, relative(count, low)
    for lanes in [1, 2, 3, 17, 2**24 - 1]:
        maximum = LIMIT // (4 * lanes)
        for segment in sorted({2, 3, 127, 128, 129, maximum}):
            if segment > maximum:
                continue
            for pass_no in [0, 1]:
                for part in range(4):
                    first = 2 if pass_no == part == 0 else 0
                    if first >= segment:
                        continue
                    for index in sorted({first, segment - 1, max(first, segment // 2)}):
                        for lane in sorted({0, lanes - 1}):
                            for high in sorted({0, lane, LIMIT}):
                                for low in words:
                                    args = lanes, segment, pass_no, part, lane, index, high << 32 | low
                                    yield *args, reference(*args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--driver", type=Path, help="program built by driver.sh with indices.mkt")
    args = parser.parse_args()
    source = args.export.resolve()
    name, _, tree = inventory(source)
    require(name == "iroha_p2p", "Expected a peer trial")
    print(f"Source tree {tree}", flush=True)
    data = "".join(" ".join(map(str, row)) + "\n" for row in vectors())
    run_comparisons("indices", args.driver, source / name, tree, data.encode(), {
        "argon2id::relative_position": 63, "argon2id::ref_index": 17808, "Argon2id word access": 165,
    }, cases=(2, 2))


if __name__ == "__main__":
    main()
