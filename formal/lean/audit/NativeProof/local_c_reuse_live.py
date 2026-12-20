"""Exercise actual first-fit slab reuse across two rows after a failed insertion.

The unmodified harness checks the public records. A second, disposable build
reports the live registrations before record_inputs. This tests REUSE_ARENA,
whose slots are 384 bytes apart. It does not control the System allocator.
"""
import argparse
from collections import Counter
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import arena_capture
from local_c_direct_live import REFUSALS, checked_files
import local_c_row_live as rows
import local_stream
import local_wire
from retry_c import require


# Include an empty second insertion, byte-identical reuse and equal-size
# reuse with changed contents. The original pairs also grow and shrink.
CHANGED = (1, [1], [2])
SECOND = rows.SECOND + ((1, [], []), (1, [0], [0]), CHANGED)

SITE = "        record_inputs(key.f0, insert, value);\n"
PROBE = r'''        CHECK(fprintf(stderr, "I %zu %zu %zu %zu %zu %zu %zu %zu %d %zu %zu"
                      " %" PRIuPTR " %zu %zu %" PRIuPTR " %zu %zu\n",
                      row, event_count, ndrops, field_count, live, serial, insert, refused_at,
                      inside, incoming.key, incoming.value,
                      (uintptr_t)key.f0.ptr, (size_t)key.f0.len, (size_t)key.f0.cap,
                      (uintptr_t)value.ptr, (size_t)value.len, (size_t)value.cap) > 0);
        CHECK(live <= 2);
        for (size_t j = 0; j < live; ++j) {
            const Block *b = &blocks[j];
            CHECK(b->ptr == arena + j * SLOT_BYTES && b->size && b->size <= MAX_BYTES);
            CHECK(slot_size[j] == b->size && slot_owner[j] == b->id);
            CHECK(fprintf(stderr, "R %zu %zu %zu %" PRIuPTR " %zu %zu %d %zu %zu ",
                          row, event_count, j, (uintptr_t)b->ptr, b->size, b->id, b->claimed,
                          slot_owner[j], slot_size[j]) > 0);
            for (size_t k = 0; k < MAX_BYTES; ++k)
                CHECK(fprintf(stderr, "%02x", (unsigned)b->original[k]) == 2);
            CHECK(fputc(' ', stderr) != EOF);
            const unsigned char *p = b->ptr;
            for (size_t k = 0; k < b->size; ++k)
                CHECK(fprintf(stderr, "%02x", (unsigned)p[k]) == 2);
            CHECK(fputc('\n', stderr) != EOF);
        }
        for (size_t j = live; j < LIMIT; ++j) CHECK(!slot_owner[j] && !slot_size[j]);
'''


def build(directory, sanitize, probe):
    path = directory / "table_cases.c"
    text = path.read_text()
    if probe:
        require(text.count(SITE) == 1 and PROBE not in text, "review registration capture site")
        path.write_text(text.replace(SITE, PROBE + SITE))
    arena_capture.build(directory, sanitize, True, fields=True)
    if probe:
        require(path.read_text().replace(PROBE + SITE, SITE) == text, "altered registration harness")
        path.write_text(text)


def line(*words):
    return " ".join(map(str, words)).encode("ascii")


def registrations(commands, base):
    """Reconstruct named fields and both byte arrays from inputs and slab base."""
    serial = 0
    for row, (refused, key, value) in enumerate(commands, 1):
        live = sum(bool(x) for x in (key, value))
        records, ids, vectors = [], [], []
        for data in (key, value):
            if not data:
                ids.append(0)
                vectors.extend((0, 0, 0))
                continue
            slot = len(records)
            ptr = base + slot*local_stream.STRIDE
            serial += 1
            n = len(data)
            ids.append(serial)
            vectors.extend((ptr, n, n))
            image = bytes(data)
            records.append(line("R", row, live, slot, ptr, n, serial, 0, serial, n,
                                image.ljust(8, b"\0").hex(), image.hex()))
        header = line("I", row, live, 0, 0, live, serial, int(value is not None), refused, 0, *ids, *vectors)
        yield [header, *records]


def validate(expected, stdout, stderr, queries, probe):
    if probe:
        lines = list(local_wire._split(stderr))
        public = [line for line in lines if not line.startswith((b"I ", b"R "))]
        stderr = b"\n".join(public) + b"\n"
    base, groups = rows.check(expected, stdout, stderr, queries, reuse=True)
    if probe:
        # Each registration must precede its owner record and all of that row's events.
        pos = 1  # slab header
        for records, events in zip(registrations(expected.commands, base), groups, strict=True):
            require(lines[pos:pos+len(records)] == records, "wrong registration image")
            pos += len(records) + 1 + len(events)
        require(len(lines) == pos+1 and lines[-1] == expected.owners[-1], "extra registration")

    return rows.reuse_counts(groups, first_fit=True)


def exercise(directory, observed, probe, controls):
    counts = Counter()
    rejected = 0
    for i, first in enumerate(REFUSALS, 1):
        for j, second in enumerate(SECOND, 1):
            try:
                expected = rows.plan(first, second)
                readings = rows.capture(directory, observed, expected.data)
                counts.update(validate(expected, *readings, probe))
                if controls and first == ([0], [0]) and second == CHANGED:
                    from local_c_reuse_controls import reject
                    rejected += reject(validate, expected, *readings)
            except (ValueError, OSError, subprocess.CalledProcessError) as exc:
                raise ValueError(f"pair {i}/{j}: {exc}") from exc
    require(counts == dict(allocations=93, reusing=24, equal=15, larger=7, smaller=8),
            "review two-row reuse coverage")
    if controls:
        require(rejected == 73, "review reuse control coverage")
    return counts, rejected


def run(history, sources, controls):
    require((history / "process.c").read_bytes() == (sources / "plain/process.c").read_bytes(),
            "wrong C input for this history")
    for sanitize in (False, True):
        mode = "ASan/UBSan" if sanitize else "ordinary"
        for label in ("plain", "observed"):
            for probe in (False, True):
                variant = "registration probe" if probe else "unmodified"
                with TemporaryDirectory(prefix="reuse-rows-") as tmp:
                    source = sources / label
                    directory = shutil.copytree(source, Path(tmp) / label)
                    build(directory, sanitize, probe)
                    observed = label == "observed"
                    try:
                        counts, rejected = exercise(directory, observed, probe, controls and observed and probe)
                    except ValueError as exc:
                        raise ValueError(f"{mode} {label} {variant} {exc}") from exc
                    require(checked_files(directory) == checked_files(source), "altered C source")
                    print(mode, label, variant, len(REFUSALS)*len(SECOND), "pairs",
                          dict(sorted(counts.items())), flush=True)
                    if rejected:
                        print(mode, rejected, "altered captures rejected", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", required=True, type=Path)
    parser.add_argument("--sources", type=Path, help="archived directory containing plain and observed C")
    parser.add_argument("--controls", action="store_true", help="reject altered second-row observations")
    args = parser.parse_args()
    if args.sources is None:
        from local_c_direct import stage_c
        with TemporaryDirectory(prefix="reuse-c-") as tmp:
            stage_c(Path(tmp), args.history)
            run(args.history, Path(tmp), args.controls)
    else:
        run(args.history, args.sources, args.controls)
