"""Record the generated append, replace, erase and vector destructor tests."""
from collections import Counter
from pathlib import Path
import re
import shutil

from retry_c import require

INCLUDE = '#include "local_limit_observe.c"\n'
# The guard operands here are pure scalar loads. Use the result of the
# original condition once, including the condition of the ternary.
SITES = {
    "mk_fn28": (28, "((*v0)).len", "((*v0)).cap", "((*v0)).len >= ((*v0)).cap"),
    "mk_fn31": (31, "v1", "((*v0)).len", "(v1) < ((*v0)).len"),
    "mk_fn32": (32, "at", "((*v0)).len", "at >= ((*v0)).len"),
    "mk_drop_mk_vec_uint8_t": (41, "x->cap", "0", "x->cap"),
}
STATEMENTS = {
    28: "if (((*v0)).len >= ((*v0)).cap) mk_intrinsic_fault();",
    31: "v5 = ((v1) < ((*v0)).len ? (v1) : (v1) % (((*v0)).len + (((*v0)).len == 0)));",
    32: "if (at >= ((*v0)).len) mk_intrinsic_fault();",
    41: "if (x->cap) mk_heap_free(x->ptr, x->cap * sizeof(uint8_t), _Alignof(uint8_t));",
}


def prepare(directory, code):
    require("local_limit" not in code, "duplicate limit observer")
    out, erased, fn = [], {}, None
    for line in code.splitlines(keepends=True):
        start = re.match(r"^static \w+ (\w+)\(.*\) \{$", line)
        if start:
            fn = start[1]
        if fn in SITES:
            site, left, right, condition = SITES[fn]
            pattern = condition+" ?" if site == 31 else f"if ({condition})"
            if pattern in line:
                require(line.strip() == STATEMENTS[site], "changed generated statement")
                call = f"local_limit({site}, {left}, {right}, !!({condition}))"
                require(call not in erased, "duplicate generated statement")
                line = line.replace(condition, call, 1)
                erased[call] = condition
        out.append(line)
        if line == '#include "local_guard_observe.c"\n':
            out.append(INCLUDE)
        if line.startswith("}"):
            fn = None
    text = "".join(out)
    require(text.count(INCLUDE) == 1 and len(erased) == len(SITES), "missing bounds test")
    restored = text.replace(INCLUDE, "")
    for call, condition in erased.items():
        require(restored.count(call) == 1, "ambiguous bounds test")
        restored = restored.replace(call, condition)
    require(restored == code, "changed bounds expression")
    shutil.copyfile(Path(__file__).with_name("local_limit_observe.c"), directory / "local_limit_observe.c")
    return text


def split(lines):
    groups, other = [[] for _ in range(35)], []
    for i, line in enumerate(lines):
        if not line.startswith("D "):
            other.append(line)
            continue
        fields = line.split(" ")[1:]
        require(len(fields) == 6 and all(re.fullmatch(r"0|[1-9][0-9]{0,19}", v) and int(v) < 2**64
                                         for v in fields), "bad limit fields")
        n, tick, site, left, right, taken = map(int, fields)
        require(0 < i < len(lines)-1 and 1 <= n <= 35 and taken in (0, 1), "bad limit marker")
        prev = lines[i-1].split(" ")
        nxt = lines[i+1].split(" ")
        prefix = [str(n), str(tick)]
        if site == 41:
            require(prev[:4] == ["L", *prefix, "41"] and right == 0, "misplaced drop test")
            if taken:
                require(nxt[:4] == ["F", *prefix, "1"], "missing vector release")
            groups[n-1].append((site, tick, left, taken))
        else:
            edge = {28: ("4", "0", "T", "1"), 31: ("2", "1", "L", "9"), 32: ("3", "1", "T", "3")}
            require(site in edge, "unknown bounds test")
            guard, decision, tag, target = edge[site]
            require(prev == ["G", *prefix, guard, decision] and nxt[:4] == [tag, *prefix, target],
                    "misplaced bounds test")
            groups[n-1].append((site, left, right, taken))
    return other, groups


def order(lines):
    """Preserve the combined order before any markers are removed."""
    rows = [[] for _ in range(35)]
    for line in lines:
        tag, n, _, *args = line.split(" ")
        if tag in ("G", "L", "D"):
            pair = (0, int(args[0])) if tag == "L" else (int(args[0]), int(args[-1]))
            rows[int(n)-1].append(pair)
    require(sum(map(len, rows)) == 902, "wrong number of interleaved markers")
    return rows


def check(record, groups):
    counts = Counter()
    calls = zip(record["results"], record["searches"], record["headers"], record["guards"],
                record["locals"], groups, strict=True)
    for n, (hit, selected, header, guards, samples, tests) in enumerate(calls, 1):
        expected = []
        _, _, length, cap = selected
        insert = guards[0] == (1, 1)
        if hit is not None:
            require(hit < length, "invalid search result")
            expected.append((31, hit, length, 1) if insert else (32, hit, length, 0))
        elif (4, 0) in guards:
            # Size at the assignment is still the incoming length. A
            # successful grow has already installed its capacity.
            for site, _, _, _, value, _ in header[3]:
                if site == 0:
                    cap = value
            require(length < cap, "append without capacity")
            expected.append((28, length, cap, 0))
        for site, tick, _, _, words in samples:
            if site == 41:
                capacity = words[0] >> 128
                expected.append((41, tick, capacity, int(capacity != 0)))
        require(tests == expected, f"wrong generated conditions at call {n}")
        counts.update((site, b) for site, _, _, b in tests)
    require(counts == {(28, 0): 10, (31, 1): 6, (32, 0): 10, (41, 0): 23, (41, 1): 43},
            "incomplete generated condition coverage")


def controls(record, lines):
    """Change every recorded decision and operand independently."""
    count = 0

    def reject(f, message):
        nonlocal count
        try:
            f()
        except ValueError as exc:
            require(str(exc) == message, f"unexpected limit rejection ({exc})")
        else:
            raise ValueError(f"accepted changed limit ({message})")
        count += 1

    original = record["limits"]
    check(record, original)
    for n, tests in enumerate(original):
        for i, (site, a, b, bit) in enumerate(tests):
            for change in ([], [(site, a+1, b, bit)], [(site, a, b+1, bit)], [(site, a, b, 1-bit)]):
                altered = original.copy()
                altered[n] = tests[:i]+change+tests[i+1:]
                reject(lambda: check(record, altered), f"wrong generated conditions at call {n+1}")
    require(count == 4*92, "missing condition controls")

    for site in STATEMENTS:
        index = next(i for i, line in enumerate(lines) if line.startswith("D ") and
                     int(line.split()[3]) == site and (site != 41 or line.endswith(" 1")))
        fields = lines[index].split()
        misplaced = "misplaced drop test" if site == 41 else "misplaced bounds test"
        for k in (1, 2):
            changed = fields.copy()
            changed[k] = str(1+int(fields[k]))
            altered = lines.copy()
            altered[index] = " ".join(changed)
            reject(lambda: split(altered), misplaced)
        before = lines.copy()
        before[index-1], before[index] = before[index], before[index-1]
        reject(lambda: split(before), misplaced)
        after = lines.copy()
        after[index+1] = lines[index-1]
        reject(lambda: split(after), "missing vector release" if site == 41 else misplaced)
    for k, value, error in [(1, "0", "marker"), (2, "01", "fields"), (4, str(2**64), "fields"),
                            (5, "-1", "fields"), (6, "2", "marker"), (6, "1 1", "fields")]:
        changed = fields.copy()
        changed[k] = value
        altered = lines.copy()
        altered[index] = " ".join(changed)
        reject(lambda: split(altered), "bad limit "+error)
    return count


def source_controls(directory, code):
    for statement in STATEMENTS.values():
        require(statement in code, "missing generated statement")
        for sep, error in ((" ", "changed"), ("\n", "duplicate")):
            changed = code.replace(statement, statement+sep+statement)
            try:
                prepare(directory, changed)
            except ValueError as exc:
                require(str(exc) == error+" generated statement", "unexpected statement rejection")
            else:
                raise ValueError("accepted duplicated test")
    return 2*len(STATEMENTS)
