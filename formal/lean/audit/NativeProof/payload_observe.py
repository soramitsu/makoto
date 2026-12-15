"""Compare payload transfers and destruction at every prefix of the direct table run."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from retry_c import exact, require
import payload_c
import table_cases_c
from wide_reserve import PROCESS

HERE = Path(__file__).resolve().parent


def expected(rows):
    """Predict ownership from input bytes and the Core schedule, independently of C."""
    table_cases_c.inputs(rows)
    chains = [[] for _ in range(4)]
    capacities = [0] * 4
    storage = [0] * 4
    calls, cleanup, payload_cleanup = [], [[]], [[]]
    serial = 0

    def issue(size):
        nonlocal serial
        if not size:
            return 0
        serial += 1
        return serial

    for i, row in enumerate(rows, 1):
        key, value = row["key"], row["value"]
        k = issue(len(key))
        v = issue(len(value)) if value is not None else None
        slot = 0
        for byte in key:
            slot = (3 * slot + byte) % 4
        chain = chains[slot]
        index = next((j for j, e in enumerate(chain) if e[0] == key), None)
        inside, caller, retired = [], [], []
        request = grant = 0
        previous = result = None
        error = False
        if v is None:
            caller.append(k)  # The borrowed query is released before the reply.
        if index is not None:
            old_key, result, old_k, previous = chain[index]
            caller.append(previous)
            if v is None:
                inside.append(old_k)
                del chain[index]
            else:
                inside.append(k)
                chain[index] = (old_key, value, old_k, v)
        elif v is not None:
            if len(chain) == capacities[slot]:
                cap = max(1, 2 * capacities[slot])
                request = cap * 48
                error = row["fail_at"] == 1
                if error:
                    inside.extend([k, v])
                else:
                    grant = issue(request)
                    if storage[slot]:
                        retired.append(storage[slot])
                    capacities[slot], storage[slot] = cap, grant
            if not error:
                chain.append((key, value, k, v))

        byte_view = [[[a, b] for a, b, _, _ in c] for c in chains]
        require(exact(row["buckets"], byte_view) and exact(row["capacity"], capacities)
                and exact(row["previous"], result) and exact(row["attempts"], int(request != 0))
                and row["reply"] == ("error" if error else "ok"), f"wrong Core transfer at call {i}")
        owners = [[[a, b] for _, _, a, b in c] for c in chains]
        calls.append(dict(key=k, value=v, request=request, grant=grant, error=error, previous=previous,
                          inside=[p for p in inside if p], caller=[p for p in caller if p],
                          retired=retired, buckets=owners, storage=storage.copy()))
        all_ids, payloads = [], []
        for entries, bucket in zip(owners, storage, strict=True):
            ids = [p for pair in entries for p in pair if p]
            payloads.extend(ids)
            all_ids.extend(ids)
            if bucket:
                all_ids.append(bucket)
        cleanup.append(all_ids)
        payload_cleanup.append(payloads)
    return dict(calls=calls, cleanup=cleanup, payload_cleanup=payload_cleanup)


def validate(rows, report):
    require(exact(report, expected(rows)), "wrong table lifetime records")


def record_controls(rows, original):
    # Keep every byte observation unchanged. Alias, omission, lifetime phase,
    # order and empty-vs-absent errors must still fail the identity comparison.
    controls = [
        (("calls", 0, "key"), True),
        (("calls", 3, "previous"), None),
        (("calls", 4, "buckets", 2, 0), [4, 4]),
        (("calls", 6, "inside"), [10, 9]),
        (("calls", 9, "retired"), []),
        (("calls", 15, "buckets", 1, 0, 0), 29),
        (("calls", 21, "inside"), [38]),
        (("calls", 22, "caller"), [36, 39]),
        (("calls", 24, "grant"), 28),
        (("cleanup", 35), []),
        (("payload_cleanup", 5), [3, 4, 5, 5]),
        (("payload_cleanup", 35), [4]),
    ]
    for path, value in controls:
        changed = deepcopy(original)
        target = changed
        for field in path[:-1]:
            target = target[field]
        require(not exact(target[path[-1]], value), f"unchanged payload control {path}")
        target[path[-1]] = value
        try:
            validate(rows, changed)
        except ValueError as exc:
            if str(exc) != "wrong table lifetime records":
                raise
        else:
            raise ValueError(f"accepted changed payload record {path}")
    return len(controls)


def build(work, raw, sanitize, fixture="table_cases.c"):
    (work / "process.c").write_bytes(raw)
    flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DCAPTURE_PAYLOADS"]
    if sanitize:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    subprocess.run([*flags, fixture, "-o", "observe"], cwd=work, check=True)


def capacity_controls(work, raw, sanitize):
    # Give a non-owning sentinel the address of a live buffer. Check the
    # actual free arguments on both zero-length and partially filled owners.
    source = raw.decode("ascii")
    parts = payload_c.bodies(source)
    failures = {
        "skipKey": b"missing payload release\n",
        "skipEmpty": b"missing payload release\n",
        "sentinel": b"unexpected payload release\n",
        "wrongSize": b"wrong payload request\n",
    }

    def check(label, program, error):
        build(work, program, sanitize, "payload_capacity.c")
        result = subprocess.run([work / "observe"], cwd=work, capture_output=True)
        require(result.returncode == int(bool(error)) and not result.stdout and result.stderr == error,
                f"unexpected capacity result for {label}: {result.returncode}, {result.stderr!r}")

    check("original", raw, b"")
    for label, name, before, after in payload_c.EDITS:
        if label in failures:
            body = parts[name]
            require(source.count(body) == body.count(before) == 1, f"ambiguous payload edit {label}")
            changed = source.replace(body, body.replace(before, after))
            check(label, changed.encode("ascii"), failures.pop(label))
    require(not failures, f"missing payload capacity controls: {failures}")


def capture(work, rows, commands, count):
    data = "\n".join([str(count), *commands[:count]]) + "\n"
    run = subprocess.run([work / "observe"], cwd=work, input=data, text=True, capture_output=True)
    require(run.returncode == 0, f"table prefix {count} failed: {run.stderr}")
    table_cases_c.compare(rows[:count], run.stdout.splitlines())
    records = [json.loads(line) for line in run.stderr.splitlines()]
    require(len(records) == count + 1, f"missing lifetime observations through {count}")
    cleanup = records.pop()
    require(type(cleanup) is dict and set(cleanup) == {"cleanup", "payload_cleanup"},
            f"bad cleanup record after {count}")
    return records, cleanup


def order_controls(work, raw, sanitize, rows, commands, report):
    # All three edits are memory-safe on this trace and release all blocks.
    # Check the resulting order, independently of the C byte snapshots.
    key = b"    mk_drop_mk_s5(&(x->f0));"
    value = b"    mk_drop_mk_vec_uint8_t(&(x->f1));"
    controls = [
        (key + b"\n" + value, value + b"\n" + key, 7),
        (b"mk_drop_mk_s6(&(x->ptr[i]));", b"mk_drop_mk_s6(&(x->ptr[x->len - 1 - i]));", 15),
        (b"mk_drop_mk_vec_mk_s6(&(x->data[i]));", b"mk_drop_mk_vec_mk_s6(&(x->data[3 - i]));", 35),
    ]
    for before, after, n in controls:
        require(raw.count(before) == 1, f"missing C cleanup site {before!r}")
        build(work, raw.replace(before, after), sanitize)
        records, cleanup = capture(work, rows, commands, n)
        predicted = deepcopy(report["calls"][:n])
        if n == 7:
            predicted[-1]["inside"].reverse()
        require(exact(records, predicted), f"wrong call sequence in C cleanup control {n}")
        call = predicted[-1]
        all_ids, payloads = [], []
        for i in reversed(range(4)) if n == 35 else range(4):
            bucket = call["buckets"][i]
            for pair in reversed(bucket) if n == 15 else bucket:
                ids = [p for p in (reversed(pair) if n == 7 else pair) if p]
                all_ids.extend(ids)
                payloads.extend(ids)
            if call["storage"][i]:
                all_ids.append(call["storage"][i])
        require(all_ids != report["cleanup"][n] and
                exact(cleanup, dict(cleanup=all_ids, payload_cleanup=payloads)),
                f"missing C cleanup counterexample at {n}")
    return len(controls)


def check(process: Path, rows: list, sanitize: bool):
    raw = process.read_bytes()
    require(sha256(raw).hexdigest() == PROCESS, "review changed C before measuring payload lifetimes")
    commands = table_cases_c.inputs(rows).splitlines()[1:]
    want = expected(rows)
    with tempfile.TemporaryDirectory(prefix="payload-lifetimes-") as tmp:
        work = Path(tmp)
        for name in ("table_cases.c", "payload_observe.c", "payload_capacity.c"):
            shutil.copyfile(HERE / name, work / name)
        build(work, raw, sanitize)
        all_ids, payloads = [], []
        for n in range(len(rows) + 1):
            calls, cleanup = capture(work, rows, commands, n)
            require(exact(calls, want["calls"][:n]), f"changed payload transfers through call {n}")
            all_ids.append(cleanup["cleanup"])
            payloads.append(cleanup["payload_cleanup"])
        report = dict(calls=calls, cleanup=all_ids, payload_cleanup=payloads)
        validate(rows, report)
        malformed = record_controls(rows, report)
        edits = order_controls(work, raw, sanitize, rows, commands, report)
        capacity_controls(work, raw, sanitize)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Matched {len(calls)} calls and {len(all_ids)} prefix cleanups with {mode}. "
          f"Rejected {malformed} changed lifetime records, detected {edits} reordered C drops "
          "and caught four changed capacity or key drops.", flush=True)
    return report
