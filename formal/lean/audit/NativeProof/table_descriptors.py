"""Replay the descriptor bytes of one C execution against the Core snapshots."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from get_allocation import require
from linked_goals import prove_module
import table_cases_c
from wide_reserve import PROCESS


def render(rows, records):
    # Pointer identities are meaningful only within this run. Construct a
    # fresh readable map at each call, allowing reuse after a release.
    require(len(records) == 306 and len(rows) == 35, "incomplete descriptor capture")
    code = ["import TableABI", "namespace NativeProof.TableCapture", "open TableReplay"]
    cursor = 0
    for i, row in enumerate(rows, 1):
        pool, conditions, controls = {}, [], []
        require(len(row["buckets"]) == 4, "wrong number of captured buckets")
        for bucket, entries in enumerate(row["buckets"]):
            raw = bytearray()
            for key, value in entries:
                for payload in (key, value):
                    require(cursor < len(records), "missing captured descriptor")
                    record = re.fullmatch(r"(\d+) (\d+) ([0-9a-f]{48})", records[cursor])
                    cursor += 1
                    require(record and int(record[1]) == i, f"misplaced descriptor at call {i}")
                    name = int(record[2])
                    require(name < 2**64 and bool(name) == bool(payload), f"bad owner at call {i}")
                    if name:
                        require(name not in pool, f"shared payload at call {i}")
                        pool[name] = list(bytes(payload))
                    raw.extend(bytes.fromhex(record[3]))
            conditions.append(f"TableBytes.decode (TableABI.read pool{i}) {list(raw)} {len(entries)} = "
                              f"some ((decode r{i}).buckets {bucket})")
            # Call 5 has two different nonempty payloads of equal length.
            # Check both malformed and well-formed but incorrect edits.
            if i == 5 and bucket == 2:
                require(len(raw) == 48 and entries == [[[195, 169], [0, 255]]],
                        "review descriptor controls for call 5")
                edits = [bytes(8) + raw[8:], raw[:8] + (1).to_bytes(8, "little") + raw[16:],
                         raw[:16] + (3).to_bytes(8, "little") + raw[24:], raw[24:] + raw[:24]]
                for changed in edits:
                    controls.append(f"TableBytes.decode (TableABI.read pool5) {list(changed)} 1 ≠ "
                                    "some ((decode r5).buckets 2)")
        code.append(f"private def pool{i} : GrowHeap.Heap := fun p =>")
        code.extend(f"  if p = {p} then some {v} else" for p, v in pool.items())
        code.append("  none")
        code.append(f"theorem call{i} :\n    " + " ∧\n    ".join(conditions) + " := by decide +kernel")
        code.append(f"run_cmd checkNativeProofAxioms ``call{i}")
        for n, cond in enumerate(controls):
            code.append(f"theorem edit{n} : {cond} := by decide +kernel")
            code.append(f"run_cmd checkNativeProofAxioms ``edit{n}")
    require(cursor == len(records), "surplus captured descriptor")
    code.append("end NativeProof.TableCapture")
    return "\n".join(code) + "\n"


def check(work, env, sanitize):
    source = (work / "process.c").read_bytes()
    require(sha256(source).hexdigest() == PROCESS, "review C before capturing descriptors")
    expected = json.loads((work / "table_cases.json").read_bytes())
    data = table_cases_c.inputs(expected)
    # Keep raw addresses and the generated Lean declarations out of
    # portable exports. They change with ASLR and sanitizer allocation.
    with tempfile.TemporaryDirectory(prefix="descriptor-capture-") as tmp:
        run = Path(tmp)
        (run / "process.c").write_bytes(source)
        shutil.copyfile(Path(__file__).with_name("table_cases.c"), run / "table_cases.c")
        flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-DCAPTURE_TABLE_DESCRIPTORS"]
        if sanitize:
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
        subprocess.run([*flags, "table_cases.c", "-o", "capture"], cwd=run, check=True)
        result = subprocess.run([run / "capture"], cwd=run, text=True, input=data, capture_output=True)
        require(result.returncode == 0, f"descriptor capture failed with exit code {result.returncode}")
        lines = result.stdout.splitlines()
        table_cases_c.compare(expected, lines)
        body = render([json.loads(line) for line in lines], result.stderr.splitlines())
        isolated = dict(env, LEAN_PATH=os.pathsep.join([str(run), str(work), env["LEAN_PATH"]]))
        prove_module(run, "TableCapture", "", body, isolated)
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Lean and leanchecker decoded 306 descriptors across 140 bucket snapshots from {mode} "
          "and distinguished four changed entries.", flush=True)
