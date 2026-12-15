"""Check callback and release order in the generated C table destructor."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

import drop_c
from get_allocation import require
from wide_reserve import PROCESS


VECTOR = "mk_drop_mk_vec_uint8_t"
FUNCTIONS = (drop_c.FREE, VECTOR, "mk_drop_mk_s5", drop_c.ENTRY, drop_c.VECTOR, drop_c.ARRAY, drop_c.TABLE)
EDITS = {label: (name, original, changed) for label, name, original, changed in drop_c.EDITS}


def render(raw: bytes):
    require(sha256(raw).hexdigest() == PROCESS, "review changed process C before table destruction")
    source = raw.decode("ascii")
    bodies = {}
    for fn in FUNCTIONS:
        definition = rf"^static (?:inline )?void {fn}\([^()\n]*\) \{{\n.*?^}}"
        body, = re.findall(definition, source, re.M | re.S)
        bodies[fn] = body
    # Keep the emitted calls and arguments intact. Observe byte vectors
    # even at zero capacity and distinguish a heap request from free().
    for fn, probe in [(VECTOR, "descriptor(x);"), (drop_c.FREE, "request(p, size, align);")]:
        bodies[fn] = bodies[fn].replace("{\n", "{\n    " + probe + "\n", 1)
    rename = re.compile(r"\b(?:" + "|".join(FUNCTIONS) + r")\b")
    programs, calls = [], []
    for name in ("original", *EDITS):
        variant = bodies.copy()
        if name in EDITS:
            fn, old, new = EDITS[name]
            require(variant[fn].count(old) == 1 and new != old, f"missing table drop control {name}")
            variant[fn] = variant[fn].replace(old, new)
        program = rename.sub(lambda m: name + "_" + m[0], "\n".join(variant.values()))
        programs.append(program)
        calls.append(f'    run("{name}", {name}_mk_drop_mk_s4, mixed);')
    harness = Path(__file__).with_name("drop_observe.c").read_text(encoding="utf-8")
    for marker, parts in (("/* @BODIES@ */", programs), ("/* @CALLS@ */", calls)):
        require(harness.count(marker) == 1, f"wrong table drop observer marker {marker}")
        harness = harness.replace(marker, "\n".join(parts))
    return harness


def expected():
    def release(name, size, align):
        return f" release:{name}({size},{align}) free:{name}"

    def bucket(i, cap):
        return release(f"B{i}", cap * 48, 8)

    def field(name):
        return f" drop:{name}" + ("" if name == "V30" else release(name, 1, 1))

    def pair(slot):
        return field("K" + slot) + field("V" + slot)

    b0, b1, b3 = bucket(0, 2), bucket(1, 1), bucket(3, 2)
    first, last = pair("00") + b0, pair("30") + pair("31") + b3
    original = first + b1 + last
    observations = {
        "fresh": "",
        "retained": bucket(0, 1) + bucket(1, 8) + bucket(2, 1) + bucket(3, 1),
        "original": original,
        "shortArray": first + b1,
        "staleEntry": pair("00") + pair("01") + b0 + pair("10") + b1 + last,
        "skipEmpty": first + last,
        "swapped": (field("V00") + field("K00") + b0 + b1 + field("V30") + field("K30")
                    + field("V31") + field("K31") + b3),
        "firstOnly": first * 4,
        "freeSentinel": first + b1 + bucket(2, 0) + last,
        "noFree": re.sub(r" free:\w+", "", original),
    }
    require(len(set(observations.values())) == len(observations) == 10, "ineffective table drop control")
    return "".join(name + observations[name] + "\n" for name in ("fresh", "retained", "original", *EDITS))


def check(process: Path, sanitize: bool):
    raw = process.read_bytes()
    with tempfile.TemporaryDirectory(prefix="table-drop-") as tmp:
        work = Path(tmp)
        (work / "process.c").write_bytes(raw)
        (work / "drop.c").write_text(render(raw), encoding="ascii")
        flags = ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"]
        if sanitize:
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
        subprocess.run([*flags, "drop.c", "-o", "drop"], cwd=work, check=True)
        run = subprocess.run([work / "drop"], cwd=work, text=True, capture_output=True)
        require(not run.returncode and not run.stderr, f"C table drop observer failed: {run.stderr}")
        require(run.stdout == expected(), f"changed C table drop trace:\n{run.stdout}")
    mode = "ASan and UBSan" if sanitize else "ordinary C"
    print(f"Matched three table destruction traces and {len(EDITS)} changed C paths with {mode}.", flush=True)
