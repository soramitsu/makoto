"""Compare public Makoto entry calls with an independent Makoto String encoder on Darwin ARM64."""

import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "benchmark"))
from strict_scalar import SANITIZE, SEED, TOOLCHAIN, bind

# Both original 7,044-case comparisons at Iroha 89227f74 have this digest.
ARCHIVE = "be446dc149de46366ed4124d06971e5be5a69fcb134fcaedd41b8239d3f84db8"


def sha(data):
    return sha256(data).hexdigest()


def write_json(path, value):
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as temp:
        name = Path(temp.name)
        try:
            json.dump(value, temp, indent=2, sort_keys=True)
            temp.write("\n")
            temp.close()
            name.replace(path)
        finally:
            name.unlink(missing_ok=True)


ENTRIES = ("text::empty", "text::assign", "text::length", "encoder::start", "encoder::write_text", "encoder::seal")
ALIGNMENTS = (1, 8, 16, 32, 64, 128)


def check_abi(core, names):
    types = {}
    definitions = {}
    for index, item in enumerate(core["types"]):
        kind, body = next(iter(item.items()))
        name = body["name"]["module"] + "::" + body["name"]["name"]
        types[name] = {kind: index}
        definitions[name] = body

    text, writer, layout = (types[name] for name in ("text::Text", "encoder::Writer", "payload::Layout"))
    byte, size = {"Int": "U8"}, {"Int": "Usize"}
    span = {"Slice": byte}
    expected_fields = {
        "text::Text": [("bytes", {"Array": [byte, 65535]}), ("used", size)],
        "encoder::Writer": [("layout", layout), ("alignment", size), ("pos", size), ("failed", "Bool"),
                            ("compact_length", "Bool"), ("open", size)],
    }
    for name, fields in expected_fields.items():
        if [(f["name"], f["ty"]) for f in definitions[name]["fields"]] != fields:
            raise ValueError("different native ABI for " + name)
    if definitions["payload::Layout"]["variants"] != ["Fixed", "Compact", "Dense"]:
        raise ValueError("different native layout tags")
    signatures = {
        "text::empty": ([], text),
        "text::assign": ([("RefMut", text), ("Ref", span)], "Bool"),
        "text::length": ([("Ref", text)], size),
        "encoder::start": ([("Value", layout), ("Value", size)], writer),
        "encoder::write_text": ([("RefMut", writer), ("RefMut", span), ("Ref", text)], "Unit"),
        "encoder::seal": ([("Ref", writer), ("RefMut", span), ("Ref", span)], {"Option": size}),
    }
    for name, signature in signatures.items():
        f = core["fns"][names[name]]
        parameters = [(p["mode"], f["locals"][p["local"]]["ty"]) for p in f["params"]]
        if not f["public"] or (parameters, f["ret"]) != signature:
            raise ValueError("different public signature for " + name)


def entry_indices(core_bytes, build, entries=ENTRIES, validate=check_abi):
    canonical = core_bytes.removesuffix(b"\n")
    if "sha256:" + sha(b"makoto.core.v1\0" + canonical) != build["canonical_core"]:
        raise ValueError("Core differs from the library build receipt")
    core = json.loads(canonical)
    functions = core["fns"]
    names = {f"{f['name']['module']}::{f['name']['name']}": i
             for i, f in enumerate(functions) if f["intrinsic"] is None}
    if len(names) != build["entries"]:
        raise ValueError("Core entry inventory differs from the library build")
    validate(core, names)
    return [names[name] for name in entries]


def boundary_rows(csv_file):
    with csv_file.open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    sizes = set(range(545)) | set(range(65530, 65536))
    for boundary in (768, 1024, 4096, 16383, 16384, 65535 - 40 - 3):
        sizes.update(range(boundary - 3, boundary + 4))
    expected = {(n, text, a) for n in sizes for text in ("ASCII", "multilingual") for a in ALIGNMENTS}
    if len(rows) != len(expected) or {(int(r["bytes"]), r["corpus"], int(r["alignment"])) for r in rows} != expected:
        raise ValueError("incomplete public writer boundary coverage")
    for row in rows:
        n, align = int(row["bytes"]), int(row["alignment"])
        start = (40 + align - 1) // align * align
        prefix = max(1, (n.bit_length() + 6) // 7)
        actual = tuple(int(row[k]) for k in ("padding", "prefix_bytes", "payload_bytes", "returned_cursor"))
        if actual != (start - 40, prefix, prefix + n, start + prefix + n):
            raise ValueError(f"incorrect compact result at {n} bytes, alignment {align}")
    return len(sizes), len(rows)


def writer_entries(ids):
    if len(ids) != len(ENTRIES):
        raise ValueError("unexpected writer entry count")
    return "-DWRITER_CORE_ENTRIES=" + ",".join(map(str, ids))


def writer_program(stage, seed):
    source = subprocess.check_output([
        "sh", TOOLCHAIN / "maintainer/reference-input.sh", HERE / "public_string_abi.mkt", stage / "src",
        "bytes", "crc64_xz", "leb128", "little_endian", "utf8", "--", "aligned_string", "writer_api",
    ])
    program = subprocess.check_output([seed], input=source).decode()
    program = bind(program, "empty", r"void @\(void\)", """
    extern void abi_empty(void);
    abi_empty();
""")
    program = bind(program, "assign", r"m_bool @\(m_slice v_input\)", """
    extern _Bool abi_assign(const uint8_t *, size_t);
    return abi_assign(v_input.data, v_input.len);
""")
    program = bind(program, "snapshot", r"m_usize @\(m_bytes v_out\)", """
    extern size_t abi_snapshot(uint8_t *, size_t);
    return abi_snapshot(v_out.data, v_out.len);
""")
    program = bind(program, "start", r"m_bool @\(m_usize v_alignment\)", """
    extern _Bool abi_start(size_t);
    return abi_start(v_alignment);
""")
    program = bind(program, "pos", r"m_usize @\(void\)", """
    extern size_t abi_pos(void);
    return abi_pos();
""")
    program = bind(program, "write", r"m_bool @\(m_bytes v_out\)", """
    extern _Bool abi_write(uint8_t *, size_t);
    return abi_write(v_out.data, v_out.len);
""")
    program = bind(program, "seal", r"m_usize @\(m_bytes v_out, m_slice v_schema\)", """
    extern size_t abi_seal(uint8_t *, size_t, const uint8_t *, size_t);
    return abi_seal(v_out.data, v_out.len, v_schema.data, v_schema.len);
""")
    (stage / "driver.c").write_text(program)
    return sha(source)


def run_replay():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("image", "core", "build", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--seed", type=Path, default=SEED)
    parser.add_argument("--check", action="store_true", help="instrument the caller with ASan and UBSan")
    args = parser.parse_args()
    if sys.platform != "darwin" or platform.machine() != "arm64":
        parser.error("the library ABI is Darwin ARM64")
    receipt = args.build.read_bytes()
    build = json.loads(receipt)
    core = args.core.read_bytes()
    ids = entry_indices(core, build)
    library = args.image.read_bytes()
    if sha(library) != build["image_sha256"]:
        raise ValueError("native library differs from its build receipt")
    seed = args.seed.resolve(strict=True)
    args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out) as tmp:
        stage = Path(tmp).resolve()
        # Load the exact authenticated bytes even if a concurrent build replaces the input.
        (stage / "library.dylib").write_bytes(library)
        adapter = (HERE / "writer_abi.c").read_bytes()
        (stage / "writer_abi.c").write_bytes(adapter)
        driver_input = writer_program(stage, seed)
        exe = stage / "public-abi-check"
        flags = SANITIZE if args.check else []
        subprocess.run(["cc", "-std=c11", "-O2", "-fno-strict-aliasing", "-fwrapv", "-Werror=return-type",
                        *flags, writer_entries(ids), "driver.c", "writer_abi.c", "-o", exe], cwd=stage, check=True)
        observations = stage / "observations.csv"
        with observations.open("wb") as rows:
            subprocess.run([exe], cwd=stage, stdout=rows, check=True)
        metrics = writer_summary(observations)
        csv_sha = sha(observations.read_bytes())
        if csv_sha != ARCHIVE:
            raise ValueError("writer observations differ from the archived comparison")
        csv_name = f"observations-{csv_sha}.csv"
        observations.replace(args.out / csv_name)
        write_json(args.out / "report.json", {
            "image_sha256": sha(library), "core_sha256": sha(core), "canonical_core": build["canonical_core"],
            "native_build_receipt_sha256": sha(receipt), "core_entries": dict(zip(ENTRIES, ids)),
            "reference": "aligned_string.mkt", "archived_observations_sha256": ARCHIVE,
            "driver_input_sha256": driver_input, "adapter_sha256": sha(adapter), "sanitized": args.check,
            "seed_sha256": sha(seed.read_bytes()), "executable_sha256": sha(exe.read_bytes()),
            "driver_sha256": sha((HERE / "public_string_abi.mkt").read_bytes()),
            "replay_sha256": sha(Path(__file__).read_bytes()),
            "observations": csv_name, "observations_sha256": csv_sha, **metrics,
        })
    return metrics


def writer_summary(observations):
    count, cases = boundary_rows(observations)
    return {
        "text_lengths": count, "cases": cases, "alignments": ALIGNMENTS,
        "successful_writes": 2 * cases, "short_refusals": cases,
        "invalid_assignments": 3, "invalid_alignments": 3, "invalid_schema": 1,
    }


def main():
    result = run_replay()
    print(f"{result['cases']} public ABI cases passed across {result['text_lengths']} string lengths")


if __name__ == "__main__":
    main()
