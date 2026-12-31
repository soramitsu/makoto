"""Check frame::open_frame against an independent Makoto reader and archived Iroha observations."""

import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent / "benchmark"
sys.path.insert(0, str(BENCH))
sys.path.insert(0, str(HERE))
from strict_scalar import SANITIZE, SEED, TOOLCHAIN, bind

FRAME_HASH = "6f27af3536607abd8d4e94a00733c84d41563b05515128ec086627554443f87b"
# Both checked and release observations at Iroha 89227f74 have this digest.
ARCHIVE = "9d413a93d1802b25e1954d7add1fd8ccae18245b3f431fd20d010fb58a683da7"

ENTRY = "frame::open_frame"
ALIGNMENTS = (8, 16, 64, 128)
LAYOUTS = ("Fixed", "Compact", "Dense")
SIZES = (0, 1, 7, 15, 16, 17, 118, 119, 120, 127, 128, 255, 256, 16383, 16384, 65535)
INVALID_FRAMES = {
    "magic", "major", "minor", "flags", "compression", "schema", "length_lo", "length_hi",
    "checksum_lo", "checksum_hi", "payload_first", "payload_last", "truncate_empty",
    "truncate_magic", "truncate_header", "truncate_at_header", "truncate_before_payload",
    "truncate_last", "trailing_frame_byte",
}
ABI_REFUSALS = {"abi_align_zero", "abi_align_nonpower", "abi_used_beyond_capacity",
                "abi_short_schema", "abi_wrong_schema"}
INVALID_STRINGS = {"no_payload", "bad_utf8", "short_string", "trailing_string_byte"}


def check_reader_abi(core, names):
    types = {}
    for index, declaration in enumerate(core["types"]):
        kind, body = next(iter(declaration.items()))
        types[body["name"]["module"], body["name"]["name"]] = ({kind: index}, body)

    layout, layout_def = types["payload", "Layout"]
    frame, frame_def = types["frame", "Frame"]
    size = {"Int": "Usize"}
    span = {"Slice": {"Int": "U8"}}
    fields = [(f["name"], f["ty"]) for f in frame_def["fields"]]
    if "Enum" not in layout or layout_def["variants"] != ["Fixed", "Compact", "Dense"]:
        raise ValueError("different native Layout representation")
    if "Struct" not in frame or fields != [("start", size), ("layout", layout)]:
        raise ValueError("different native Frame representation")
    f = core["fns"][names[ENTRY]]
    params = [(p["mode"], f["locals"][p["local"]]["ty"]) for p in f["params"]]
    if not f["public"] or f["ret"] != {"Option": frame} or params != [("Ref", span), ("Value", size)] * 2:
        raise ValueError("different public signature for " + ENTRY)


def reader_summary(observations):
    header, sep, body = observations.read_bytes().partition(b"\n")
    # Only the new column labels differ. Pin order, values and the full corpus.
    historical = header.replace(b"reference_", b"rust_") + sep + body
    if header.count(b"reference_") != 3 or sha256(historical).hexdigest() != ARCHIVE:
        raise ValueError("reader observations differ from the archived comparison")
    with observations.open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    expected = set()
    for layout in LAYOUTS:
        for alignment in ALIGNMENTS:
            singles = INVALID_FRAMES | INVALID_STRINGS | ABI_REFUSALS | {"other_type_alignment"}
            if layout != "Dense" and alignment > 8:
                singles |= {"padding_first", "padding_last"}
            expected.update((layout, alignment, kind, None) for kind in singles)
            expected.update((layout, alignment, kind, n)
                            for kind in ("valid", "unused_capacity") for n in SIZES)
    keys = {(r["layout"], int(r["encoded_alignment"]), r["case"],
             int(r["corpus_bytes"]) if r["case"] in ("valid", "unused_capacity") else None) for r in rows}
    if expected != keys or len(rows) != len(expected):
        raise ValueError("incomplete native reader coverage")
    for row in rows:
        kind = row["case"]
        if kind in ABI_REFUSALS:
            columns = ("reference_frame", "reference_string", "reference_payload_string")
            if row["makoto_frame"] != "false" or any(row[k] != "na" for k in columns):
                raise ValueError("incorrect Makoto-only ABI refusal")
            continue
        if row["reference_frame"] != row["makoto_frame"]:
            raise ValueError("structural readers disagree")
        if row["makoto_frame"] == "true":
            align, used = int(row["requested_alignment"]), int(row["used"])
            start = 40 if row["layout"] == "Dense" else (40 + align - 1) // align * align
            if (int(row["start"]), int(row["payload_length"])) != (start, used - start):
                raise ValueError("incorrect payload range")
    return {
        "cases": len(rows), "layouts": LAYOUTS, "alignments": ALIGNMENTS, "text_lengths": SIZES,
        "structural_agreements": sum(r["reference_frame"] != "na" for r in rows),
        "structurally_accepted": sum(r["makoto_frame"] == "true" for r in rows),
        "structurally_rejected": sum(r["reference_frame"] == "false" for r in rows),
        "makoto_only_abi_refusals": sum(r["case"] in ABI_REFUSALS for r in rows),
        "structurally_valid_invalid_strings": sum(r["case"] in INVALID_STRINGS for r in rows),
        "valid_strings_exceeding_reference_view_padding_limit": sum(
            r["reference_payload_string"] == "true" and r["reference_string"] == "false" for r in rows),
        "preserved_input_and_schema": len(rows),
    }


def driver_source(tmp, seed, image):
    local = tmp / "local"
    local.mkdir()
    modules = ["aligned_string", "reader_api"]
    original = (HERE / "public_frame_reader.mkt").read_bytes()
    driver = original.decode()
    shutil.copyfile(HERE / "aligned_string.mkt", local / "aligned_string.mkt")
    if image:
        shutil.copyfile(HERE / "reader_api.mkt", local / "reader_api.mkt")
    else:
        shutil.copyfile(HERE / "reader_source.mkt", local / "reader_api.mkt")
        shutil.copyfile(HERE / "reader_crc.mkt", local / "reader_crc.mkt")
        shutil.copyfile(BENCH / "crc_reference.mkt", local / "crc_reference.mkt")
        for name in ("simdutf8", "payload", "frame"):
            package = "simdutf8" if name == "simdutf8" else "norito"
            for path in (TOOLCHAIN / "norito-pinned" / package / "src").glob(name + ".*mkt"):
                shutil.copyfile(path, local / path.name)
        frame = local / "frame.mkt"
        contents = frame.read_bytes()
        text = contents.decode()
        call = "crc64_xz(&input, start, used)"
        if sha256(contents).hexdigest() != FRAME_HASH or text.count(call) != 1:
            raise ValueError("changed frame reader, review the long CRC binding")
        frame.write_text(text.replace(call, "(if used - start <= 255 { " + call +
                                      " } else { reader_crc::long_payload(&input[start..used]) })"))
        imports = ["crc_reference", "reader_crc", "simdutf8", "payload", "frame"]
        driver = "".join(f"mod {m};\n" for m in imports) + driver
        modules = imports + modules
    (local / "main.mkt").write_text(driver)
    source = subprocess.check_output([
        "sh", TOOLCHAIN / "maintainer/reference-input.sh", local / "main.mkt", tmp / "src",
        "bytes", "crc64_xz", "leb128", "little_endian", "utf8", "--", *modules,
    ])
    program = subprocess.check_output([seed], input=source).decode()
    if image:
        program = bind(program, "open", r"m_usize @\(m_slice v_input, m_usize v_used, m_slice v_schema, "
                       r"m_usize v_alignment, m_usize v_layout\)", """
    extern size_t reader_open(const uint8_t *, size_t, size_t, const uint8_t *, size_t, size_t, size_t);
    return reader_open(v_input.data, v_input.len, v_used, v_schema.data, v_schema.len,
                       v_alignment, v_layout);
""")
    return original, source, program


def replay(args, tmp):
    seed = args.seed.resolve(strict=True)
    flags = ["-std=c11", "-O2", "-fwrapv", "-fno-strict-aliasing", "-Werror=return-type"]
    if args.check:
        flags.extend(SANITIZE)
    inputs = []
    report = {"reference": "aligned_string.mkt", "seed_sha256": sha256(seed.read_bytes()).hexdigest(),
              "archived_observations_sha256": ARCHIVE, "sanitized": args.check}
    if args.image:
        from public_string_abi import entry_indices, sha, write_json
        receipt = args.build.read_bytes()
        build = json.loads(receipt)
        core = args.core.read_bytes()
        index, = entry_indices(core, build, (ENTRY,), check_reader_abi)
        library = args.image.read_bytes()
        if sha(library) != build["image_sha256"]:
            raise ValueError("native library differs from its build receipt")
        # Load exactly the bytes checked here, even if another build replaces the input.
        (tmp / "library.dylib").write_bytes(library)
        adapter = (HERE / "reader_abi.c").read_bytes()
        (tmp / "reader_abi.c").write_bytes(adapter)
        inputs = [f"-DFRAME_CORE_INDEX={index}", "reader_abi.c"]
        report.update(image_sha256=sha(library), core_sha256=sha(core), canonical_core=build["canonical_core"],
                      native_build_receipt_sha256=sha(receipt), core_entries={ENTRY: index},
                      adapter_sha256=sha(adapter), shared_runner_sha256=sha((HERE / "public_string_abi.py").read_bytes()))
    driver, source, program = driver_source(tmp, seed, bool(args.image))
    (tmp / "reader.c").write_text(program)
    subprocess.run(["cc", *flags, "reader.c", *inputs, "-o", "reader"], cwd=tmp, check=True)
    observations = tmp / "observations.csv"
    with observations.open("wb") as rows:
        subprocess.run([tmp / "reader"], stdout=rows, check=True, cwd=tmp)
    metrics = reader_summary(observations)
    if args.out:
        csv_sha = sha(observations.read_bytes())
        name = f"observations-{csv_sha}.csv"
        report.update(metrics, observations=name, observations_sha256=csv_sha,
                      driver_sha256=sha(driver), driver_input_sha256=sha(source),
                      executable_sha256=sha((tmp / "reader").read_bytes()),
                      replay_sha256=sha(Path(__file__).read_bytes()))
        observations.replace(args.out / name)
        write_json(args.out / "report.json", report)
    return metrics


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=SEED)
    parser.add_argument("--check", action="store_true", help="enable AddressSanitizer and UndefinedBehaviorSanitizer")
    for key in ("image", "core", "build", "out"):
        parser.add_argument("--" + key, type=Path)
    args = parser.parse_args()
    fields = (args.image, args.core, args.build, args.out)
    if any(fields) and not all(fields):
        parser.error("supply --image, --core, --build and --out together for public ABI replay")
    if args.image:
        if sys.platform != "darwin" or platform.machine() != "arm64":
            parser.error("the library ABI is Darwin ARM64")
        args.out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out, prefix="reader-") as tmp:
        result = replay(args, Path(tmp).resolve())
    mode = "native image" if args.image else "pinned source with long CRC binding"
    print(f"{mode}: {result['cases']} reader cases, {result['structural_agreements']} structural comparisons, "
          f"{result['makoto_only_abi_refusals']} ABI refusals, all rows match the archive")


if __name__ == "__main__":
    main()
