#!/usr/bin/env python3
"""Check Norito in both directions against the independent Makoto reference."""
import argparse
import filecmp
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parent
MAKOTO = PACKAGE.parents[1]
SELFHOST = MAKOTO / "selfhost"
IROHA = "89227f74182d469837296ccf2ff4a7c2b44abbef"
# Recovered from the original 142-case Iroha comparison. Pin the inputs,
# historical checked program and responses independently of the new oracle.
VECTORS = "56302d43aa494bdd668a9bf292dbffb6d059ab39a559b96b9ec55e78f849d682"
PROGRAM = "fb24a8e6a1c367116de4d9cb3deef0c74be0c2ccf691f0bb3ab8e644b8c968a9"
TRANSCRIPT = "07285971fed8f67734281b32aef32e21f80c66a2f02ce012fe6d801014762c05"


def run(args, **kwargs):
    return subprocess.run(args, check=True, text=True, **kwargs)


def write_probe_manifest(directory, *, use_norito=True, proof_profile=None, norito=None):
    """Declare the local codec as a Kamotsu dependency of a generated test program."""
    manifest = '[package]\nname = "norito_probe"\nversion = "0.1.0"\nedition = "2027"\n'
    library = Path(norito or MAKOTO / "libraries" / "norito")
    toolchain = {"makoto": "0.1.0"}
    if proof_profile:
        toolchain["proof_profile"] = proof_profile
    if use_norito:
        # A 0.1 package cannot link a 0.2 library, so follow the codec's own version.
        declared = tomllib.loads((library / "Kamotsu.toml").read_text())["toolchain"]
        if declared["makoto"] != "0.1.0":
            toolchain = declared
    manifest += "\n[toolchain]\n" + "".join(f"{key} = {json.dumps(value)}\n" for key, value in toolchain.items())
    manifest += '\n[capabilities]\nio = true\n'
    if use_norito:
        relative = os.path.relpath(library, directory.resolve())
        manifest += f'\n[dependencies]\nnorito = {{ path = {json.dumps(relative, ensure_ascii=False)} }}\n'
    (directory / "Kamotsu.toml").write_text(manifest)


def cargo_artifact(project, args, name, *, binary=False, features=None):
    # Imported by the five unported benchmark launchers only.
    result = run(args + ["--message-format=json-render-diagnostics"], cwd=project,
                 stdout=subprocess.PIPE)
    for line in result.stdout.splitlines():
        if not line.startswith("{"):
            continue  # Iroha's build accelerator reports its configuration before Cargo.
        message = json.loads(line)
        if message.get("reason") != "compiler-artifact" or message["target"]["name"] != name:
            continue
        for feature, expected in (features or {}).items():
            if (feature in message["features"]) != expected:
                raise RuntimeError(f"{name} feature {feature} has unexpected setting in Cargo artifact")
        if binary and message.get("executable"):
            return Path(message["executable"])
        for path in map(Path, message["filenames"]):
            if not binary and path.suffix == ".rlib":
                if features and path.parent.name != "deps":
                    # Cargo's top-level rlib is replaced when another build selects
                    # different features. Link the exact feature-specific artifact.
                    profile = path.parent
                    for library in (profile / "deps").glob(f"lib{name}-*.rlib"):
                        unit = library.stem.removeprefix("lib")
                        fingerprint = profile / ".fingerprint" / unit / f"lib-{name}.json"
                        if not fingerprint.is_file():
                            continue
                        selected = json.loads(json.loads(fingerprint.read_text())["features"])
                        if set(selected) == set(message["features"]) and filecmp.cmp(
                                path, library, shallow=False):
                            return library
                    raise RuntimeError(f"could not pin {name} with Cargo's reported features")
                return path
    raise RuntimeError(f"Cargo did not report the {name} artifact")


def array(name, data):
    items = ", ".join(map(str, data))
    return f"let {name}: [u8; {len(data)}] = [{items}];"


def valid_case(kind, arg):
    """Return the Makoto writer and the semantic read of the reference frame."""
    widths = {"u8": 1, "u16": 2, "u32": 4, "u64": 8, "f32": 4}
    if kind in widths:
        w = widths[kind]
        return (f"encoder::write_word(&mut w, &mut body, {w}, {arg})",
                f"word_is(read_word(&input, start, end, {w}), {arg}, end)")
    if kind in ("i8", "i16", "i32", "i64"):
        width = int(kind[1:]) // 8
        value = "i64::MIN" if int(arg) == -(1 << 63) else arg
        return (f"encoder::write_signed(&mut w, &mut body, {width}, {value})",
                f"match read_signed(&input, start, end, {width}) {{ Some(w) => w.next == end && w.value == {value}, None => false }}")
    if kind == "nonzero":
        return (f"encoder::write_nonzero(&mut w, &mut body, 2, {arg})",
                f"word_is(read_nonzero(&input, start, end, 2), {arg}, end)")
    if kind in ("bool", "char"):
        value = str(bool(int(arg))).lower() if kind == "bool" else arg
        return (f"encoder::write_{kind}(&mut w, &mut body, {value})",
                f"word_is(read_{kind}(&input, start, end), {arg}, end)")
    if kind == "u128":
        lo, hi = int(arg) % (1 << 64), int(arg) >> 64
        return (f"encoder::write_wide(&mut w, &mut body, {lo}, {hi})",
                f"match read_wide(&input, start, end) {{ Some(w) => w.low == {lo} && w.high == {hi} && w.next == end, None => false }}")
    if kind in ("string", "bytes"):
        return (f"encoder::write_{kind}(&mut w, &mut body, &raw)",
                f"span_is(read_{kind}(&input, start, end, declared), &input, &raw, end)")
    if kind == "array":
        return ("encoder::write_array(&mut w, &mut body, &raw)",
                "array_end == Some(end) && decoded == raw")
    if kind in ("sequence", "map"):
        is_map = str(kind == "map").lower()
        return (f"write_words(&mut w, &mut body, {is_map}, &words)",
                f"words_are(&input, start, declared, {is_map}, &words)")
    if kind == "event":
        return ("write_event(&mut w, &mut body, &raw)", "event_is(&input, start, declared, &raw)")
    if kind in ("some", "none", "ok", "err"):
        option = kind in ("some", "none")
        codec = "option" if option else "result"
        tag = int(kind in ("some", "err"))
        inner = "item.start == end" if kind == "none" else "word_is(read_word(&input, item.start, item.end, 2), 513, end)"
        return (f"encoder::write_{codec}(&mut w, &mut body, {str(bool(tag)).lower()}, &raw)",
                f"match read_{codec}(&input, start, end, declared) {{ Some(item) => item.tag == {tag} && item.end == end && {inner}, None => false }}")
    raise ValueError(f"unknown vector kind {kind}")


def literal_case(index, row):
    kind, tag, body, candidate = row.split("\t")
    data = bytes.fromhex(candidate)
    lines = [f"fn case{index}() uses io {{", array("tag", bytes.fromhex(tag)),
             array("input", data), "let parsed = literal::parse(&tag, &input);"]
    if kind == "bad_literal":
        lines += ["print_bool(parsed == None);", "println();"]
    else:
        # Both format an empty body and reject it on parse.
        valid = "span_is(parsed, &input, &body, input.len() - 5)" if body else "parsed == None"
        lines += [array("body", bytes.fromhex(body)), f"let valid = {valid};",
                  f"let mut out: [u8; {len(data)}] = [0; {len(data)}];",
                  "let encoded = literal::format(&mut out, &tag, &body);",
                  "emit_bytes(valid, encoded, &out);"]
    return "\n".join([*lines, "}"])


def function(index, row, *, seed=False):
    if row.startswith(("literal\t", "bad_literal\t")):
        return literal_case(index, row)
    kind, arg, layout, align, name, hex_frame = row.split("\t")
    lines = [f"fn case{index}() uses io {{", array("input", bytes.fromhex(hex_frame)),
             array("name", name.encode()), "let hash = schema_hash(&name);",
             "let end = input.len();", f"let info = open_frame(&input, end, &hash, {align});"]
    if kind == "bad_frame":
        lines += ["print_bool(info == None);", "println();", "}"]
        return "\n".join(lines)
    lines += [
        "let header = match info { Some(h) => h, None => { print_bool(false); println(); return; } };",
        "let start = header.start;", "let declared = header.layout;",
    ]
    if kind in ("bad_string", "bad_bool", "bad_nonzero"):
        # Prefix readers can consume part of an enclosing span, a top-level value must be exact.
        shape = {
            "bad_string": ("read_string(&input, start, end, declared)", "s.end"),
            "bad_bool": ("read_bool(&input, start, end)", "s.next"),
            "bad_nonzero": ("read_nonzero(&input, start, end, 2)", "s.next"),
        }[kind]
        rejected = f"match {shape[0]} {{ Some(s) => {shape[1]} != end, None => true }}"
        lines += ([f"let rejected = {rejected};", "print_bool(rejected);"] if seed
                  else [f"print_bool({rejected});"])
        lines += ["println();", "}"]
        return "\n".join(lines)

    writer, reader = valid_case(kind, arg)
    if kind in ("bytes", "string", "array", "event", "some", "none", "ok", "err"):
        lines.append(array("raw", bytes.fromhex(arg)))
    if kind == "string":
        # Check the owned writer against the same frame in every advertised layout.
        lines += ["let mut value = text::empty();",
                  "let accepted = text::assign(&mut value, &raw);",
                  f"let mut owned = encoder::start(Layout::{layout}, {align});",
                  "let mut prepared = [0u8; 512];",
                  "encoder::write_text(&mut owned, &mut prepared, &value);",
                  "let used = encoder::seal(&owned, &mut prepared, &hash);",
                  "let mut same = accepted && used == Some(end);",
                  "let mut j: usize = 0;",
                  "while same && j < end invariant j <= end decreases end - j {",
                  "    same = prepared[j] == input[j]; j += 1;",
                  "}"]
        reader = f"same && ({reader})"
    if kind in ("sequence", "map"):
        words = [int(w) for w in arg.split(",")] if arg else []
        lines.append(f"let words: [u16; {len(words)}] = [{', '.join(map(str, words))}];")
    if kind == "array":
        lines.append(f"let mut decoded: [u8; {len(bytes.fromhex(arg))}] = [0; {len(bytes.fromhex(arg))}];")
        lines.append("let array_end = read_array(&input, start, end, declared, &mut decoded);")
    # Avoid shadowing the read match binder in the seed. Keep the historical
    # program byte-identical for the checked and release modes.
    binding = "output" if seed else "w"
    writer = writer.replace("&mut w,", f"&mut {binding},")
    lines += [f"let mut {binding} = encoder::start(Layout::{layout}, {align});", f"let valid = {reader};",
              "let mut body: [u8; 512] = [0; 512];", f"{writer};",
              f"emit(valid, &{binding}, &hash, &mut body);", "}"]
    return "\n".join(lines)


def build_seed(seed, out, framing, *, tests=False):
    source = out.with_suffix(".c")
    framed = out.with_suffix(".input")
    with framed.open("wb") as data:
        run(["sh", *framing], stdout=data)
    with framed.open("rb") as data, source.open("wb") as code:
        run([seed], stdin=data, stdout=code)
    cc = [os.environ.get("CC", "cc"), "-std=c11", "-Werror=return-type", "-Werror=incompatible-pointer-types"]
    if tests:
        test = out.with_suffix(".tests")
        run([*cc, "-O0", "-DMAKOTO_TEST", source, "-o", test])
        run([test])
    run([*cc, "-O2", source, "-o", out])
    return out


def program(vectors, *, seed=False):
    driver = (HERE / "driver.mkt").read_text()
    if seed:
        # The flat seed input needs the transitive dependency declarations.
        driver = driver.replace("mod text;", "mod text;\nmod sha2;\nmod sha512;\nmod simdutf8;")
    cases = [function(i, row, seed=seed) for i, row in enumerate(vectors)]
    entry = "fn main() uses io {\n" + "\n".join(f"case{i}();" for i in range(len(cases))) + "\n}"
    return driver + "\n" + "\n\n".join(cases) + "\n" + entry + "\n"


def seed_driver(seed, tmp, vectors, library):
    src = tmp / "driver-src"
    src.mkdir()
    (src / "main.mkt").write_text(program(vectors, seed=True))
    dependencies = tomllib.loads((library / "Kamotsu.toml").read_text())["dependencies"]
    for package in (library, *(library / dependencies[name]["path"] for name in ("sha2", "simdutf8"))):
        for path in (package / "src").glob("*.mkt"):
            target = src / path.name
            if target.exists():
                raise RuntimeError(f"duplicate module {path.name} in Norito closure")
            shutil.copyfile(path, target)
    return build_seed(seed, tmp / "driver", [
        SELFHOST / "input.sh", src, "payload", "encoder", "frame", "literal", "collections",
        "sha256", "text", "sha2", "sha512", "simdutf8",
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=Path, default=MAKOTO / "target/selfhost/makoto-seed")
    parser.add_argument("--iroha", type=Path, help="also check the historical Iroha revision is available")
    backends = ("selfhost", "interpreter", "native", "release")
    parser.add_argument("--backend", choices=["all", *backends], default="selfhost")
    parser.add_argument("--kamotsu", type=Path, help="existing executable for interpreter and checked native comparisons")
    parser.add_argument("--makotoc", type=Path, help="existing compiler for the release comparison")
    parser.add_argument("--norito", type=Path, help="compare a specific Makoto Norito checkout")
    args = parser.parse_args()
    selections = backends if args.backend == "all" else (args.backend,)
    if "interpreter" in selections or "native" in selections:
        if not args.kamotsu:
            parser.error("interpreter and native comparisons require --kamotsu")
        kamotsu = args.kamotsu.resolve(strict=True)
    if "release" in selections:
        if not args.makotoc:
            parser.error("release comparison requires --makotoc")
        compiler = args.makotoc.resolve(strict=True)
    if args.iroha:
        run(["git", "-C", args.iroha, "cat-file", "-e", IROHA + "^{commit}"])
    seed = args.seed.resolve(strict=True)
    library = args.norito.resolve(strict=True) if args.norito else SELFHOST / "norito-pinned/norito"
    with tempfile.TemporaryDirectory(prefix="norito-compare-") as tmp:
        tmp = Path(tmp).resolve()
        oracle = build_seed(seed, tmp / "reference", [
            SELFHOST / "maintainer/reference-input.sh", HERE / "reference.mkt", tmp / "reference-src",
            "bytes", "utf8", "decimal", "hex", "sha256", "crc64_xz", "little_endian", "leb128",
            "--", "reference_frames", "reference_decode", "reference_literals",
        ], tests=True)
        raw = subprocess.check_output([oracle, "vectors"])
        if sha256(raw).hexdigest() != VECTORS:
            raise RuntimeError("changed Iroha conformance vectors")
        vectors = raw.decode("ascii").splitlines()
        historical = program(vectors).encode()
        if sha256(historical).hexdigest() != PROGRAM:
            raise RuntimeError("changed checked Norito conformance program")
        if selections != ("selfhost",):
            write_probe_manifest(tmp, norito=library)
            src = tmp / "src"
            src.mkdir()
            (src / "main.mkt").write_bytes(historical)
        for backend in selections:
            if backend == "selfhost":
                cmd = [seed_driver(seed, tmp, vectors, library)]
            elif backend == "interpreter":
                cmd = [kamotsu, "run"]
            elif backend == "release":
                # Exercise production release lowering on the generated, I/O-based
                # test driver using the original Iroha vectors.
                with (tmp / "probe.c").open("w") as source:
                    run([compiler, "emit-c", "--release"], cwd=tmp, stdout=source)
                cmd = [tmp / "probe-release"]
                run(["cc","-std=c11","-O3","-fwrapv","-fno-strict-aliasing","-fno-builtin",
                     "-D_FORTIFY_SOURCE=0","probe.c","-o",cmd[0]], cwd=tmp)
            else:
                run([kamotsu, "build"], cwd=tmp)
                cmd = [tmp / "target/debug/norito_probe"]
            output = subprocess.check_output(cmd, cwd=tmp)
            result = subprocess.check_output([oracle, "verify"], input=output)
            if sha256(output).hexdigest() != TRANSCRIPT:
                raise RuntimeError(f"changed {backend} Norito reply transcript")
            print(f"{backend}: {result.decode('ascii').strip()}")


if __name__ == "__main__":
    main()
