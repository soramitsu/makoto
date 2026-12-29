"""Exercise the staged Windows crypto ABI and the verified Makoto executable."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from build import msvc_environment
from fixture import build, require
from formal.native.core_binding import run_checker
from stage import SRC, WINDOWS


def reference_program():
    """Embed public counted byte strings without interpolating data as source."""
    root = Path(__file__).resolve().parent
    raw = (root / "vectors.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() ==
            "3d7cd8c0dd431f2b31d02878f0271743f75ec6e1c95efec527b8ffd435ba4d2a",
            "review the regenerated crypto vectors before updating their digest")
    vectors = json.loads(raw)
    groups = {
        "x25519": (8, "seed peer public shared"),
        "mlkem": (2, "seed public ciphertext shared rejected"),
        "mldsa": (2, "public domain message signature"),
        "chacha": (12, "key nonce message aad sealed blocks"),
        "argon": (4, "password salt memory time lanes tag"),
        "bls": (4, "scalar message dst aug signature"),
    }
    lines = [(root / "references.c").read_text(encoding="ascii"),
             "int main(void) {", "CHECK(mk_crypto_init() == 1);",
             "memset(buffer, 0xa5, sizeof buffer);"]
    require(vectors.keys() == groups.keys(), "unexpected crypto vector groups")
    index = 0
    for group, (count, fields) in groups.items():
        require(len(vectors[group]) == count, f"missing {group} cases")
        for row in vectors[group]:
            index += 1
            args = []
            for field in fields.split():
                value = row[field]
                if field in {"memory", "time", "lanes"}:
                    args.append(str(int(value)))
                else:
                    name = f"v{index}_{field}"
                    data = bytes.fromhex(value)
                    lines.append(f"static const uint8_t {name}[] = {{")
                    for start in range(0, len(data), 32):
                        lines.append(",".join(map(str, data[start:start + 32])) + ",")
                    lines.append("0xd7};")
                    args.append(f"(bytes){{{name}, {len(data)}}}")
            lines.append(f"vector = {index}; {group}({', '.join(args)});")
    modulus = run_checker("windows/provider_cases", ["order"], [])
    require(len(modulus) == 32, "expected the four-limb BLS order")
    order = ",".join(map(str, modulus))
    lines += [f"uint8_t order[32] = {{{order}}};",
              "bls_boundary(order);",
              'printf("%u independent vectors, %u Windows crypto checks passed\\n", vector, checks);',
              "return 0;", "}"]
    return "\n".join(lines)


def check_abi(directory, arch, prefix, linker):
    """Use the provisioned crypto.obj, including operations beyond the Makoto fixture."""
    env = msvc_environment(arch)
    compiler = shutil.which("cl.exe", path=env["PATH"])
    require(compiler, "missing MSVC compiler for Windows crypto ABI checks")
    source = SRC.parent / "tests/runtime/windows-crypto/crypto-smoke.c"
    lib = prefix / "lib"
    env["LIB"] = str(lib)

    def run(*args):
        subprocess.run(args, env=env, cwd=directory, input=b"", check=True, timeout=120)

    # The SDK's Winsock library would substitute ordinals for named imports.
    imports = (WINDOWS / "provider-imports.txt").read_text("ascii").splitlines()
    names = [name for dll, name in map(str.split, imports) if dll == "WS2_32.dll"]
    (directory / "ws2_32.def").write_text(
        "LIBRARY WS2_32.dll\nEXPORTS\n" + "".join(f"    {name}\n" for name in names), encoding="ascii")
    machine = {"x86_64": "x64", "aarch64": "arm64"}[arch]
    run(linker, "/lib", f"/machine:{machine}", "/def:ws2_32.def", "/out:ws2_32.lib")
    libraries = (WINDOWS / "provider-files.txt").read_text("ascii").splitlines()
    independent = directory / "vectors.c"
    independent.write_text(reference_program(), encoding="ascii")
    for program, path in (("smoke", source), ("vectors", independent)):
        run(compiler, "/nologo", "/c", "/std:c11", "/MT", "/O2", "/Gy", "/Zl", "/W4", "/WX",
            f"/I{SRC}", f"/I{prefix / 'include'}", f"/Fo{program}.obj", path)
        run(linker, "/nodefaultlib", "/subsystem:console", "/opt:ref", "/timestamp:0", "/WX",
            f"/out:{program}.exe", f"{program}.obj", lib / "crypto.obj", "ws2_32.lib",
            *(lib / name for name in libraries if name.endswith(".lib") and name != "libssl.lib"))
        run(directory / (program + ".exe"))
    print("All nine Windows crypto ABI operations passed")


def check_output(binary):
    # RFC 7748 section 6.1, OpenSSL evpkdf_argon2.txt and the scalar-one
    # augmented BLS hash point from tests/host_contracts/contracts.c.
    expected = bytes.fromhex(
        "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
        "03aab965c12001c9d7d0d2de33192c0494b684bb148196d73c1df1acaf6d0c2e"
        "9693ed0b67848864f3b16159c3a29ce4e98601f7137c88aa241ee22483a53a8c"
        "b7b3f94450e0c822bfb2a7a75109c0790e501bd91bf0f9e7582b869bcb1bfb24"
        "025f2391e3dcb15690bcfaa56b657d249202809e4c836fdc445734adf739adac")
    result = subprocess.run([binary], cwd=binary.parent, input=b"", capture_output=True, timeout=30)
    require(result.returncode == 0 and not result.stderr and result.stdout == expected,
            (result.returncode, result.stderr[:200], result.stdout.hex()))
    print("Windows release matched X25519, Argon2id and BLS known answers")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kamotsu", type=Path, required=True)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--architecture", choices=("x86_64", "aarch64"), required=True)
    parser.add_argument("--lld-link", type=Path, default=Path("C:/Program Files/LLVM/bin/lld-link.exe"))
    args = parser.parse_args()
    os.environ["KAMOTSU"] = str(args.kamotsu.resolve())
    prefix = Path(os.environ.get("MAKOTO_WINDOWS_CRYPTO", ""))
    if not prefix.is_absolute():
        parser.error("set MAKOTO_WINDOWS_CRYPTO to the absolute path of the provisioned provider")
    with tempfile.TemporaryDirectory(prefix="makoto crypto ") as tmp:
        directory = Path(tmp)
        binary = build(args.kamotsu.resolve(), directory, args.architecture, "crypto", args.export)
        check_output(binary)
        predicate, order = json.loads(run_checker(
            "windows/provider_cases", ["release", args.architecture], [binary.read_bytes()]))
        print(f"Verified release contains blst scalar check at RVA {predicate:#x} with order at {order:#x}")
        check_abi(directory, args.architecture, prefix, args.lld_link.resolve())
