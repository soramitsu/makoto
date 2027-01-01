"""Stage the public typed clients and the timed seed kernel bindings."""
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess

from strict_scalar import TOOLCHAIN, bind, kernel_body

HERE = Path(__file__).resolve().parent
CATALOG = TOOLCHAIN / "norito-pinned"
PINS = {
    "frame.mkt": "6f27af3536607abd8d4e94a00733c84d41563b05515128ec086627554443f87b",
    "payload.mkt": "4571a55c8adae7c20a9d8f1e76736e39afe72a3a3bf21ace2ca66c921ba0f386",
    "text.mkt": "ee1098469d8cffa2541bc93eda3d96d5d95e0962070f06af12a9578bb0017be6",
    "simdutf8.mkt": "28da0123b71845c376fcf6cf5b9a10c12bbcdc783f7c787df129e351cd04aee3",
}


def specialize(local, kernels, validator):
    """Change only benchmark copies of the selected package routines."""
    for name, digest in PINS.items():
        if sha256((local / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"changed {name}, review typed benchmark bindings")
    (local / "typed_kernel.mkt").write_text(kernels)

    path = local / "simdutf8.mkt"
    text = path.read_text()
    start = text.index("pub fn valid_utf8(")
    path.write_text(text[:start] + validator + text[text.index("#[test]", start):])

    path = local / "frame.mkt"
    text = path.read_text()
    for buf in ("out", "input"):
        text = text.replace(f"crc64_xz(&{buf}, start, used)",
                            f"typed_kernel::selected_crc(&{buf}[start..used])")
    path.write_text(text)

    path = local / "text.mkt"
    text = path.read_text().replace("copy(&mut value.bytes, 0, &input, input.len());",
                                    "typed_kernel::copy(&mut value.bytes[0..input.len()], &input);")
    path.write_text(text.replace("copy(&mut out, start, &value.bytes, size);",
                                 "typed_kernel::copy(&mut out[start..start+size], &value.bytes[0..size]);"))

    path = local / "payload.mkt"
    text = path.read_text().replace("copy_bytes(&mut out, start, &bytes);",
                                    "typed_kernel::copy(&mut out[start..start+bytes.len()], &bytes);")
    start = text.index("        let mut pos = child_end;", text.index("pub fn finish_field("))
    stop = text.index("    }\n    let written = write_length", start)
    path.write_text(text[:start] + "        typed_kernel::open_space(&mut out[start..child_end+extra], extra);\n"
                    + text[stop:])


def bind_kernels(program):
    program = bind(program, "selected_crc", r"m_u64 @\(m_slice v_data\)",
                   "    return mk_crc64_xz(v_data.data, v_data.len);")
    program = bind(program, "vector_available", r"m_bool @\(void\)",
                   "    return mk_utf8_vector_available;")
    program = bind(program, "native_utf8", r"m_bool @\(m_slice v_data\)",
                   "    return !v_data.len || mk_utf8_valid(v_data.data, v_data.len);")
    marker = "\n#include <stdint.h>\n"
    if program.count(marker) != 1:
        raise RuntimeError("unexpected seed runtime header")
    headers = '#include <stddef.h>\n#include <string.h>\n#include "utf8.c"\n'
    return program.replace(marker, marker + headers + kernel_body() + "\n")


def generate(tmp, seed, batch, source_check):
    local = tmp / "client"
    local.mkdir()
    name = "typed_batch" if batch else "typed"
    source = (HERE / f"{name}.mkt").read_text()
    # The seed recognizes main directly and rejects a bare fn main();
    # companion declaration. Retain every contract and example.
    spec = (HERE / f"{name}.spec.mkt").read_text().replace("fn main();\n", "")
    kernels, rest = (HERE / "typed_kernel.mkt").read_text().split("// --- simdutf8.mkt ---\n")
    validator, controls = rest.split("// --- typed.mkt ---\n")
    string_test, batch_test = controls.split("// --- typed_batch.mkt ---\n")
    source += "\n" + (batch_test if batch else string_test)
    linked = ["simdutf8"] if batch else ["simdutf8", "sha2"]
    modules = ["encoder", "frame", "payload", "text"]
    if not batch:
        modules.insert(3, "sha256")
    for module in linked + modules:
        package = module if module in linked else "norito"
        for path in (CATALOG / package / "src").glob(f"{module}.*mkt"):
            shutil.copyfile(path, local / path.name)
    if source_check:
        # Compile the client as the root with its contracts and the original
        # packages. These short tests fit the seed's recursive model bound.
        main = "".join(f"mod {m};\n" for m in linked) + source
        modules = linked + modules
    else:
        # The timed driver calls the client as a library. The seed applies
        # ordinary imported-module checks, including inline invariants.
        specialize(local, kernels, validator)
        modules = ["typed_kernel", *linked, *modules, "client"]
        main = "".join(f"mod {m};\n" for m in modules) + "fn main() {}\n"
        body = source[source.index("use payload::Layout;"):].replace("fn main() {}", "")
        (local / "client.mkt").write_text(body)
        (local / "client.spec.mkt").write_text(spec)
    (local / "main.mkt").write_text(main)
    framed = subprocess.check_output(["sh", TOOLCHAIN / "input.sh", local, *modules])
    if source_check:
        framed += b"\n#spec main\n" + spec.encode()
    program = subprocess.check_output([seed], input=framed).decode()
    return program if source_check else bind_kernels(program)
