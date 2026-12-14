"""Connect checked C shift guards and their callback to the bit-vector proof."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from parallel_dispatch import FORMAL, HERE, changed
from parallel_guards import compiler, grouped_locals


def emit(tool, root, width):
    src = root / "src"
    src.mkdir(parents=True)
    (root / "Kamotsu.toml").write_text(
        '[package]\nname = "probe"\nversion = "0.1.0"\nedition = "2027"\n'
        '\n[toolchain]\nmakoto = "0.1.0"\n'
    )
    (src / "main.mkt").write_text(f"""fn transform(out: &mut [u{width}], input: &[u{width}], first: u32, second: u32)
    requires out.len() == input.len()
    requires first < {width} && second < {width}
{{
    let mut i: usize = 0;
    while i < out.len()
        invariant i <= out.len()
        decreases out.len() - i
    {{
        out[i] = ((input[i] >> first) <<% second) >> first;
        i += 1;
    }}
}}
fn main() {{}}
""")
    return subprocess.check_output([tool, "emit-c"], cwd=root, text=True,
                                   env=dict(os.environ, ELAN_HOME=str(root / "no-elan"),
                                            KAMOTSU_EVIDENCE_CACHE="off"))


def unique_match(pattern, text):
    found = list(re.finditer(pattern, text, re.MULTILINE))
    if len(found) != 1:
        raise ValueError(f"expected one match, found {len(found)} for {pattern}")
    return found[0]


DECIMAL = r"(?:0|[1-9][0-9]*)"
ARG = {"v2": ".first", "v3": ".second"}


def extract(code, width):
    ty = f"uint{width}_t"
    s = f"mk_slice_{ty}"
    name = unique_match(rf"^static inline int (mk_bulk_map{width}_[0-9]+)\(", code)[1]
    fn = unique_match(rf"^static mk_unit (mk_fn[0-9]+)\({s} \*v0, {s} \*v1, uint32_t v2, uint32_t v3\) \{{$", code)
    body = code[fn.end():].split("\n}", 1)[0].splitlines()[1:]
    prefix = [f"    {s} view0 = *v0;", "    v0 = &view0;",
              f"    {s} view1 = *v1;", "    v1 = &view1;"]
    prefix.extend(f"    (void)&v{n};" for n in range(4))
    types = ["uint64_t", "uint64_t", "uint8_t", "uint64_t", "uint64_t",
             ty, ty, ty, ty, "uint64_t", "uint64_t"]
    prefix.extend(grouped_locals(code, 4, types))
    prefix.append("    v4 = UINT64_C(0);")
    if body[:len(prefix)] != prefix or body[len(prefix)+1:len(prefix)+5] != [
            "    for (;;) {", "        v5 = (*v0).len;", "        v6 = ((uint64_t)(v4) < (uint64_t)(v5));",
            "        if (!(v6)) break;"]:
        raise ValueError("unknown caller setup or scalar continuation")
    guard = re.fullmatch(re.escape("    if (v4 < (*v0).len && (*v0).len <= (*v1).len && ")
                         + rf"((?:v[23] < {DECIMAL}U && )*)"
                         + re.escape(f"{name}(((*v0).data + v4), ((*v1).data + v4), (*v0).len - v4, (const uint64_t[]){{")
                         + r"(v[23]), (v[23])" + re.escape("})) v4 = (*v0).len;"), body[len(prefix)])
    if not guard:
        raise ValueError("unknown guard, argument binding or induction update")
    bounds = [f"({ARG[operand]}, {limit})"
              for operand, limit in re.findall(rf"(v[23]) < ({DECIMAL})U && ", guard[1])]
    captures = [ARG[guard[2]], ARG[guard[3]]]

    wrapper = f"""static inline int {name}({ty} *out, const {ty} *in, size_t count, const uint64_t *args) {{
    if (count > SIZE_MAX / sizeof({ty})) return 0;
    uintptr_t d = (uintptr_t)out;
    uintptr_t s0 = (uintptr_t)in;
    if (d != s0 && (d > s0 ? d - s0 : s0 - d) < count * sizeof({ty})) return 0;
    {name}_chunk(out, in, 0, count, args);
    return 1;
}}"""
    unique_match("^" + re.escape(wrapper) + "$", code)
    opening = f"""static void {name}_chunk(void *out, const void *in, size_t first, size_t count, const uint64_t *args) {{
    {ty} *dst = ({ty} *)out + first;
    const {ty} *src0 = (const {ty} *)in + first;
    (void)args;
    const uint64_t a0 = args[0];
    const uint64_t a1 = args[1];
    size_t i = 0;
    for (; i < count; ++i) {{
        uint64_t x0_0 = src0[i + 0];
"""
    pattern = "^" + re.escape(opening)
    operand = "x0_0"
    for n in range(3):
        pattern += (re.escape(f"        uint64_t t{n}_0 = ({ty})({operand} ")
                    + rf"(>>|<<) \(a([01]) & ({DECIMAL})U\)\);\n")
        operand = f"t{n}_0"
    pattern += re.escape(f"        dst[i + 0] = ({ty})t2_0;\n    }}\n}}") + "$"
    steps = iter(unique_match(pattern, code).groups())
    directions = {">>": ".right", "<<": ".left"}
    instructions = [f"⟨{directions[op]}, {captures[int(slot)]}, {mask}⟩"
                    for op, slot, mask in zip(steps, steps, steps, strict=True)]
    return fn[1], f"⟨[{', '.join(bounds)}], [{', '.join(instructions)}]⟩"


def build_c(code, fn, width, root):
    source = root / "shift.c"
    binary = root / "shift"
    source.write_text("#define main generated_main\n" + code + f"""
#undef main
int main(int argc, char **argv) {{
    if (argc != 4) return 2;
    uint{width}_t word = (uint{width}_t)strtoull(argv[1], NULL, 10), result = 0;
    mk_slice_uint{width}_t input = {{&word, 1}}, out = {{&result, 1}};
    {fn}(&out, &input, (uint32_t)strtoul(argv[2], NULL, 10), (uint32_t)strtoul(argv[3], NULL, 10));
    printf("%llu\\n", (unsigned long long)result);
    return 0;
}}
""")
    subprocess.run(["cc", "-std=c11", "-O2", source, "-o", binary], check=True)
    return binary


def sample(binary, width, x, a, b, *, matches):
    result = subprocess.run([binary, str(x), str(a), str(b)], capture_output=True, text=True)
    if a >= width or b >= width:
        agrees = result.returncode == 104
    else:
        expected = (((x >> a) << b) % (1 << width)) >> a
        agrees = result.returncode == 0 and result.stdout.strip() == str(expected)
    if not matches and result.returncode != 0:
        raise ValueError(f"mutant did not complete a defined store: {result}")
    if agrees != matches:
        raise ValueError(f"unexpected compiled C outcome for {(width, x, a, b)}: {result}")


def kernel_check(root, cases):
    units = root / "audit"
    units.mkdir()
    (units / "ParallelShiftGuards.lean").write_bytes((HERE / "ParallelShiftGuards.lean").read_bytes())
    (units / "ShiftCases.lean").write_text("import audit.ParallelShiftGuards\nopen Makoto.ParallelShiftGuard\n"
                                          + "\n".join(cases))
    lean, checker = [subprocess.check_output(["lake", "env", "which", tool], cwd=FORMAL, text=True).strip()
                     for tool in ("lean", "leanchecker")]
    env = dict(os.environ, LEAN_PATH=str(root))
    for unit in ("ParallelShiftGuards", "ShiftCases"):
        source = units / f"{unit}.lean"
        subprocess.run([lean, "-DwarningAsError=true", "-o", source.with_suffix(".olean"), source],
                       cwd=root, env=env, check=True)
        subprocess.run([checker, f"audit.{unit}"], cwd=root, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--makotoc", type=Path)
    tool = compiler(parser.parse_args().makotoc)
    cases = []
    with tempfile.TemporaryDirectory(prefix="makoto-shift-guards-") as directory:
        root = Path(directory)
        for e in (3, 4, 5, 6):
            width = 2**e
            folder = root / str(width)
            code = emit(tool, folder, width)
            fn, plan = extract(code, width)
            cases.append(f"def plan{width} : Plan := {plan}\n"
                         f"theorem agrees{width} (x : BitVec {width}) (a b : BitVec 32) : "
                         f"run plan{width} x a b = source x a b := emitted_agrees _ {e} (by decide) rfl x a b\n")
            binary = build_c(code, fn, width, folder)
            for x, a, b in [(1, 0, 0), (1, 0, width-1), (2**width-1, width-1, 0),
                            (2**width-1, 2, 3), (1, width, 0), (1, 0, width), (1, 0, 2**32-1)]:
                sample(binary, width, x, a, b, matches=True)
            if width == 16:
                for original, replacement in [
                    ("uint16_t v9, v10", "uint8_t v9, v10"),
                    ("v9, v10, v11, v12;", "v9, v10, v10, v12;"),
                    ("v4 = UINT64_C(0);", "v4 = UINT64_C(1);"),
                    ("#define MK_UNUSED_LOCAL __attribute__((unused))", "#define MK_UNUSED_LOCAL static"),
                ]:
                    altered = changed(code, original, replacement)
                    try:
                        extract(altered, width)
                    except ValueError:
                        continue
                    raise ValueError(f"accepted changed caller setup: {replacement}")
                mutants = [
                    ("missingBound", " && v3 < 16U", "", 1, 0, 16),
                    ("swappedArgs", "(const uint64_t[]){v2, v3}", "(const uint64_t[]){v3, v2}", 49, 1, 3),
                    ("wrongMask", "(t0_0 << (a1 & 15U))", "(t0_0 << (a1 & 7U))", 1, 0, 8),
                ]
                for label, before, after, x, a, b in mutants:
                    mutant = changed(code, before, after)
                    fn, altered = extract(mutant, width)
                    cases.append(f"def {label} : Plan := {altered}\n"
                                 f"example : run {label} ({x} : BitVec 16) {a} {b} ≠ "
                                 f"source ({x} : BitVec 16) {a} {b} := by decide +kernel\n")
                    sample(build_c(mutant, fn, width, folder), width, x, a, b, matches=False)
        kernel_check(root, cases)
    print("Shift guards agree at 8, 16, 32 and 64 bits. Rejected four caller changes. "
          "Lean and compiled C distinguished all three shift mutations.")


if __name__ == "__main__":
    main()
