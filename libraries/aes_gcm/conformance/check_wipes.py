"""Machine-code check of aes_gcm's secret wiping and constant-time tag comparison.

Usage (from libraries/aes_gcm): python3.12 -B conformance/check_wipes.py

1. Release C of the bench package (it calls seal_into and open_into), from the frozen
   `makotoc emit-c --release`, into target/asm/.
2. The anonymous C names are mapped by content and signature: zeroize::bytes is the only
   function that calls mk_os_wipe, wipe16 calls it with length 16, and apply_keystream,
   tag_into, seal_core, open_core, tag_matches and subtle::equal_range have unique
   signatures. The script stops if a mapping is not unique.
3. For each mapped function it prints, from the C, which locals are wiped and the call
   that precedes each wipe.
4. Those functions are made noinline (their callees still inline into them) and the C is
   compiled with the makoto-cgen release flags (recipe.rs: -std=c11 -O3 -fwrapv
   -fno-strict-aliasing -fno-builtin -fno-stack-protector -fno-stack-check -g0) by the
   system clang, for arm64 and x86_64. Per function it counts single-byte zero stores
   (arm64 `strb wzr`, x86_64 `movb $0`), which is what a volatile byte wipe compiles to,
   and lists every conditional branch of tag_matches and subtle::equal_range.
5. The unmodified C is compiled too, and the zero byte stores of every function left
   out of line are counted, to show that the wipes survive normal inlining.

Expected: 16 zero byte stores per wipe16 call in each function (apply_keystream 16,
tag_into 32, seal_core 32, open_core 32, at least 112 in the unmodified build), and in
tag_matches/equal_range no conditional branch on a tag byte (only the range checks).
"""
import re
import subprocess
import sys
from pathlib import Path

PKG = Path(__file__).resolve().parent.parent
OUT = PKG / "target/asm"
MAKOTOC = "/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/makotoc"
FLAGS = ["-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin", "-fno-stack-protector",
         "-fno-stack-check", "-D_FORTIFY_SOURCE=0", "-g0", "-w"]
TARGETS = ["arm64-apple-macos14.0", "x86_64-apple-macos14.0"]


def emit():
    OUT.mkdir(parents=True, exist_ok=True)
    env = dict(__import__("os").environ, XDG_CACHE_HOME=str(PKG / "target/xdg-cache"))
    c = subprocess.run([MAKOTOC, "emit-c", "--release", str(PKG / "bench")], capture_output=True, text=True, env=env)
    if c.returncode != 0:
        sys.exit("emit-c failed:\n" + c.stderr)
    (OUT / "bench_release.c").write_text(c.stdout)
    return c.stdout


def functions(src):
    """name -> (signature line, body text) for every static function definition."""
    out = {}
    for m in re.finditer(r"^static ([^\n;]*?\b(mk_fn\d+)\(([^\n]*)\)) \{\n(.*?)^\}\n", src, re.M | re.S):
        out[m.group(2)] = (m.group(1), m.group(4))
    return out


def unique(fns, pred, what):
    hits = [n for n, (sig, body) in fns.items() if pred(sig, body)]
    if len(hits) != 1:
        sys.exit(f"mapping changed: {what} matched {hits}")
    return hits[0]


def map_names(src):
    fns = functions(src)
    s = r"mk_s\d+"
    sl = r"mk_slice_uint8_t \*v\d"
    names = {}
    names["zeroize::bytes"] = unique(fns, lambda sig, b: "mk_os_wipe(" in b, "zeroize::bytes")
    z = names["zeroize::bytes"]
    names["wipe16"] = unique(fns, lambda sig, b: re.search(rf"{z}\(&\(mk_slice_uint8_t\){{ \.data = \(\*v0\)\.data, \.len = UINT64_C\(16\) }}\)", b) is not None
                             and sig.startswith("mk_unit "), "wipe16")
    patterns = {
        "apply_keystream": rf"^mk_unit mk_fn\d+\({s} \*v0, mk_a16_uint8_t \*v1, {sl}, uint64_t v3, uint64_t v4, {sl}, uint64_t v6\)$",
        "tag_into": rf"^mk_unit mk_fn\d+\({s} \*v0, mk_a16_uint8_t \*v1, mk_a16_uint8_t \*v2, {sl}, {sl}, uint64_t v5, uint64_t v6, mk_a16_uint8_t \*restrict v7\)$",
        "seal_core": rf"^mk_unit mk_fn\d+\({sl}, {sl}, {sl}, {sl}, {sl}, uint64_t v5\)$",
        "open_core": rf"^uint8_t mk_fn\d+\({sl}, {sl}, {sl}, {sl}, {sl}, uint64_t v5\)$",
        "tag_matches": r"^uint8_t mk_fn\d+\(mk_a16_uint8_t \*v0, mk_slice_uint8_t \*v1, uint64_t v2\)$",
        "subtle::equal_range": rf"^{s} mk_fn\d+\({sl}, uint64_t v1, {sl}, uint64_t v3, uint64_t v4\)$",
    }
    for name, pat in patterns.items():
        names[name] = unique(fns, lambda sig, b, pat=pat: re.match(pat, sig) is not None, name)
    return fns, names


def wipe_sites(fns, names):
    w = names["wipe16"]
    label = {v: k for k, v in names.items()}
    for name in ("apply_keystream", "tag_into", "seal_core", "open_core"):
        sig, body = fns[names[name]]
        lines = body.splitlines()
        sites = []
        for i, line in enumerate(lines):
            m = re.search(rf"\b{w}\(&\((v\d+)\)\)", line)
            if m:
                prev = next((re.search(r"(mk_fn\d+)\(", l).group(1) for l in reversed(lines[:i])
                             if re.search(r"(mk_fn\d+)\(", l) and w not in l), "-")
                sites.append(f"{m.group(1)} after {label.get(prev, prev)}")
        print(f"  C {name} ({names[name]}): wipe16 on " + ("; ".join(sites) if sites else "nothing"))


def noinline(src, fnames):
    for f in fnames:
        src = re.sub(rf"^static (.* {f}\(.*\)) \{{", r"__attribute__((noinline,used)) \1 {", src, flags=re.M)
        src = re.sub(rf"^static (.* {f}\(.*\));", r"\1;", src, flags=re.M)
    return src


def compile_s(c_path, target):
    s_path = c_path.with_name(c_path.stem + "_" + target.split("-")[0] + ".s")
    subprocess.run(["cc", *FLAGS, "-target", target, "-S", "-o", str(s_path), str(c_path)], check=True)
    return s_path.read_text()


def asm_functions(asm):
    out, cur = {}, None
    for line in asm.splitlines():
        m = re.match(r"^_(\w+):", line)
        if m:
            cur = m.group(1)
            out[cur] = []
        elif cur:
            out[cur].append(line.strip())
            if ".cfi_endproc" in line:
                cur = None
    return out


ZERO_STORE = re.compile(r"^(stu?rb\s+wzr,|movb\s+\$0,)")
BRANCH = re.compile(r"^(b\.\w+|cbn?z|tbn?z|j(?!mp)\w+)\s")
SLOT = re.compile(r"\[(x29|sp|x\d+), #(-?\d+)\]|(-?\d+)\((%rbp|%rsp|%r\w+)\)")


def wiped_ranges(body):
    """Contiguous runs of zero byte stores, as (base, first offset, last offset), plus
    the instructions that take the address of each run's first byte."""
    slots = []
    for l in body:
        if ZERO_STORE.match(l):
            m = SLOT.search(l)
            if m:
                base, off = (m.group(1), int(m.group(2))) if m.group(1) else (m.group(4), int(m.group(3)))
                slots.append((base, off))
    runs = []
    for base, off in sorted(set(slots)):
        if runs and runs[-1][0] == base and runs[-1][2] == off - 1:
            runs[-1][2] = off
        else:
            runs.append([base, off, off])
    out = []
    for base, lo, hi in runs:
        if base == "x29":
            pat = re.compile(rf"^(sub\s+x\d+, x29, #{-lo}|stur?\s+q\d+, \[x29, #{lo}\]|stp\s+x\d+, x\d+, \[x29, #{lo}\])\b")
        elif base == "sp":
            pat = re.compile(rf"^(add\s+x\d+, sp, #{lo}|str\s+q\d+, \[sp, #{lo}\]|stp\s+x\d+, x\d+, \[sp, #{lo}\])\b")
        elif base == "%rbp":
            pat = re.compile(rf"^(leaq\s+{lo}\(%rbp\)|movaps\s+%xmm\d+, {lo}\(%rbp\)|movups\s+%xmm\d+, {lo}\(%rbp\))")
        elif base == "%rsp":
            pat = re.compile(rf"^(leaq\s+{lo}\(%rsp\)|movaps\s+%xmm\d+, {lo}\(%rsp\)|movups\s+%xmm\d+, {lo}\(%rsp\))")
        else:
            pat = None
        refs = [l for l in body if pat and pat.match(l)]
        out.append(f"{base}{lo:+d}..{hi:+d} ({hi - lo + 1} bytes; address taken or filled by: "
                   + ("; ".join(refs) if refs else "none found") + ")")
    return out


def main():
    src = emit()
    fns, names = map_names(src)
    print("mapping: " + ", ".join(f"{k}={v}" for k, v in names.items()))
    wipe_sites(fns, names)
    checked = ["apply_keystream", "tag_into", "seal_core", "open_core", "tag_matches", "subtle::equal_range"]
    expected = {"apply_keystream": 16, "tag_into": 32, "seal_core": 32, "open_core": 32}
    probe = OUT / "bench_noinline.c"
    probe.write_text(noinline(src, [names[n] for n in checked]))
    plain = OUT / "bench_plain.c"
    plain.write_text(src)
    failures = 0
    for target in TARGETS:
        asm = asm_functions(compile_s(probe, target))
        print(f"== {target}, checked functions out of line")
        for name in checked:
            body = asm.get(names[name], [])
            zeros = sum(1 for l in body if ZERO_STORE.match(l))
            branches = [l for l in body if BRANCH.match(l)]
            want = expected.get(name)
            verdict = "" if want is None else ("  ok" if zeros == want else f"  EXPECTED {want}")
            if want is not None and zeros != want:
                failures += 1
            print(f"  {name}: {len(body)} lines, {zeros} zero byte stores, {len(branches)} conditional branches{verdict}")
            for r in wiped_ranges(body):
                print(f"      wiped {r}")
            if name in ("tag_matches", "subtle::equal_range"):
                for l in branches:
                    print(f"      {l}")
        asm = asm_functions(compile_s(plain, target))
        total = 0
        per = []
        for fname, body in asm.items():
            zeros = sum(1 for l in body if ZERO_STORE.match(l))
            if zeros:
                per.append(f"{fname} {zeros}")
                total += zeros
        print(f"== {target}, unmodified C: {total} zero byte stores ({', '.join(per)})")
        if total < 112:
            failures += 1
            print("  EXPECTED at least 112 (7 wipe16 calls of 16 bytes)")
        # Each call of tag_into in the unmodified build, up to the next call: in the
        # inlined open path this is the wipe of H, the tag comparison, the wipe of the
        # expected tag and the verdict branch.
        call = re.compile(rf"^(bl|callq)\s+_{names['tag_into']}$")
        for fname, body in asm.items():
            for i, l in enumerate(body):
                if not call.match(l):
                    continue
                window = []
                for m in body[i + 1:]:
                    if re.match(r"^(bl|callq)\s", m):
                        window.append(m)
                        break
                    window.append(m)
                zeros = sum(1 for m in window if ZERO_STORE.match(m))
                rest = [m for m in window if not ZERO_STORE.match(m)]
                print(f"  after tag_into in {fname}: {zeros} zero byte stores; other instructions: " + "; ".join(rest))
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
