"""Machine-code check of aes_gcm's secret wiping and of its freedom from secret branches.

Usage (from libraries/aes_gcm): python3.12 -B conformance/check_wipes.py C_FILE ...

Each C file is the bench package's C: `makotoc emit-c [--release] bench`.

1. The anonymous C names are mapped by order: wipe16 is the first private function of
   src/aes_gcm.mkt, and the others follow it in source order. The script stops if the
   parameter counts disagree.
2. From the C: apply_keystream and tag_into wipe their 64-byte keystream block after its
   last use, and open_core wipes the expected tag after the comparison and before it
   branches on the verdict.
3. The C is compiled with the makoto-cgen release flags (recipe.rs: -std=c11 -O3 -fwrapv
   -fno-strict-aliasing -fno-builtin -fno-stack-protector -fno-stack-check -g0) by the
   system clang, for arm64 and x86_64. seal_entry and open_entry must stay out of line,
   call themselves and end in scrub_stack, and scrub_stack must hold a loop of volatile zero
   stores. conformance/stack_scan.py checks what those calls leave in memory.
4. The functions in STRAIGHT compute on secrets without a loop or a caller's index. They
   are made noinline (their callees still inline into them) and compiled again, and may
   hold no conditional branch and no address of static data (literal constants apart), so
   no table. tag_matches, with equal_range inlined, may branch only on lengths and loop
   counters; its branches are listed.
"""
import re
import subprocess
import sys
from pathlib import Path

FLAGS = ["-std=c11", "-O3", "-fwrapv", "-fno-strict-aliasing", "-fno-builtin", "-fno-stack-protector",
         "-fno-stack-check", "-D_FORTIFY_SOURCE=0", "-g0", "-w"]
TARGETS = ["arm64-apple-macos14.0", "x86_64-apple-macos14.0"]
SOURCE = Path(__file__).resolve().parent.parent / "src/aes_gcm.mkt"
STRAIGHT = ["spread", "gather", "transpose", "sub_bytes", "shifted", "mix_columns", "sub_word", "reversed",
            "clmul", "subkey_words", "absorb"]


def functions(src):
    """name -> (signature line, body text) for every static function definition."""
    out = {}
    for m in re.finditer(r"^static ([^\n;]*?\b(mk_fn\d+)\(([^\n]*)\)) \{\n(.*?)^\}\n", src, re.M | re.S):
        out[m.group(2)] = (m.group(1), m.group(4))
    return out


def map_names(fns):
    source = SOURCE.read_text()
    private = re.findall(r"^fn (\w+)\(([^)]*)\)", source, re.M)
    wipe = [n for n, (sig, body) in fns.items() if "mk_os_wipe(" in body]
    if len(wipe) != 1:
        sys.exit(f"mapping changed: zeroize::bytes matched {wipe}")
    first = [int(n[5:]) for n, (sig, body) in fns.items()
             if sig.startswith("mk_unit ") and f"{wipe[0]}(&(mk_slice_uint8_t){{ .data = (*v0).data, .len = UINT64_C(16) }})" in body]
    if private[0][0] != "wipe16" or len(first) != 1:
        sys.exit(f"mapping changed: wipe16 matched {first}")
    names = {"zeroize::bytes": wipe[0]}
    for i, (name, params) in enumerate(private):
        c = f"mk_fn{first[0] + i}"
        count = len([p for p in params.split(",") if p.strip()])
        if c not in fns or len(fns[c][0].split("(", 1)[1].split(",")) != count:
            sys.exit(f"mapping changed: {name} is not {c}")
        names[name] = c
    return names


def source_order(fns, names):
    """Point 2: where the wipes stand in the C. Returns the number of failures."""
    bad = 0

    def expect(ok, text):
        nonlocal bad
        bad += not ok
        print(f"  {'ok  ' if ok else 'FAIL'} {text}")

    for name in ("apply_keystream", "tag_into"):
        body = fns[names[name]][1]
        pad = re.search(r"mk_a64_uint8_t (v\d+);", body).group(1)
        wipes = [m.start() for m in re.finditer(rf"{names['zeroize::bytes']}\([^;]*{pad}\b", body)]
        last = max(m.start() for m in re.finditer(rf"\b{pad}\b", body))
        expect(len(wipes) == 1 and wipes[0] == body.rindex(names["zeroize::bytes"]) and last <= body.index(";", wipes[0]),
               f"{name} wipes {pad} once, after its last use")
    body = fns[names["open_core"]][1]
    order = [body.find(names[n] + "(") for n in ("tag_into", "tag_matches", "wipe16")]
    order += [body.find("if (", order[2]), body.find(names["apply_keystream"] + "(")]
    expect(-1 not in order and order == sorted(order) and "if (" not in body[order[1]:order[2]],
           "open_core: tag, comparison, wipe, verdict, decryption")
    return bad


def noinline(src, fnames):
    for f in fnames:
        src = re.sub(rf"^static (.* {f}\(.*\)) \{{", r"__attribute__((noinline,used)) \1 {", src, flags=re.M)
        src = re.sub(rf"^static (.* {f}\(.*\));", r"\1;", src, flags=re.M)
    return src


def assemble(src, path, target):
    path.write_text(src)
    asm = subprocess.run(["cc", *FLAGS, "-target", target, "-S", "-o", "-", str(path)],
                         check=True, capture_output=True, text=True).stdout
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
# The address of static data other than the compiler's own literal constants, which are
# loaded whole from a fixed place.
STATIC = re.compile(r"^(?!.*\b[lL]CPI)(adrp?\s|.*\(%rip\))")


def machine_code(src, names, work):
    bad = 0

    def expect(ok, text):
        nonlocal bad
        bad += not ok
        print(f"  {'ok  ' if ok else 'FAIL'} {text}")

    for target in TARGETS:
        print(f"== {target}")
        asm = assemble(src, work / "check_wipes.c", target)
        calls = {n: [re.sub(r"^\w+\s+_(\w+).*", r"\1", l) for l in body if re.match(r"^(bl?|callq|jmp)\s+_", l)]
                 for n, body in asm.items()}
        scrub = names["scrub_stack"]
        for entry in ("seal_entry", "open_entry"):
            made = calls.get(names[entry], [])
            expect(names[entry] in made and scrub in made, f"{entry} is out of line, calls itself and scrub_stack")
        zeros = sum(1 for l in asm.get(scrub, []) if ZERO_STORE.match(l))
        expect(zeros > 0 and scrub in calls.get(scrub, []), f"scrub_stack is recursive and has {zeros} volatile zero stores")
        asm = assemble(noinline(src, [names[n] for n in STRAIGHT + ["tag_matches"]]), work / "check_branches.c", target)
        for name in STRAIGHT:
            body = asm.get(names[name], [])
            branches = [l for l in body if BRANCH.match(l)]
            tables = [l for l in body if STATIC.search(l)]
            expect(bool(body) and not branches and not tables,
                   f"{name}: {len(body)} lines, {len(branches)} conditional branches, {len(tables)} static addresses")
        body = asm.get(names["tag_matches"], [])
        print(f"  tag_matches: {len(body)} lines; branches: " + ("; ".join(l for l in body if BRANCH.match(l)) or "none"))
    return bad


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    bad = 0
    for path in (Path(a).resolve() for a in sys.argv[1:]):
        src = path.read_text()
        fns = functions(src)
        names = map_names(fns)
        work = path.parent / "scan"
        work.mkdir(exist_ok=True)
        print(f"== {path.name}")
        bad += source_order(fns, names) + machine_code(src, names, work)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
