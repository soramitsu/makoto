"""Bind generated helper bodies to the archived C translation unit.

qualify(old, new) takes the complete archived and fresh C bytes. It checks scratch
ownership, initializers, finalizers and their model hooks. The caller pins
the new model digest. This is a syntactic comparison of selected definitions
in Sail's emitted dialect. Callee behavior, runtime and C semantics remain
separate obligations. The changed Hint_Branch and translation wrappers are
deliberately handled by the corresponding semantic projections.
"""
from collections import Counter
from hashlib import sha256
import re

if __package__:
    from . import regenerated_census as census
else:
    import regenerated_census as census

check = census.check
OLD = "d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa"
NAMES = tuple("z"+name for name in (
    *census.pin.BASE_HELPERS, "Extend", "IsZero", "integer_subrange",
    "Zeros", "Align_bits", "Align_int", "Slice_int", "__id",
    "Vpart_set", "get_R", "set_R", "read_gpr", "write_gpr",
    "BranchTo", "BranchNotTaken", "AArch64_BranchAddr", "AddrTop",
    "UsingAArch32", "HaveBRBExt", "HaveStatisticalProfiling",
    "BRBEBranch", "SPEBranch", "SPEBranch__1", "BranchRecordAllowed",
    "StatisticalProfilingEnabled", "StatisticalProfilingEnabled__1", "IsFeatureImplemented"))
PROTOTYPE = re.compile(rb"\n(?:(?:enum|struct) )?\w+ (z\w+)\([^;\n]*\);\n")
SLOT = re.compile(rb"zghz3\d+")
STATIC = re.compile(rb"((?:struct )?\w+) (zghz3\d+);\n")
MANAGED = {b"sail_int", b"lbits", b"zFaultRecord", b"zAddressDescriptor"}
LABEL = re.compile(census.LABEL+rb"\d+")
LOCAL = {b"unit", b"bool", b"sbits", b"fbits", b"uint64_t", b"int64_t"}
SITE = re.compile(rb'(sail_assert\(\w+, "src/v8_base.sail:)(\d+)(\.\d+-)\2(\.\d+"\);)')
TUPLE = b"ztuple_z8z5bvzCz0z5bv4z9"
VECTOR = b"zz5vecz8z5bvz9"
PREAMBLE = (b'#include "sail.h"\n#include "rts.h"\n#include "elf.h"\n'
            b'#ifdef __cplusplus\nextern "C" {\n#endif\n')
CONFIGURED = PREAMBLE.replace(b'#include "rts.h"', b'#include "sail_config.h"\n#include "rts.h"')
FOOTER = b'\n#ifdef __cplusplus\n}\n#endif\n'


def digest(data):
    return sha256(data).hexdigest()


def relocate(m):
    # All 55 sites are on unchanged source lines in the two pinned v8_base
    # files. The insertions before these regions add 15, 40 and 39 lines.
    line = int(m[2])
    if 4014 <= line <= 22720:
        delta = 15
    elif 27937 <= line <= 28279:
        delta = 40
    else:
        check(line in (35743, 35783), "unmapped source location")
        delta = 39
    updated = str(line+delta).encode()
    return m[1]+updated+m[3]+updated+m[4]


def verify_source_locations(archive, old_base, new_base):
    """Check the independently pinned source lines underlying relocate()."""
    check(digest(archive) == OLD, "different archived C model")
    for rev, raw in (("old", old_base), ("new", new_base)):
        check(digest(raw) == census.branch_project.PINS[rev][0], "wrong "+rev+" base source")
    left, right = old_base.splitlines(), new_base.splitlines()
    idx = census.index(archive)
    counts = Counter()
    for name in NAMES:
        for site in SITE.finditer(archive[idx[name]]):
            i = int(site[2])
            j = int(SITE.fullmatch(relocate(site))[2])
            check(left[i-1] == right[j-1], "changed assertion source in "+name)
            counts[j-i] += 1
    check(counts == {15: 28, 40: 25, 39: 2}, "different diagnostic sites")
    return dict(counts)


def bindings(raw):
    """Check every generated identifier in the archived body before renaming.

    Local and label names must have exactly one declaration and all uses
    must lie in its lexical block. File-scope cells are checked separately.
    """
    ts = list(census.lex(raw))
    start = ts.index(b"{")
    scopes, bound, labels, definitions = [set()], set(), set(), set()
    declaring = False
    for i, t in enumerate(ts):
        if t == b"{":
            scopes.append(set())
        elif t == b"}":
            scopes.pop()
            check(len(scopes) >= 2 or i == len(ts)-1, "unexpected end of body")
        elif t == b"__label__":
            declaring = True
        elif t == b";":
            declaring = False
        if not census.NAME.fullmatch(t):
            continue
        prev, post = ts[i-1], ts[i+1]
        check(prev not in (b".", b"->") and post != b"(", "generated field or callee")
        if SLOT.fullmatch(t):
            continue
        if LABEL.fullmatch(t):
            declaration = declaring
            if declaration:
                labels.add(t)
            elif post == b":":
                check(t not in definitions, "repeated generated label")
                definitions.add(t)
            else:
                check(prev == b"goto", "unknown label reference")
        elif i < start:
            declaration = (post in (b",", b")") and
                           (prev == b"unit" or prev == b"*" and
                            (ts[i-2] in (b"lbits", b"sail_int") or ts[i-3] == b"struct")))
        else:
            declaration = post in (b";", b"=") and (prev in LOCAL or ts[i-2] in (b"enum", b"struct"))
        if declaration:
            check(t not in bound, "shadowed generated name")
            bound.add(t)
            scopes[-1].add(t)
        check(any(t in s for s in scopes), "out-of-scope name "+repr(t))
    check(len(scopes) == 1 and labels == definitions, "unbalanced block or label set")


def rename(raw, mapping):
    # Retain every byte of the original, including comments and separators.
    return census.LEXEME.sub(lambda m: mapping.get(m[0], m[0]), raw)


# Old labels of the final failure continuations removed by Sail 0.19.
# The full old translation unit is pinned. None of these calls can
# be reached by a label reference or fall-through after the checks below.
OMITTED = {
    "zAlignmentEnforced": (6762,), "zDecodeRegExtend": (16622,),
    "zConditionHolds": (5347,), "zread_gpr": (920,), "zwrite_gpr": (990,),
    "zBRBEBranch": (3468,), "zSPEBranch__1": (3618, 3628, 3623),
    "zBranchRecordAllowed": (2914,), "zStatisticalProfilingEnabled__1": (3602,),
    "zProfilingBufferEnabled": (3582,),
    "zExtendReg": (16652,),
}
ELSE_IF = {"zMem_read__2", "zMem_set__2", "zAArch64_MemSingle_read__1", "zAArch64_MemSingle_set__1"}
EXTENSIONS = tuple(b"zExtendType_"+k for k in b"SXTB SXTH SXTW SXTX UXTB UXTH UXTW UXTX".split())


def tokens(raw):
    return b" ".join(census.lex(raw))


def elide_else(block):
    """Only 'else { if (zaligned) {...} else {...} }' loses braces.
    The inner conditional is complete and neither arm loses a scope.
    """
    start, = [i+1 for i in range(len(block)-6)
              if block[i:i+7] == b"else { if ( zaligned ) {".split()]

    def past_arm(at):
        check(block[at] == b"{", "missing conditional arm")
        depth = 1
        while depth:
            at += 1
            depth += (block[at] == b"{")-(block[at] == b"}")
        return at+1

    middle = past_arm(start+5)
    check(block[middle] == b"else", "incomplete conditional")
    end = past_arm(middle+1)
    check(block[end] == b"}", "changed conditional scope")
    del block[end]
    del block[start]


def exhaustive(raw):
    """UXTX is the only remaining input after the first seven tests.
    This comparison is conditional on a declared zExtendType value.
    """
    cases = re.findall(rb"if \( \( (zExtendType_\w+) != zexttype \) \) goto (case_\d+) ;", raw)
    check(tuple(tag for tag, _ in cases) == EXTENSIONS and raw.count(b"zexttype") == 9,
          "changed extension coverage")
    cursor = 0
    for tag, case in cases:
        start = b"if ( ( "+tag+b" != zexttype ) ) goto "+case+b" ;"
        if cursor:
            check(raw[cursor:].startswith(b" { "+start), "changed extension dispatch")
        arm = raw.index(start, cursor)+len(start)
        stop = b" goto finish_match_16644 ; } "+case+b" : ;"
        cursor = raw.index(stop, arm)+len(stop)
        check(raw.count(b"goto "+case+b" ;") == 1, "extra extension jump")
    check(cases[-1][1] == b"case_16652", "wrong final extension test")
    return raw.replace(start+b" ", b"")


def omit_failure(raw, name, number):
    label = b"case_"+str(number).encode()
    prefix = label+b" : ; "
    call = b'sail_match_failure ( "'+name[1:].encode()+b'" ) ; '
    check(raw.count(prefix+call) == 1 and raw.count(b"goto "+label+b" ;") == 0,
          "reachable failure label")
    before, after = raw.split(prefix+call)
    finish = after.split(b" ", 1)[0]
    check(re.fullmatch(rb"finish_match_\d+", finish) and after.startswith(finish+b" : ;"),
          "missing match exit")
    # An unconditional goto in the final case bypasses the failure
    # label. Two helpers return through a local cleanup block instead.
    if number in (16622, 2914):
        end = re.search(rb"; goto (cleanup_\d+) ; goto "+finish+
                        rb" ; goto (end_cleanup_\d+) ; \1 : ; goto end_function_\d+ ; \2 : ; } $", before)
        check(end and raw.count(b"goto "+end[2]+b" ;") == 1, "reachable cleanup tail")
    else:
        check(before.endswith(b"; goto "+finish+b" ; } "), "failure fall-through")
    return before+prefix+after


def adjusted_body(name, left, right):
    raw = left if left == right else SITE.sub(relocate, left)
    if name in ELSE_IF and raw.count(b"{") != right.count(b"{"):
        block = list(census.lex(raw))
        elide_else(block)
        raw = b" ".join(block)
    if name in OMITTED and raw.count(b"sail_match_failure") != right.count(b"sail_match_failure"):
        raw = tokens(raw)
        if name == "zExtendReg":
            raw = exhaustive(raw)
        for number in OMITTED[name]:
            raw = omit_failure(raw, name, number)
    return raw


def correspond(name, left, right):
    """Compare bodies only. Use qualify for the required file-scope checks."""
    check(name in NAMES, "unselected helper")
    bindings(left)
    adjusted = adjusted_body(name, left, right)
    mapping = census.correspond(adjusted, right)
    bindings(right)
    check(tokens(rename(adjusted, mapping)) == tokens(right), "different renamed body "+name)
    return mapping


def region(code, span, name, cells):
    """Read the entire contiguous declaration, startup, body and finish."""
    if not cells:
        return code[span]
    start = b"void startup_"+name+b"(void)\n{"
    begin = code.rindex(b"\n\n"+start, 0, span.start)
    first = code.rindex(b"\n\n", 0, begin)+2
    decl = code[first:begin+1]
    rows = STATIC.findall(decl)
    check(b"".join(k+b" "+v+b";\n" for k, v in rows) == decl and
          len(rows) == len(cells) and {v for _, v in rows} == cells,
          "unbound or aliased static in "+name.decode())
    managed = [(k.split()[-1], v) for k, v in rows if k.split()[-1] in MANAGED]
    finish = b"void finish_"+name+b"(void)\n{"
    stop = code.index(b"\n}", span.stop)+2
    # MemSingle_read__1 has two tuple definitions between startup and the
    # body. Keep these bytes in the region for the lockstep comparison.
    startup_end = code.index(b"\n}", begin, span.start)+2
    for raw, header, macro, order in (
        (code[begin:startup_end], start, b"CREATE", managed),
        (code[span.stop:stop], finish, b"KILL", reversed(managed))):
        calls = b" ".join(macro+b"("+k+b")(&"+v+b");" for k, v in order)
        check(raw.split() == (header+b" "+calls+b" }").split(), "wrong lifetime for "+name.decode())
    return code[first:stop]


def hooks(code, active):
    """Require unconditional direct calls and count all references globally."""
    for function, prefix in ((b"init", b"startup_"), (b"fini", b"finish_")):
        header = b"\nvoid model_"+function+b"(void)\n{\n"
        check(code.count(header) == 1, "ambiguous model lifetime")
        begin = code.index(header)+len(header)
        body = code[begin:code.index(b"\n}", begin)]
        first = body.index(b"  "+prefix)
        lead = body[:first]
        if function == b"init":
            check(lead == b"""  setup_rts();
  current_exception = sail_new(struct zexception);
  CREATE(zexception)(current_exception);
  throw_location = sail_new(sail_string);
  CREATE(sail_string)(throw_location);
""", "unexpected init prefix")
        else:
            check(all(re.fullmatch(rb"  (?:kill_letbind_\d+\(\)|KILL\(\w+\)\(&\w+\));", line)
                      for line in lead.splitlines()), "unexpected fini prefix")
        end = body.index(b"\n", body.rindex(b"  "+prefix))
        calls = body[first:end].splitlines()
        check(all(re.fullmatch(b"  "+prefix+rb"z\w+\(\);", line) for line in calls),
              "indirect or conditional model hook")
        seen = [line[2+len(prefix):-3] for line in calls]
        check(Counter(x for x in seen if x in active) == Counter(active), "wrong model hook count")
        let = b"create_" if function == b"init" else b"kill_"
        check(body.count(b"\n  "+let+b"letbind_72();\n") == 1, "missing MAX_VL hook")


def layouts(code):
    """Include vector operations, GPR declarations and the complete carry tuple."""
    def single(marker):
        begin = code.index(marker)
        check(code.find(marker, begin+1) < 0, "ambiguous layout "+repr(marker))
        return begin

    carry = single(b"\nstruct "+TUPLE+b" {")
    vector = single(b"\nstruct "+VECTOR+b" {")
    access = single(b"\nstatic void vector_access_"+VECTOR+b"(")
    update = single(b"\nstatic void vector_update_"+VECTOR+b"(")
    scalar = single(b"\n// register R0\n")
    bank = single(b"\n"+VECTOR+b" z_Z;\n")
    limit = single(b"\nint64_t zMAX_VL;\n")
    end = single(b"\nstatic void kill_letbind_72(void) {")
    check(vector < access < update and limit < end, "misordered layout")
    raw = code[limit:code.index(b"\n}", end)+2]
    check(re.fullmatch(rb"int64_t zMAX_VL; static void create_letbind_72\(void\) \{ "
                       rb"int64_t (zgsz3\d+); \1 = INT64_C\(2048\); zMAX_VL = \1; "
                       rb"let_end_\d+: ; \} static void kill_letbind_72\(void\) \{ \}",
                       b" ".join(raw.split())), "changed MAX_VL initialization")
    # As in register_body_sources, select the type and the operations used
    # by the checked bank. Sail 0.19 also emits a separate vector_init.
    return dict(carry=digest(tokens(code[carry:code.index(b"\nvoid zAddWithCarry(", carry)])),
                vector=digest(code[vector:code.index(b"\nstatic void CREATE("+VECTOR+b")", vector)]),
                indexing=digest(tokens(code[access:code.index(b"\n}", update)+2])),
                gpr=digest(code[scalar:code.index(b"\nuint64_t zread_gpr(int64_t);", scalar)]),
                bank=digest(code[bank:code.index(b"\n", bank+1)]),
                max_vl=digest(raw))


def parts(code):
    # Sail 0.19 adds the configuration header to the archived preamble.
    head = CONFIGURED if code.startswith(CONFIGURED) else PREAMBLE
    check(code.startswith(head) and code.endswith(FOOTER) and
          code.count(b"#") == head.count(b"#")+FOOTER.count(b"#") and
          b"\\\n" not in code and b"??" not in code and b"\r" not in code,
          "unsupported preprocessing")
    index = census.index(code)
    prototypes = {}
    for m in PROTOTYPE.finditer(code):
        key = m[1].decode()
        if key in NAMES:
            check(key not in prototypes and m.start() < index[key].start, "ambiguous prototype "+key)
            prototypes[key] = m[0].strip()
    check(prototypes.keys() == set(NAMES), "missing prototype")
    active, expected, rows = set(), Counter(), {}
    for key in NAMES:
        span = index[key]
        name = key.encode()
        body = code[span]
        cells = {s for s in census.lex(body) if SLOT.fullmatch(s)}
        full = region(code, span, name, cells)
        check(cells.isdisjoint(expected), "scratch shared across helpers")
        expected.update(SLOT.findall(full))
        if cells:
            active.add(name)
        for prefix in (b"startup_", b"finish_"):
            expected[prefix+name] = 2 if cells else 0
        rows[key] = (prototypes[key], body, full, len(cells))
    hooks(code, active)
    expected.update({b"create_letbind_72": 2, b"kill_letbind_72": 2})
    refs = re.finditer(rb"zghz3\d+|startup_z\w+|finish_z\w+|(?:create|kill)_letbind_\d+", code)
    actual = Counter(m[0] for m in refs if m[0] in expected)
    check(actual == +expected, "nonlocal scratch use or extra lifetime reference")
    return rows


def qualify(old, new):
    """Return a JSON-ready ledger. Raise ValueError on an unbound helper."""
    check(digest(old) == OLD, "different archived C model")
    same = old == new
    before = parts(old)
    current = before if same else parts(new)
    prior = layouts(old)
    fresh = prior if same else layouts(new)
    check(all(prior[k] == fresh[k] for k in ("carry", "vector", "indexing", "gpr", "bank")),
          "changed tuple or register layout")
    enum = b"\nenum zExtendType { "+b", ".join(EXTENSIONS)+b" };\n"
    check(old.count(enum) == new.count(enum) == 1, "changed extension tags")
    definitions = {}
    for name, (proto, left, full, count) in before.items():
        prototype, right, region_bytes, n = current[name]
        try:
            check(proto == prototype and n == count, "different prototype or cell count")
            mapping = correspond(name, left, right)
            adjusted, sites = (full, 0) if same else SITE.subn(relocate, full)
            core = left if same else SITE.sub(relocate, left)
            check(adjusted.count(core) == 1, "ambiguous helper in region")
            expected = adjusted.replace(core, adjusted_body(name, left, right))
            check(tokens(rename(expected, mapping)) == tokens(region_bytes), "changed scratch or hooks")
        except ValueError as exc:
            raise ValueError(name+": "+str(exc)) from exc
        definitions[name] = dict(archive=digest(left), current=digest(right),
                                 old_region=digest(full), new_region=digest(region_bytes),
                                 prototype=digest(proto), renumbered=len(mapping),
                                 match_exits=left.count(b"sail_match_failure")-right.count(b"sail_match_failure"),
                                 else_if=(name in ELSE_IF and left.count(b"{") != right.count(b"{")),
                                 static_cells=count, relocated_assertions=sites)
    return dict(archive=OLD, current=digest(new), definitions=definitions, layouts=[prior, fresh],
                totals={k: sum(row[k] for row in definitions.values())
                        for k in ("static_cells", "renumbered", "relocated_assertions")})


def controls(archive):
    """Exercise the same readers on renamed helper regions and changed inputs."""
    check(digest(archive) == OLD, "wrong control input")
    original = parts(archive)
    changed = bytearray(CONFIGURED)
    stop = len(PREAMBLE)
    for start, raw in sorted((archive.index(row[2]), row[2]) for row in original.values()):
        check(start >= stop, "overlapping helper controls")
        changed.extend(archive[stop:start])
        mapping = {s: m[1]+str(int(m[2])+10000000).encode() for s in census.lex(raw)
                   if (m := census.NAME.fullmatch(s))}
        changed.extend(rename(SITE.sub(relocate, raw), mapping))
        stop = start+len(raw)
    changed.extend(archive[stop:])
    counts = qualify(archive, bytes(changed))["totals"]
    del changed
    check(counts == dict(static_cells=932, renumbered=2694, relocated_assertions=55),
          "wrong positive control coverage")
    rejected = []

    def reject(label, why, fn, *args):
        try:
            fn(*args)
        except ValueError as exc:
            check(why in str(exc), f"wrong rejection for {label} ({exc})")
            rejected.append(label)
            return
        raise ValueError("accepted "+label)

    for label, name, before, after in (
        ("capture", "zConditionHolds", b"zgaz33221", b"zgaz33220"),
        ("width", "zConditionHolds", b"uint64_t zgaz33220;", b"bool zgaz33220;"),
        ("predicate", "zConditionHolds", b"zPSTATE.zZ", b"zPSTATE.zN"),
        ("call", "zAddWithCarry", b"zIsZero(", b"zIsOnes("),
        ("line", "zSPEBranch__1", b":6728.", b":6729."),
        ("jump", "zX_read", b"goto cleanup_11208;", b"goto end_cleanup_11207;")):
        left = original[name][1]
        right = SITE.sub(relocate, left)
        check(before in right, "missing control "+label)
        why = {"capture": "captured name", "jump": "different generated name family"}
        reject(label, why.get(label, "different tokens"), correspond, name, left, right.replace(before, after))
    reject("scope", "out-of-scope", bindings, b"unit zf(void) { { bool zgaz31; } return zgaz31; }")
    reject("generated call", "generated field or callee", bindings, b"unit zf(void) { return zgaz31(); }")
    reject("hook", "indirect or conditional model hook", parts,
           archive.replace(b"  startup_zIsZero();", b"  startup_zIsZero();\n   startup_zIsZero ();", 1))
    reject("shutdown", "wrong lifetime for zIsZero", parts, archive.replace(b"KILL(lbits)(&zghz3152);", b"", 1))
    foreign = b"\nvoid extra(void) { KILL(lbits)(&zghz3152); }\n"
    reject("nonlocal", "nonlocal scratch use", parts, archive.replace(FOOTER, foreign+FOOTER, 1))
    sample = tokens(original["zSPEBranch__1"][1])
    reject("reachable label", "reachable failure label", omit_failure,
           sample.replace(b"goto finish_match_3615", b"goto case_3618", 1), "zSPEBranch__1", 3618)
    tail = b"goto finish_match_3615 ; } case_3618"
    check(sample.count(tail) == 1, "missing failure-tail control")
    reject("fall-through", "failure fall-through", omit_failure,
           sample.replace(tail, b"} case_3618"), "zSPEBranch__1", 3618)
    reject("extension coverage", "changed extension coverage", exhaustive,
           tokens(original["zExtendReg"][1]).replace(EXTENSIONS[1], EXTENSIONS[0]))
    reject("conditional scope", "changed conditional scope", elide_else,
           b"else { if ( zaligned ) { x ; } else { y ; } side_effect ( ) ; }".split())
    return dict(synthetic=counts, rejected=rejected)


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("archive", "old-base", "new-base"):
        parser.add_argument("--"+field, type=Path, required=True)
    parser.add_argument("--model", type=Path)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    read = census.pin.read
    old = read(args.archive, 256 << 20, OLD)
    locations = verify_source_locations(old, read(args.old_base, 2 << 20), read(args.new_base, 2 << 20))
    result = qualify(old, read(args.model, 256 << 20) if args.model else old)
    result["location_offsets"] = locations
    if args.controls:
        result["controls"] = controls(old)
    print(json.dumps(result, indent=2, sort_keys=True))
