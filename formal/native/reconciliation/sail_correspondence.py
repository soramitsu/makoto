#!/usr/bin/env python3
"""Check ordinary Sail/C decoder arguments and retail branch effects.

Extract two independent ordered tables. Only data from the pinned files
enters Lean. Run after a fresh step replay in the same qualification.
"""
from collections import Counter
from hashlib import sha256
import json
import re
from pathlib import Path

if __package__:
    from . import hidden_dispatch, isa_crosscheck as cross, vector_hidden
    from .path_evidence import check, read_regular
else:
    import hidden_dispatch
    import isa_crosscheck as cross
    import vector_hidden
    from path_evidence import check, read_regular

HERE = Path(__file__).resolve().parent
SAIL_SHA256 = cross.SAIL_SHA256
GROUPS = {"Reserved": 1, "DataProcImm": 23, "BranchExcSys": 69, "LoadStore": 295,
          "DataProcReg": 73, "DataProcFPSIMD": 575}
BRANCHES = (67, 68, 69, 94, 117, 118, 1009)
BASE = "fd821c10dc096e4c4e5191f57aae5c73c6c90a686d7173509657b7f7dd379ee7"


def check_source_body(body, tag, fields, target, args):
    """A matched Slice must reach the call without rebinding or intervening actions."""
    prefix = [f"SEE = {tag};"]
    prefix.extend(f"let {name} = Slice(__opcode, {lo}, {width});" for name, lo, width in fields)
    call = f"decode_{target}({args})"
    if "throw(" in body:
        # These predicates are outside the projection. Accept only the
        # generator's bit tests, a single throw, and the unmodified call.
        condition = re.search(r"^\s*if (.+) then \{$", body, re.M)
        check(condition and re.fullmatch(r"(?:[() |]|\[__opcode\[\d+\]\] != 0b[01])+", condition[1]),
              "unknown Sail exception predicate")
        call = (f"if {condition[1]} then {{ throw(Error_ConstrainedUnpredictable()) }} "
                f"else {{ {call} }}")
    check(compact(body) == " ".join([*prefix, call]), f"different Sail clause body {tag}")


def source_tables(text):
    """Use the call operands, not the order of local Slice declarations."""
    tables = {g: [] for g in GROUPS}
    calls = {}
    extra = set()
    pieces = text.split("function clause __DecodeA64_")[1:]
    table = cross.sail_query("table", text.encode())
    for piece, (mask, value, tag, fields, names) in zip(pieces, table, strict=True):
        group = piece.split(" ", 1)[0]
        body = piece.split(f"SEE < {tag}) = {{", 1)[1].split("\n}", 1)[0]
        call = re.findall(r"^\s*decode_(\w+)\(([\w, ]*)\)$", body, re.M)
        check(len(call) == 1 and [call[0][0]] == names, "ambiguous Sail call")
        target, args = call[0]
        check_source_body(body, tag, fields, target, args)
        params = {name: (int(lo), int(width)) for name, lo, width in fields}
        order = args.split(", ") if args else []
        check(len(params) == len(fields) and Counter(order) == Counter(params.keys()),
              "unused or duplicate Sail fields")
        name = "zdecode_"+target.replace("z", "zz")
        check(name not in calls and group in tables, "unexpected Sail handler")
        calls[name] = group, tag
        if "throw(" in body:
            extra.add(tag)
        tables[group].append((tag, mask, value, [params[k] for k in order]))
    check({g: len(t) for g, t in tables.items()} == GROUPS and len(extra) == 37,
          "unexpected Sail group sizes")
    return tables, calls, extra


def compact(text):
    return " ".join(text.split())


# @ names stand for distinct numbered temporaries and labels, shared
# between declarations and uses.
C_PREFIX = {"a": "zgaz", "h": "zghz", "s": "zgsz", "result": "zcbz",
            "case": "case_", "finish": "finish_match_", "exit": "end_function_",
            "error": "end_block_exception_"}


def check_c_template(template, generated, message):
    pattern, seen = [], set()
    for part in re.split(r"(@\w+)", compact(template)):
        if not part.startswith("@"):
            pattern.append(re.escape(part))
        elif part in seen:
            pattern.append(f"(?P={part[1:]})")
        else:
            seen.add(part)
            stem = C_PREFIX[part[1:].split("_", 1)[0]]
            pattern.append(fr"(?P<{part[1:]}>{stem}\d+)")
    matched = re.fullmatch("".join(pattern), compact(generated))
    check(matched and len(set(matched.groups())) == len(seen), message)


def generated_cases(text, group, *, sail019=False):
    """Keep physical successors. A miss must enter the immediately following case."""
    parts = re.split(r"(?m)^(case_\d+): ;\n", text)
    labels = parts[1::2]
    check(len(labels) == GROUPS[group]+1 == len(set(labels)), "wrong C case labels")
    # 0.19 retains the final case label but omits the diagnostic after
    # the unconditional throw. Keep the two grammars separate.
    marker = "" if sail019 else r"/\* Case with num_cases: "+str(len(labels))+r" \*/ "
    entry = re.match(
        r"unit z__DecodeA64_"+group+r"\(sail_int (zgsz\d+), uint64_t (zgsz\d+)\) \{ "
        r"__label__ "+", ".join(labels)+r", (finish_match_\d+), (end_function_\d+), "
        r"(end_block_exception_\d+); unit (zcbz\d+); "
        r"struct ztuple_z8z5izCz0z5bv32z9 zmergez3var; "
        r"CREATE\(ztuple_z8z5izCz0z5bv32z9\)\(&zmergez3var\); "
        r"COPY\(sail_int\)\(&\(\(&zmergez3var\)->ztup0\), \1\); zmergez3var\.ztup1 = \2; "
        + marker, compact(parts[0]))
    check(entry and entry[1] != entry[2], "different C opcode input")
    _, _, finish, end, exception, result = entry.groups()
    boundary = f"zmergez3var.ztup1 = {entry[2]};" if sail019 else "*/"
    prelude, sep, parts[0] = parts[0].partition(boundary)
    check(sep and compact(prelude+sep) == entry[0].strip(), "different C dispatch header")
    location = re.search(r'"src/decode_end\.sail:\d+\.\d+-\d+\.\d+"', parts[-3])
    check(location, "missing C fallback")
    check_c_template(f"""
        {{
          struct zexception @a_err;
          CREATE(zexception)(&@a_err);
          zError_Undefined(&@a_err, UNIT);
          COPY(zexception)(current_exception, @a_err);
          have_exception = true;
          COPY(sail_string)(throw_location, {location[0]});
          KILL(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var);
          KILL(zexception)(&@a_err);
          goto {exception};
          /* unreachable after throw */
          KILL(zexception)(&@a_err);
          goto {finish};
        }}
    """, parts[-3], "different C fallback")
    diagnostic = "" if sail019 else f'sail_match_failure("__DecodeA64_{group}"); '
    check(compact(parts[-1]) == (diagnostic +
        f'{finish}: ; '
        f'KILL(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var); {end}: ; return {result}; '
        f'{exception}: ; return UNIT; }}'), "different C dispatch exit")
    for clause, successor in zip(parts[:-3:2], labels[:-1], strict=True):
        yield clause, successor, finish, exception, result


def generated_guard(head, tag, successor):
    """Bind the SEE comparison through the false arm, result copy, and actual skip."""
    opcode = re.match(
        r"\{ RECREATE\(sail_int\)\(&(zghz\d+)\); COPY\(sail_int\)\(&\1, zmergez3var\.ztup0\); "
        r"uint64_t (z\w+); \2 = zmergez3var\.ztup1; ", compact(head))
    check(opcode, "different C opcode binding")
    # Clause 661 has one extra short circuit. Its predicate is opaque here and
    # the retail inventory excludes every opcode that could reach it.
    extra, tested = "", "@s_see"
    if tag == 661:
        extra = "@s_outer = @s_see; } else { @s_outer = false; }"
        tested = "@s_outer"
    check(head.count("zSEE") == head.count("CONVERT_OF(") == 1
          and head.count("RECREATE(") == 2
          and (tag == 661 or head.count("goto ") == head.count("if (!(") == 1),
          "wrong C SEE comparison or skip")
    check_c_template(f"""
        RECREATE(sail_int)(&@h_limit);
        CONVERT_OF(sail_int, mach_int)(&@h_limit, INT64_C({tag}));
        @s_see = lt(zSEE, @h_limit);
        }} }} else {{ @s_see = false; }}
        {extra}
        bool @s_test; @s_test = {tested};
        if (!(@s_test)) {{ goto {successor}; }} {{
    """, head[head.rindex("RECREATE("):], "wrong C SEE comparison or skip")
    # guard_mask skips declarations. Verify the type of each ordinary
    # temporary and prevent a second definition on the selected path.
    declared, assigned = {}, {opcode[2]: "uint64_t"}
    for line in head.splitlines():
        line = line.strip()
        if tag == 661 and line.startswith("__label__ "):
            break
        if line.startswith(("bool ", "uint64_t ")):
            decl = re.fullmatch(r"(bool|uint64_t) (z\w+);", line)
            check(decl and decl[2] not in declared, "invalid C guard declaration")
            declared[decl[2]] = decl[1]
        elif match := (vector_hidden.SLICE.fullmatch(line) or vector_hidden.EQUAL.fullmatch(line)
                       or vector_hidden.MOVE.fullmatch(line)
                       or re.fullmatch(r"(z\w+) = lt\(zSEE, z\w+\);", line)):
            check(match[1] not in assigned, "duplicate C guard assignment")
            assigned[match[1]] = "uint64_t" if match.re is vector_hidden.SLICE else "bool"
    check(tag == 661 or declared == assigned, "different C guard types")
    # The branch template above checks the jump, its target and both
    # braces. Sail 0.19 sometimes prints this short body on one line.
    lines = re.sub(r"(if \(!\(z\w+\)\) \{)  (goto "+successor+r";)  \}", r"\1\n\2\n}", head)
    mask, value = vector_hidden.guard_mask(lines, tag)
    return opcode[2], mask, value


def generated_row(clause, call, tag, exceptional, successor, finish, exception, result):
    """Project generated opcode slices, following C temporaries to the call."""
    # Python int(s) reads leading-zero widths and shifts as decimal, C as octal.
    check(not re.search(r"\b0[0-9]+\b", clause), "octal C decoder literal")
    prefix = clause[:call.start()]
    head, sep, body = prefix.partition(f"CONVERT_OF(sail_int, mach_int)(&zSEE, INT64_C({tag}));")
    check(sep and prefix.count("&zSEE, INT64_C(") == 1, "wrong C SEE assignment")
    opcode, mask, value = generated_guard(head, tag, successor)
    init = re.match(r"\s*unit (zgsz\d+);\s*\1 = UNIT;\s*\}\s*", body)
    check(init, "different C SEE result")
    body = body[init.end():]
    bindings = {}
    while decl := re.match(r"uint64_t (z\w+);\s*", body):
        m = vector_hidden.SLICE.match(body, decl.end())
        check(m and m[1] == decl[1], "missing C field assignment")
        dst, width, word, shift = m.groups()
        check(dst not in bindings and dst != opcode and word == opcode
              and 0 < int(width) <= 32-int(shift), "bad C field definition")
        bindings[dst] = (64-int(width), int(shift))
        body = body[m.end():].lstrip()
    args = [] if call[2] == "UNIT" else call[2].split(", ")
    check(Counter(args) == Counter(bindings.keys()), "unused or missing C field")
    if exceptional:
        # The exception predicate is not projected. Do not permit it to
        # rewrite the projected fields or send execution to another case.
        predicate, sep, body = body.rpartition("} else {")
        check(sep and predicate.count("zError_ConstrainedUnpredictable(") == 1
              and re.findall(r"goto (\w+);", predicate) == [exception]
              and all(not re.search(r"\b"+k+r"\b", predicate) for k in args),
              "different C exception path")
    tail = compact(clause[call.end():])
    if compact(body) == "{ "+result:
        cleanup = ("if (have_exception) { KILL(ztuple_z8z5izCz0z5bv32z9)(&zmergez3var); "
                   f"goto {exception}; }} }} ")
        check(tail.startswith(cleanup), "different C handler exception exit")
        tail = tail[len(cleanup):]
    else:
        check(compact(body) == result, "different C handler prelude")
    check(tail == ("} " if exceptional else "")+f"goto {finish}; }}", "different C handler exit")
    return tag, mask, value, [bindings[k] for k in args]


def generated_group(text, group, calls, extra, *, sail019=False):
    rows = []
    for clause, *flow in generated_cases(text, group, sail019=sail019):
        handlers = list(re.finditer(r"= (zdecode_\w+)\(([^()]*)\);", clause))
        check(len(handlers) == 1 and handlers[0][1] in calls, "unrecognized C call")
        call = handlers[0]
        owner, tag = calls[call[1]]
        check(owner == group, "C decoder group changed")
        rows.append(generated_row(clause, call, tag, tag in extra, *flow))
    return rows


def generated_tables(model, spans, calls, extra, *, sail019=False):
    tables = {g: [] for g in GROUPS}
    for group in GROUPS:
        start, end = spans[("z__DecodeA64_"+group).encode()]
        tables[group] = generated_group(model[start:end].decode(), group, calls, extra, sail019=sail019)
    check({g: len(t) for g, t in tables.items()} == GROUPS, "missing C clauses")
    return tables


CHECKER = "reconciliation/decoder_controls"
encoded, run_checker = vector_hidden.encoded, vector_hidden.run_checker


def render_table(group, sail, generated):
    """Keep the two physical argument lists separate for Lean to compare."""
    return run_checker(CHECKER, ["table", group], [encoded([sail, generated])])


def project(snapshot, sail):
    text = read_regular(sail, 3 << 20, "bad Sail source")
    base = read_regular(sail.with_name("v8_base.sail"), 2 << 20, "bad Sail base")
    check(sha256(text).hexdigest() == SAIL_SHA256 and sha256(base).hexdigest() == BASE,
          "wrong Sail source pair")
    model = hidden_dispatch.model(snapshot)
    source, calls, extra = source_tables(text.decode())
    spans = vector_hidden.boundaries(model)
    compiled = generated_tables(model, spans, calls, extra)
    check_offsets(text.decode(), model, spans, calls)
    modules = {"SailFields": (HERE/"SailFields.lean").read_bytes()}
    prints = {"SailFields": ("SailFields", "ones argument bounded translated controls")}
    for group in GROUPS:
        name = "Sail"+group
        modules[name] = render_table(group, source[group], compiled[group])
        prints[name] = (name, "checked arguments")
    return modules, prints, source, extra


# Match complete decode bodies. A substring check on the offset conversion
# alone would allow intervening assignments, changed operands and early exits.
RELATIVE = {67: "b_uncond", 68: "bl", 69: "b_cond", 117: "cbnz", 118: "cbz", 1009: "tbnz"}


def unsigned_c(name, operand, width):
    return f"""
        RECREATE(lbits)(&@h_{name}_bits);
        CONVERT_OF(lbits, fbits)(&@h_{name}_bits, {operand}, UINT64_C({width}) , true);
        RECREATE(sail_int)(&@h_{name}_int);
        sail_unsigned(&@h_{name}_int, @h_{name}_bits);
        @a_{name} = CONVERT_OF(mach_int, sail_int)(@h_{name}_int);
    """


def relative_body(tag):
    """Return the signature, operand computations and execute arguments."""
    if tag in (67, 68):
        return (26, "unconditional_immediate", "imm26, op", "branch_type, offset",
                "let branch_type : BranchType = if op == 0b1 then BranchType_DIRCALL else BranchType_DIR;",
                """enum zBranchType zbranch_type; {
                     bool @a_link; @a_link = (zop == UINT64_C(0b1));
                     if (@a_link) { zbranch_type = zBranchType_DIRCALL; }
                     else { zbranch_type = zBranchType_DIR; }
                   }""")
    if tag == 69:
        return (19, "conditional_cond", "cond, imm19", "condition, offset",
                "let condition : bits(4) = cond;", "uint64_t zcondition; zcondition = zcond;")
    bit_test = tag == 1009
    size = "b5" if bit_test else "sf"
    sail = f"let 't = UInt(Rt); let 'datasize = if {size} == 0b1 then 64 else 32; "
    c = f"""
        int64_t @a_t; {{ {unsigned_c("t", "zRt", 5)} }}
        /* Case with num_cases: 1 */ {{
          __label__ @case_size, @finish_size;
          int64_t zt; zt = @a_t;
          int64_t @a_size; {{
            bool @a_wide; @a_wide = (z{size} == UINT64_C(0b1));
            if (@a_wide) {{ @a_size = INT64_C(64); }} else {{ @a_size = INT64_C(32); }}
          }}
          /* Case with num_cases: 1 */ unit @s_call; {{
    """
    if bit_test:
        c += "__label__ @case_bit, @finish_bit; "
    c += "int64_t zdatasizze; zdatasizze = @a_size; "
    if bit_test:
        return (14, "conditional_test", "Rt, imm14, b40, op, b5", "bit_pos, bit_val, datasize, offset, t",
                sail+"let 'bit_pos = UInt(b5 @ b40); let bit_val : bits(1) = op;",
                c+f"""int64_t @a_bit; {{
                       uint64_t @a_index; @a_index = (zb5 << 5) | zb40;
                       {{ {unsigned_c("bit", "@a_index", 6)} }}
                     }}
                     /* Case with num_cases: 1 */ {{
                       int64_t zbit_pos; zbit_pos = @a_bit;
                       uint64_t zbit_val; zbit_val = zop;""")
    return (19, "conditional_compare", "Rt, imm19, op, sf", "datasize, iszero, offset, t",
            sail+"let iszero : bool = op == 0b0;", c+"bool ziszzero; ziszzero = (zop == UINT64_C(0b0));")


def check_offset(sail, generated, tag, *, sail019=False):
    width, kind, params, args, source, body = relative_body(tag)
    family = "aarch64_instrs_branch_"+kind
    name = "decode_"+RELATIVE[tag]+"_"+family
    offset = f"let offset : bits(64) = SignExtend(imm{width} @ 0b00, 64);"
    bindings = offset+" "+source if tag == 69 else source+" "+offset
    check(compact(sail) == f"function {name} ({params}) = {{ {bindings} execute_{family}({args})",
          "different Sail offset or branch operands")
    convert = f"""
        uint64_t zoffset; {{
          uint64_t @a_shift; @a_shift = (zimm{width} << 2) | UINT64_C(0b00); {{
            RECREATE(lbits)(&@h_shift);
            CONVERT_OF(lbits, fbits)(&@h_shift, @a_shift, UINT64_C({width+2}) , true);
            RECREATE(sail_int)(&@h_width);
            CONVERT_OF(sail_int, mach_int)(&@h_width, INT64_C(64));
            RECREATE(lbits)(&@h_extended);
            sign_extend(&@h_extended, @h_shift, @h_width);
            zoffset = CONVERT_OF(fbits, lbits)(@h_extended, true);
          }}
        }}
    """
    bindings = convert+body if tag == 69 else body+convert
    if sail019:
        bindings = bindings.replace("/* Case with num_cases: 1 */", "")
    nested = tag in (117, 118, 1009)
    labels = "@case_t, @finish_t, " if nested else ""
    params_c = ", ".join("uint64_t z"+p for p in params.split(", "))
    args_c = ", ".join("z"+p.replace("z", "zz") for p in args.split(", "))
    dest = "@s_call" if nested else "@result"
    call = f"{dest} = zexecute_{family}({args_c});"
    if tag in (67, 68):
        call = "{ "+call+" if (have_exception) { goto @error; } }"
    if nested:
        for level in (["bit"] if tag == 1009 else [])+["size", "t"]:
            call += (f' goto @finish_{level}; }} @case_{level}: ; '
                     f'sail_match_failure("{name}"); @finish_{level}: ;')
            if level == "size":
                call += " @result = @s_call;"
    check_c_template(f"""
        unit z{name.replace("z", "zz")}({params_c}) {{
          __label__ {labels}@exit, @error;
          unit @result;
          {bindings}
          {call}
          @exit: ; return @result;
          @error: ; return UNIT;
        }}
    """, generated, "different C branch dataflow")


def check_offsets(text, model, spans, calls, *, sail019=False):
    checked = set()
    for name, (_, tag) in calls.items():
        if tag not in RELATIVE:
            continue
        start = text.index("\nfunction "+name[1:].replace("zz", "z")+" (")
        end = text.index("\n}", start)
        lo, hi = spans[name.encode()]
        check_offset(text[start:end], model[lo:hi].decode(), tag, sail019=sail019)
        checked.add(tag)
    check(checked == RELATIVE.keys(), "missing relative decoder")


def inventory(source, extra, sites):
    """Reject any selected instruction requiring an unprojected guard."""
    counts = Counter()
    overlaps = Counter()
    for _, word in sites:
        hits = [(group, i) for group, rows in source.items() for i, m, v, _ in rows
                if word & m == v]
        check(hits and len({g for g, _ in hits}) == 1, "missing or ambiguous group")
        tags = tuple(i for _, i in hits)
        check(not (set(tags) & (extra | {661})), "extra predicate in retail dispatch")
        if len(tags) > 1:
            overlaps[tags] += 1
        if hits[0][0] == "BranchExcSys":
            check(len(hits) == 1 and tags[0] in BRANCHES, "unexpected branch clause")
        counts[tags[0]] += 1
    check(counts.total() == 971 and overlaps == {(83, 84, 772): 12, (83, 770): 5}
          and sum(counts[k] for k in BRANCHES) == 116, "changed dispatch inventory")
    return dict(groups=GROUPS, ordinary=sum(GROUPS.values()),
                field_arguments=sum(len(a) for rows in source.values() for _, _, _, a in rows),
                first_tags={str(k): v for k, v in sorted(counts.items())},
                overlapping_sites=overlaps.total(), branch_sites=116, branch_visits=183729)


def proof_inputs(snapshot, sail, sites):
    inputs, prints, source, extra = project(snapshot, sail)
    report = inventory(source, extra, sites)
    observer = sha256(read_regular(HERE/"step_stream.h", 8192, "bad observer")).hexdigest()
    check(observer == "14cddd2dffc7799508741f706a002439cb05c19c00bf735ec5f916b1b4a44b32",
          "review the modified step observer")
    report.update(observer_sha256=observer, sail_sha256=SAIL_SHA256, base_sha256=BASE,
                  model_sha256=vector_hidden.vector_sail.MODEL,
                  scope="projected argument tables, branch effects, control path and packet recovery")
    for name, targets in (
        ("SailControl", "offset operands condition trunc read bit evaluates execute controls"),
        ("SailSites", "inventory count plans branch"),
        ("SailCensus", "inventory piece total visits"),
        ("SailPath", "location site loop sound expand path controls"),
        ("SailObserver", "inverse recover unique canonical slots bounds packet controls"),
        ("SailReplay", "body one fetched branches path interval trace arrival result"),
    ):
        inputs[name] = (HERE/(name+".lean")).read_bytes()
        prints[name] = (name, targets)
    return inputs, prints, report


def controls(sail, snapshot):
    """Observe the live Sail and generated C readers on the proposed edits."""
    raw = read_regular(sail, 3 << 20, "bad Sail input")
    check(sha256(raw).hexdigest() == SAIL_SHA256, "wrong Sail revision")
    source = raw.decode()
    model = hidden_dispatch.model(snapshot)
    spans = vector_hidden.boundaries(model)
    tables, names, extra = source_tables(source)
    generated = generated_tables(model, spans, names, extra)
    count = sum(int(run_checker(CHECKER, ["ordered", group], [encoded([rows, generated[group]])]))
                for group, rows in tables.items())
    check_offsets(source, model, spans, names)

    group = "BranchExcSys"
    lo, hi = spans[b"z__DecodeA64_BranchExcSys"]
    decoder = model[lo:hi].decode()
    cases = list(generated_cases(decoder, group))
    clause, successor, finish, exception, result = cases[5]
    check([i for i, (body, *_) in enumerate(cases) if "&zSEE, INT64_C(69)" in body] == [5],
          "wrong conditional branch case")
    throws, = (c for c, *_ in cases if "&zSEE, INT64_C(67)" in c)
    literal = re.findall(r"if \((z\w+)\) \{", clause)[-1]
    tested, = re.findall(r"if \(!\((z\w+)\)\)", clause)
    actual = re.search(r"(\w+) = lt\(zSEE,", clause)[1]
    sliced = vector_hidden.SLICE.search(clause)[1]
    context = encoded([literal, tested, actual, sliced, finish, successor, exception, cases[6][1]])

    def read_binding(body):
        call = re.search(r"= (zdecode_\w+)\(([^()]*)\);", body)
        return generated_row(body, call, 69, False, successor, finish, exception, result)

    row = read_binding(clause)
    branches = {}
    for name, (_, tag) in names.items():
        if tag in RELATIVE:
            start = source.index("\nfunction "+name[1:].replace("zz", "z")+" (")
            lo, hi = spans[name.encode()]
            branches[tag] = source[start:source.index("\n}", start)], model[lo:hi].decode()

    replies = []

    def observe(reader, *args, baseline=None):
        try:
            observation = reader(*args)
        except ValueError as error:
            replies.append("ValueError: "+str(error))
        else:
            changed = baseline is not None and observation != baseline
            replies.append("accepted different row" if changed else None)

    def read_source(text):
        return source_tables(text)[0][group]

    def change(text, action, old, new):
        check(old in text and old != new, "missing decoder edit")
        if action == "unique":
            check(text.count(old) == 1, "ambiguous decoder edit")
        return text.replace(old, new, 1 if action == "first" else -1)

    for target, tag, *edit in json.loads(run_checker(CHECKER, ["edits"], [context])):
        if target == "source":
            observe(read_source, change(source, *edit), baseline=tables[group])
        elif target == "binding":
            observe(read_binding, change(clause, *edit), baseline=row)
        elif target in ("clause", "throws", "dispatch"):
            part = {"clause": clause, "throws": throws, "dispatch": decoder}[target]
            modified = change(part, *edit)
            body = modified if target == "dispatch" else change(decoder, "unique", part, modified)
            observe(generated_group, body, group, names, extra)
        elif target in ("relative", "generated"):
            original, compiled = branches[tag]
            if target == "relative":
                original = change(original, *edit)
            else:
                compiled = change(compiled, *edit)
            observe(check_offset, original, compiled, tag)
        else:
            raise ValueError("unknown decoder reader")

    for tag in (661, *sorted(extra)):
        word, = (v for rows in tables.values() for t, _, v, _ in rows if t == tag)
        observe(inventory, tables, extra, [(0, word)])
    observe(inventory, tables, extra, [(0, 0xd65f03c0)])
    answers = encoded([count, row[-1], replies])
    print(run_checker(CHECKER, ["controls"], [context, answers]).decode(), end="")


if __name__ == "__main__":
    import argparse
    import os

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true", required=True)
    parser.parse_args()
    if not os.environ.get("MAKOTO_TEST_SAIL_SOURCE") or not os.environ.get("MAKOTO_TEST_SAIL_SNAPSHOT"):
        parser.error("set MAKOTO_TEST_SAIL_SOURCE and MAKOTO_TEST_SAIL_SNAPSHOT")
    controls(Path(os.environ["MAKOTO_TEST_SAIL_SOURCE"]), Path(os.environ["MAKOTO_TEST_SAIL_SNAPSHOT"]))
