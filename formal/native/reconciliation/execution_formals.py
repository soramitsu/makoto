#!/usr/bin/env python3
"""Check the fixed Arm execution signatures and the ABI of every direct call.

This is a reader for the pinned Sail and generated C syntax. No cached proof,
object file or other generated report is an input. The comparison is static.
"""
import argparse
from collections import Counter
from dataclasses import dataclass, replace
from hashlib import sha256
import json
from pathlib import Path
import re

from dispatch_audit import DecoderSignatures as dec
import dispatch_c as source
import regenerated_tokens as census

check, encode = source.check, dec.encode
REPORT = "64811e5be7d4bf7a3128be6259d109c0ed8cb5602be21d97a2e714f2c372b743"
INSERT = "zdecode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert"
LENGTHS = (128, 256, 512, 1024, 2048)
LIMIT = 1 << 63
DIMS = re.compile(r"'(dim_dim_(?:16|32|esize)) == "
                  r"div\('(S?VL), ('esize|16|32)\) \* \(div\('\2, \3\) \* \3\)")
CALC = re.compile(r"DIV\((\d+), (esize|16|32)\) \* DIV\(\1, \2\) \* \2")
NUMBER = re.compile(r"INT64_C\((0|[1-9]\d*)\)")
TEMP = re.compile(r"z(?:ga|gs|gh)z3\d+")


@dataclass(frozen=True)
class Declaration:
    file: str
    name: str
    signature: str
    pattern: str
    body: str


@dataclass(frozen=True)
class Parameter:
    source: str
    name: str
    typ: str
    abi: str


def insert(mapping, name, value):
    check(name not in mapping,"duplicate name "+name)
    mapping[name] = value


def finite(domains, key, values):
    values = tuple(values)
    check(values and values == tuple(sorted(set(values))) and 0 <= values[0]
          and values[-1] < LIMIT, "invalid finite integer domain")
    insert(domains, key, values)


def context(raw):
    """Parse only the quantified fragment in this revision. Refuse unknown bounds."""
    quantified, domains, dims = {}, {}, {}
    if not raw.startswith("forall "):
        return quantified, domains, dims, raw
    prefix, tail = raw.removeprefix("forall ").split(". ")
    variables, sep, bounds = prefix.partition(", ")
    check(re.fullmatch(r"(?:'\w+|\('\w+ : Bool\))(?: (?:'\w+|\('\w+ : Bool\)))*",
                       variables), "bad type variables")
    for m in re.finditer(r"\('(\w+) : Bool\)|'(\w+)", variables):
        insert(quantified, m[1] or m[2], "bool" if m[1] else "int")
    if not sep:
        return quantified, domains, dims, tail
    if bounds.startswith("("):
        check(bounds.endswith(")"), "unclosed constraint")
        bounds = bounds[1:-1]
    parts = iter(bounds.split(" & "))
    for term in parts:
        if m := re.fullmatch(r"(\d+) <= '(\w+)", term):
            end = re.fullmatch(r"'(\w+) <= (\d+)", next(parts, ""))
            check(end and end[1] == m[2] and int(end[2]) <= 255, "bad interval")
            finite(domains, m[2], range(int(m[1]), int(end[2])+1))
        elif m := re.fullmatch(r"'(\w+) in \{(\d+(?:, \d+)*)\}", term):
            finite(domains, m[1], map(int, m[2].split(", ")))
        elif m := re.fullmatch(r"'(\w+) == (\d+)", term):
            finite(domains, m[1], [int(m[2])])
        elif m := re.fullmatch(r"is_VL\('(\w+)\)", term):
            finite(domains, m[1], LENGTHS)
        elif m := DIMS.fullmatch(term):
            insert(dims, m[1], (m[2], m[3]))
        else:
            raise ValueError("unknown constraint "+term)
    for key, (length, size) in dims.items():
        sizes = domains.get("esize") if size == "'esize" else (int(size),)
        check(key == "dim_dim_"+size.lstrip("'") and domains.get(length) == LENGTHS
              and sizes and min(sizes) > 0, "unresolved dimensions")
        finite(domains, key, sorted({(vl//e)**2*e for vl in LENGTHS for e in sizes}))
    check(all(quantified.get(k) == "int" for k in domains), "unbound type index")
    return quantified, domains, dims, tail


def parse_sail(d):
    """Recover ABI expectations without consulting the C definition."""
    raw = " ".join(d.signature.split())
    check(raw.endswith(" -> unit"), "different result type")
    variables, domains, dims, domain = context(raw.removesuffix(" -> unit"))
    if domain == "unit":
        check(d.pattern == "()" and not variables, "unit pattern")
        return [], domains, dims
    if domain.startswith("("):
        check(domain.endswith(")"), "bad argument product")
        types = domain[1:-1].split(", ")
        check(len(types) >= 2 and d.pattern.startswith("(") and d.pattern.endswith(")"),
              "bad pattern product")
        names = d.pattern[1:-1].split(", ")
    else:
        names, types = [d.pattern], [domain]
    check(len(names) == len(set(names)) == len(types), "bad Sail arity or repeated formal")
    args, used = [], {}
    for name, typ in zip(names, types, strict=True):
        short = name.removesuffix("__arg")
        if m := re.fullmatch(r"(int|bool)\('(\w+)\)", typ):
            check(m[2] == short, "type variable differs from parameter")
            insert(used, short, m[1])
            base = m[1]
            abi = "bool" if base == "bool" else "int64_t" if short in domains else "sail_int"
        elif m := re.fullmatch(r"bits\((\d+)\)", typ):
            check(1 <= int(m[1]) <= 64, "fixed width")
            base, abi = typ, "uint64_t"
        elif m := re.fullmatch(r"bits\('(\w+)\)", typ):
            widths = domains.get(m[1])
            check(widths and min(widths) >= 1, "unknown dependent width")
            base, abi = typ, "sbits" if max(widths) <= 64 else "lbits"
        else:
            check(re.fullmatch(r"[A-Z]\w*", typ), "unsupported argument type")
            base, abi = typ, "enum "+encode(typ)
        if name != short:
            check(d.body.count(f"\n    {short} : {base} = {name};\n") == 1,
                  "missing mutable parameter copy")
        args.append(Parameter(name, encode(name), typ, abi))
    check(variables == used, "unmatched quantified index")
    return args, domains, dims


def compare_enum(typ, sail, c):
    matches = re.findall(r"^enum "+typ+r" = \{([^{}]+)\}$", sail, re.M)
    check(len(matches) == 1, "ambiguous enum "+typ)
    values = [x.strip() for x in matches[0].split(",")]
    check(len(values) == len(set(values)), "duplicate enum constructor")
    expected = "enum "+encode(typ)+" { "+", ".join(map(encode, values))+" };"
    check(c.count(expected) == c.count("enum "+encode(typ)+" {") == 1, "enum mismatch "+typ)
    return values


def compare_head(args, proto, definition, body):
    if not args:
        dummy = re.fullmatch(r"unit (zgsz3\d+)", definition)
        check(proto == "unit" and dummy and not re.search(r"\b"+dummy[1]+r"\b", body),
              "unit carrier or used unit formal")
        return dummy[1]
    check(proto == ", ".join(a.abi for a in args), "prototype ABI")
    check(definition == ", ".join(a.abi+" "+a.name for a in args), "definition order or ABI")
    return None


def source_syntax(files, *, locations=None):
    declarations, callers = {}, {}
    for path in source.INSTRUCTIONS:
        text = files[path]
        vals = {}
        for m in re.finditer(r"^val (execute_\w+) : ([^\n]+(?:\n  [^\n]+)*)$", text, re.M):
            insert(vals, m[1], m[2])
        for m in re.finditer(r"^function (execute_\w+) ([^=\n]+) = \{(\n.*?\n)\}", text,
                             re.M | re.S):
            name, pattern, body = m.groups()
            check(name in vals, "undeclared execution routine")
            insert(declarations, encode(name), Declaration(path, name, vals.pop(name),
                                                           pattern, body))
        check(not vals, "missing function pattern")
        for m in re.finditer(r"^function (decode_\w+) [^=\n]+ = \{\n(.*?)^}", text, re.M | re.S):
            body = m[2]
            calls = re.findall(r"^ +(execute_\w+)\(([^\n]*)\)$", body, re.M)
            check(len({k for k,_ in calls}) == 1 and body.count("execute_") == len(calls),
                  "different Sail call syntax")
            key = encode(calls[0][0])
            check(key in declarations and declarations[key].file == path, "unknown source target")
            actuals = [re.split(r", (?![^(]*\))", raw) if raw else [] for _,raw in calls]
            insert(callers, encode(m[1]), (key, actuals, body))
            if locations is not None:
                locations[encode(m[1])] = path, text.count("\n", 0, m.start(2))+1
    check(sum(len(re.findall(r"\bexecute_\w+", files[name])) for name in source.INSTRUCTIONS)
          == 2*2588+11269, "unaccounted Sail execution reference")
    check(len(callers) == 3939 and sum(len(a) for _,a,_ in callers.values()) == 11269
          and len(declarations) == 2588 and {k for k,_,_ in callers.values()} == declarations.keys(),
          "incomplete source closure")
    return declarations, callers


CALL = re.compile(r"\b(z\w+) = (zexecute_\w+)\(([^;\n]+)\);")
LOCAL = re.compile(r"((?:enum|struct) z\w+|unit|uint64_t|int64_t|bool|sbits|lbits|sail_int) "
                   r"(z\w+);")
SCRATCH = re.compile(r"^(sail_int|lbits) (zghz3\d+);$", re.M)
PROTOTYPE = re.compile(rb"^unit (z(?:execute|decode)_\w+)\(([^;\n]*)\);$", re.M)


def target_syntax(model):
    spans = census.index(model)
    signatures = {}
    for m in PROTOTYPE.finditer(model):
        name = m[1].decode()
        check(name in spans and m.end() < spans[name].start, "missing or late C declaration")
        insert(signatures, name, (m[2].decode(), m.end()))
    outside = {"zdecode_max_smeveclen", "zdecode_max_sveveclen"}
    check(signatures.keys() | outside ==
          {k for k in spans if k.startswith(("zdecode_", "zexecute_"))}
          and len(signatures) == 3939+2573, "incomplete prototype inventory")
    check(len(re.findall(rb"\bzexecute_\w+", model)) == 2*2573+11235,
          "unaccounted C execution reference")
    return spans, signatures


def head(text, key):
    m = re.fullmatch(r"unit "+key+r"\(([^;\n]+)\)\n\{\n(.*)\n\}", text, re.S)
    check(m, "unexpected C header")
    return m.groups()


def actual_type(expr, scope):
    if n := NUMBER.fullmatch(expr):
        check(int(n[1]) < LIMIT, "out of range literal")
        return "int64_t"
    if expr == "UNIT":
        return "unit"
    for layer in reversed(scope):
        if expr in layer:
            return layer[expr]
    raise ValueError("unbound C actual "+expr)


def scoped_calls(text, key, preamble):
    """Lexical C types, including decoder parameters, file scratch and block names."""
    formal, body = head(text, key)
    scratch = {}
    for typ, name in SCRATCH.findall(preamble):
        check(preamble.count("CREATE("+typ+")(&"+name+");") == 1, "scratch declaration")
        insert(scratch, name, typ)
    if scratch:
        check("void startup_"+key+"(void)\n{" in preamble, "unowned scratch")
    scope = [scratch, {}]
    for item in formal.split(", "):
        typ, name = item.split(" ")
        check(typ in ("unit","uint64_t"), "decoder parameter ABI")
        insert(scope[-1], name, typ)
    calls = []
    for line in body.splitlines():
        if "zexecute_" in line:
            match = CALL.search(line)
            check(match and line.count("zexecute_") == 1, "unknown C call form")
            check(actual_type(match[1], scope) == "unit", "wrong execution result slot")
            names = match[3].split(", ")
            calls.append((match[2], names, [actual_type(x, scope) for x in names]))
        if m := LOCAL.fullmatch(line.strip()):
            insert(scope[-1], m[2], m[1])
        # The only same-line nested calls assign to pre-existing slots. There
        # are no declarations inside such a line. Quoted source locations are inert.
        if "{" in line or "}" in line:
            check('"' not in line, "quoted brace")
            for char in re.findall(r"[{}]", line):
                if char == "{":
                    scope.append({})
                else:
                    check(len(scope) > 2, "early end of decoder")
                    scope.pop()
    check(len(scope) == 2, "unterminated decoder")
    return calls


def compare_site(parameters, domains, dims, sail, c, types):
    """Return one classification per actual. Never infer an anonymous value from a name."""
    if not parameters:
        check(not sail and c == ["UNIT"] and types == ["unit"], "nullary execution call")
        return ["unit"]
    check(len(sail) == len(c) == len(types) == len(parameters), "call arity")
    check([p.abi for p in parameters] == types, "call ABI")
    named = {}
    for formal, arg in zip(parameters, sail, strict=True):
        insert(named, formal.source.removesuffix("__arg"), arg)
    labels, temps = [], set()
    for p, x, y in zip(parameters, sail, c, strict=True):
        name = p.source.removesuffix("__arg")
        if x.isdigit():
            check(p.abi == "int64_t" and int(x) in domains[name] and y == f"INT64_C({x})",
                  "different literal")
            kind = "literal"
        elif m := CALC.fullmatch(x):
            length, size = dims.get(name, (None, None))
            check(length and named[length] == m[1] and size.lstrip("'") == m[2]
                  and p.abi == "int64_t", "dimension indexing")
            if size == "'esize":
                check(re.fullmatch(r"zgaz3\d+", y), "dimension temporary")
                kind = "dimension_temp"
            else:
                value = (int(m[1])//int(size))**2*int(size)
                check(value in domains[name] and y == f"INT64_C({value})", "folded dimension")
                kind = "dimension_literal"
        else:
            check(x == name, "Sail actual position")
            exact = encode(x)
            if y == exact:
                kind = "name"
            elif re.fullmatch(exact+r"shadowz3\d+", y):
                kind = "shadow"
            else:
                check(TEMP.fullmatch(y) and
                      ((p.abi in ("sail_int","lbits") and y.startswith("zghz3"))
                       or (p.abi == "int64_t" and not y.startswith("zghz3"))),
                      "different named actual")
                kind = "anonymous"
        if kind in ("anonymous","dimension_temp"):
            check(y not in temps, "aliased temporary arguments")
            temps.add(y)
        labels.append(kind)
    return labels


def pair_calls(key, target, source_calls, source_body, generated):
    check(all(k == target for k,_,_ in generated), "wrong call destination")
    if key == INSERT:
        expected = [["d", "dst_index", str(n), str(width), "n", "src_index"]
                    for n in (8,16,32,64,128,256) for width in (64,128)]
        check(source_calls == expected and len(generated) == 8 and
              "if size > 3 then {\n        throw(Error_Undefined())\n    };" in source_body and
              "let 'esize = (8 << size);" in source_body, "vector pruning")
        return source_calls[:8]
    check(len(source_calls) == len(generated) > 0, "missing or extra call")
    return source_calls


def dimension_block(raw, length, size, argument, scratch):
    """Trace both Euclidean divisions and both products into the actual ABI slot."""
    def binary(op, a, b, dst, start):
        x, y, z = ("zghz3"+str(start+i) for i in range(3))
        return f"""{{
          RECREATE(sail_int)(&{x});
          CONVERT_OF(sail_int, mach_int)(&{x}, {a});
          RECREATE(sail_int)(&{y});
          CONVERT_OF(sail_int, mach_int)(&{y}, {b});
          RECREATE(sail_int)(&{z});
          {op}(&{z}, {x}, {y});
          {dst} = CONVERT_OF(mach_int, sail_int)({z});
        }}"""

    expected = f"""int64_t zgaz34; {{
      int64_t zgaz33; {{
        int64_t zgaz31; {binary('ediv_int', length, size, 'zgaz31', 1)}
        int64_t zgaz32; {binary('ediv_int', length, size, 'zgaz32', 4)}
        {binary('mult_int', 'zgaz31', 'zgaz32', 'zgaz33', 7)}
      }}
      {binary('mult_int', 'zgaz33', size, 'zgaz34', 10)}
    }} {{"""
    mapping = census.correspond(expected.encode(), raw.encode())
    check(mapping.get(b"zgaz34", b"zgaz34").decode() == argument, "different dimension result")
    check(all(scratch.get(v) == "sail_int" for v in re.findall(r"\bzghz3\d+", raw)),
          "undeclared dimension scratch")


def dimension_calls(text, preamble, sites, args, tests):
    scratch = {k:t for t,k in SCRATCH.findall(preamble)}
    positions = {a.source:i for i,a in enumerate(args)}
    for m,(sail,c,kinds) in zip(CALL.finditer(text), sites, strict=True):
        i = kinds.index("dimension_temp")
        check(i == 1 and c[0] == f"INT64_C({sail[0]})", "dimension length binding")
        start = text.rfind("int64_t "+c[i]+";", 0, m.start())
        check(start >= 0, "dimension start")
        case = (text[start:m.start()], c[0], c[positions["esize"]], c[i], scratch)
        dimension_block(*case)
        tests.setdefault("dimension", case)


def extract(packet, path):
    arm = packet/"inputs/new/arm-v9.4-a"
    hashes = dict(source.pin.arm(arm, "new")[0]["inputs"])
    files = {name: source.pin.read(arm/name, 12 << 20, hashes[name]).decode()
             for name in (*source.INSTRUCTIONS, "src/prelude.sail", "src/v8_base.sail")}
    check("type is_VL('vl : Int) -> Bool = ('vl in {128, 256, 512, 1024, 2048})\n"
          in files["src/prelude.sail"], "vector lengths")
    declarations, callers = source_syntax(files)
    model = source.pin.read(path, 512 << 20, dec.MODEL)
    spans, prototypes = target_syntax(model)
    live = {k for k in prototypes if k.startswith("zexecute_")}
    hidden = declarations.keys()-live
    check(len(live) == 2573 and len(hidden) == 15 and live <= declarations.keys(),
          "execution identities")
    profiles, signatures, enums = {}, {}, {}
    counts, arities, modules = Counter(), Counter(), Counter()
    tests = {}
    for key, d in declarations.items():
        args, domains, dims = parse_sail(d)
        if key in hidden:
            check(not args, "missing non-unit routine")
            continue
        proto, _ = prototypes[key]
        definition, body = head(model[spans[key]].decode(), key)
        dummy = compare_head(args, proto, definition, body)
        profiles[key] = args, domains, dims
        signatures[key] = dict(file=d.file, name=d.name, val=d.signature, unit_formal=dummy,
                               parameters=[[a.source,a.name,a.typ,a.abi] for a in args],
                               finite=domains)
        arities[len(args)] += 1
        modules[d.file] += 1
        counts.update(a.abi for a in args)
        for a in args:
            if a.abi.startswith("enum "):
                enums[a.typ] = None
        if not args:
            tests.setdefault("unit", (d, proto, definition, body))
        elif len(args) >= 2 and args[0].abi == args[1].abi == "int64_t":
            tests.setdefault("pair", (d, proto, definition, body))
        for a in args:
            tests.setdefault(a.abi, (d, proto, definition, body))
            if a.source.endswith("__arg"):
                tests.setdefault("copy", (d, proto, definition, body))
    base = "\n".join(files.values())
    inventory = "\n".join(x.decode() for x in re.findall(rb"^enum z\w+ \{ [^\n]+\};$",
                                                        model, re.M))
    for typ in enums:
        enums[typ] = compare_enum(typ, base, inventory)
        tests.setdefault("enum", (typ, base, inventory))
    del inventory
    sites, omissions = {}, {}
    labels, actual_abi = Counter(), Counter()
    uncertain = uncertain_slots = 0
    for decoder, (key,actuals,source_body) in callers.items():
        check(decoder in prototypes, "missing decoder")
        preamble = model[prototypes[decoder][1]:spans[decoder].start].decode()
        decoder_text = model[spans[decoder]].decode()
        generated = scoped_calls(decoder_text, decoder, preamble)
        if key in hidden:
            check(actuals == [[]] and not generated, "unexpected omission")
            omissions[decoder] = key
            continue
        check(spans[key].stop < spans[decoder].start, "late C definition")
        kept = pair_calls(decoder, key, actuals, source_body, generated)
        tests.setdefault("scope", (decoder_text, decoder, preamble))
        if decoder == INSERT:
            tests["insert"] = (decoder, key, actuals, source_body, generated)
        observations, aliases = [], {}
        for sail, (_, c, types) in zip(kept, generated, strict=True):
            kinds = compare_site(*profiles[key], sail, c, types)
            labels.update(kinds)
            actual_abi.update(types)
            by_type = Counter()
            for x, y, kind, typ in zip(sail or ["()"], c, kinds, types, strict=True):
                if kind in ("anonymous","dimension_temp"):
                    by_type[typ] += 1
                    check(aliases.setdefault(y, x) == x, "inconsistent anonymous positions")
            ambiguous = sum(n for n in by_type.values() if n > 1)
            uncertain += int(ambiguous > 0)
            uncertain_slots += ambiguous
            observations.append([sail, c, kinds])
            for label in set(kinds):
                tests.setdefault(("call",label), (*profiles[key], sail, c, types))
            if kinds[:2] == ["name","name"] and types[0] == types[1]:
                tests.setdefault(("call","pair"), (*profiles[key], sail, c, types))
            if ambiguous:
                tests.setdefault(("call","ambiguous"), (*profiles[key], sail, c, types))
        if "dim_dim_esize" in profiles[key][2]:
            dimension_calls(decoder_text, preamble, observations, profiles[key][0], tests)
        sites[decoder] = {"target":key, "calls":observations, "pruned":actuals[len(kept):]}
    check(len(sites) == 3909 and sum(len(row["calls"]) for row in sites.values()) == 11235
          and {v["target"] for v in sites.values()} == live and len(omissions) == 30
          and set(omissions.values()) == hidden, "call inventory")
    check(arities[0] == 19 and sum(counts.values()) == 16121 and len(enums) == 30
          and sum(actual_abi.values()) == sum(labels.values()) == 74449
          and labels["unit"] == 31 and labels["dimension_temp"] == 165, "ABI inventory")
    anonymous = [sum("anonymous" in labels for _,_,labels in s["calls"]) for s in sites.values()]
    copies = sum(p.source.endswith("__arg") for args,_,_ in profiles.values() for p in args)
    escaped = sum("z" in p.source for args,_,_ in profiles.values() for p in args)
    report = dict(model=dec.MODEL, inputs={n:hashes[n] for n in files}, definitions=len(live),
                  parameters=sum(counts.values()), formals=counts, arities=arities,
                  mutable_copies=copies, escaped=escaped, anonymous_calls=sum(anonymous),
                  anonymous_callers=sum(bool(n) for n in anonymous),
                  modules=modules, enums=enums, decoders=len(sites), calls=11235,
                  operands=sum(actual_abi.values()), actuals=actual_abi, syntax=labels,
                  same_abi_temps_sites=uncertain, same_abi_temps_slots=uncertain_slots,
                  pruned=4, erased=omissions)
    return signatures, sites, report, tests


def controls(tests):
    """Mutate extracted syntax independently of the outer input hashes."""
    failed = {}

    def reject(label, function, *args):
        try:
            function(*args)
        except ValueError as exc:
            insert(failed, label, str(exc))
        else:
            raise ValueError("accepted edit "+label)

    def swap(sequence):
        return [sequence[1], sequence[0], *sequence[2:]]

    def changed(raw, before, after):
        altered = raw.replace(before, after, 1)
        check(raw != altered, "inactive control "+before)
        return altered

    d, proto, definition, body = tests["pair"]
    params = parse_sail(d)[0]
    fields = definition.split(", ")
    reject("changed result", parse_sail, replace(d, signature=d.signature+"s"))
    reject("swapped dependent pattern", parse_sail,
           replace(d, pattern=dec.shape(swap([a.source for a in params]))))
    reject("repeated binder", parse_sail,
           replace(d, pattern=d.pattern.replace(params[1].source, params[0].source)))
    reject("missing finite constraints", parse_sail,
           replace(d, signature=changed(d.signature, " <= ", " < ")))
    reject("signed overflow", finite, {}, "q", [LIMIT])
    reject("unknown dynamic width", parse_sail, replace(tests["sbits"][0], signature=re.sub(
        r"bits\('\w+\)", "bits('alien)", tests["sbits"][0].signature, count=1)))
    reject("oversize fixed width", parse_sail, replace(tests["uint64_t"][0], signature=re.sub(
        r"bits\(\d+\)", "bits(65)", tests["uint64_t"][0].signature, count=1)))
    reject("truncated prototype", compare_head, params, proto.split(", ",1)[1], definition, body)
    reject("swapped equal-type formals", compare_head, params, proto, ", ".join(swap(fields)), body)
    reject("truncated definition", compare_head, params, proto, ", ".join(fields[:-1]), body)
    d, proto, definition, body = tests["copy"]
    reject("missing mutable copy", parse_sail, replace(d, body=changed(d.body, "__arg;", "XXX;")))
    d, proto, definition, body = tests["unit"]
    reject("unit pattern", parse_sail, replace(d, pattern="x"))
    reject("unit formal read", compare_head, [], proto, definition, body+definition.split()[1])
    reject("unit prototype", compare_head, [], "uint64_t", definition, body)
    for typ,wrong in (("uint64_t","int64_t"), ("int64_t","uint64_t"), ("sail_int","int64_t"),
                      ("sbits","lbits"), ("lbits","sbits"), ("bool","int64_t"),
                      ("enum zSRType","enum zShiftType")):
        d, proto, definition, body = tests[typ]
        reject("wrong ABI "+typ, compare_head, parse_sail(d)[0], changed(proto,typ,wrong),
               changed(definition,typ,wrong), body)
    typ, base, inventory = tests["enum"]
    x = encode(compare_enum(typ,base,inventory)[0])
    reject("different enum member", compare_enum, typ, base, changed(inventory,x,x+"X"))

    args, ds, dims, s, c, types = tests["call","pair"]
    reject("swapped Sail actuals", compare_site, args,ds,dims,swap(s),c,types)
    reject("swapped equal-type C actuals", compare_site, args,ds,dims,s,swap(c),types)
    reject("wrong operand type", compare_site, args,ds,dims,s,c,["unit",*types[1:]])
    reject("shortened C call", compare_site, args,ds,dims,s,c[:-1],types[:-1])
    reject("unit actual", compare_site, [],{},{},[],["0"],["unit"])
    for label in ("literal", "dimension_literal", "shadow"):
        args, ds, dims, s, c, types = tests["call",label]
        pos = compare_site(args, ds, dims, s, c, types).index(label)
        altered = c.copy()
        altered[pos] = "zothershadowz31" if label == "shadow" else "INT64_C(333)"
        reject("wrong "+label, compare_site, args,ds,dims,s,altered,types)

    raw, key, preamble = tests["scope"]
    match = CALL.search(raw)
    old = match[3].split(", ")[0]
    reject("unbound actual", scoped_calls,
           changed(raw, match[0], changed(match[0],"("+old+",", "(zunbound_123,")), key, preamble)
    reject("non-unit result slot", scoped_calls,
           changed(raw, "unit "+match[1]+";", "bool "+match[1]+";"), key, preamble)
    decoder, key, ss, body, cc = tests["insert"]
    reject("different target", pair_calls, decoder,key+"X",ss,body,cc)
    reject("missing insertion arm", pair_calls, decoder,key,ss,body,cc[:-1])
    reject("wrong insertion guard", pair_calls, decoder,key,ss,changed(body,"size > 3","size > 4"),cc)
    raw, length, size, result, scratch = tests["dimension"]
    for wrong, original in (("sub_int","mult_int"), ("tdiv_int","ediv_int"),
                            ("INT64_C(7)",length), ("zother",size)):
        reject("changed dimension "+original, dimension_block, changed(raw,original,wrong),
               length,size,result,scratch)
    reject("different dimension output", dimension_block, raw,length,size,result+"0",scratch)
    reject("unbound dimension scratch", dimension_block, raw,length,size,result,{})

    # A deliberately passing control. Same-type temporaries do not carry
    # enough source information to certify their values by their names.
    args, ds, dims, s, c, types = tests["call","ambiguous"]
    categories = compare_site(args, ds, dims, s, c, types)
    i,j = next((i,j) for i,k in enumerate(categories) for j,l in enumerate(categories)
               if i < j and k == l == "anonymous" and types[i] == types[j])
    altered = c.copy()
    altered[i] = c[j]
    reject("duplicated temporary", compare_site, args,ds,dims,s,altered,types)
    altered[j] = c[i]
    check(altered != c and compare_site(args,ds,dims,s,altered,types) == categories,
          "unexpected change in ABI-only boundary")
    boundary = dict(actuals=s, emitted=c, swapped=altered, abi=types, positions=[i,j],
                    reason="Two distinct unnamed temporaries of one type still fit the local ABI.")
    return failed, boundary


def serialize(value, pretty=False):
    opts = dict(indent=2) if pretty else dict(separators=(",",":"))
    return (json.dumps(value, sort_keys=True, **opts)+"\n").encode()


def documents(packet, model):
    signatures, sites, report, examples = extract(packet, model)
    report["controls"], report["boundary"] = controls(examples)
    data = {"signatures.json": serialize(signatures), "sites.json": serialize(sites)}
    report["files"] = {k:sha256(v).hexdigest() for k,v in data.items()}
    report["scope"] = ("Sail function patterns, dependent ABI shapes, ordered C declarations, "
                       "lexical call slots and SME dimension fragments. No decoder-body, "
                       "execution-body, path or operand-value equivalence is inferred.")
    data["report.json"] = serialize(report, pretty=True)
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet", type=Path, required=True)
    p.add_argument("--model", type=Path, required=True)
    target = p.add_mutually_exclusive_group(required=True)
    target.add_argument("--out", type=Path)
    target.add_argument("--archive", type=Path)
    args = p.parse_args()
    data = documents(args.packet, args.model)
    digest = sha256(data["report.json"]).hexdigest()
    check(digest == REPORT, "changed execution audit")
    if args.out:
        args.out.mkdir(parents=True, exist_ok=False)
        for name, raw in data.items():
            (args.out/name).write_bytes(raw)
    else:
        for name, raw in data.items():
            check(source.pin.read(args.archive/name, 16 << 20) == raw, "changed "+name)
    print("Checked 2,573 execution definitions and 11,235 direct calls. "
          "The ABI check leaves anonymous argument provenance open.", digest)


if __name__ == "__main__":
    main()
