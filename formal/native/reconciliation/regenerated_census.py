"""Inventory complete z-named C definitions in two pinned Sail emissions.

The comparison is syntactic. It can recognize consistent renumberings of
compiler temporaries and labels within one definition. It does not infer
a call graph, assume mismatched bodies are dead or treat a C function
with an unexpected token as equal.
"""
from collections import Counter
import re

if __package__:
    from . import sail_preflight as pin, branch_project
else:
    import sail_preflight as pin
    import branch_project

check = pin.check
HEAD = re.compile(rb"^(?:static )?(?:(?:enum|struct) )?\w+ (z\w+)\([^;\n]*\)(?:\n| )\{\n", re.M)
LABEL = rb"(?:case|cleanup|end_cleanup|end_function|end_block_exception|finish_match|for_start|for_end|loop_start|loop_end)_"
TEMP = rb"z(?:cb|gs|ga|gh|u|\w+shadow)z3"
NAME = re.compile(rb"("+LABEL+rb"|"+TEMP+rb")([0-9]+)")
LEXEME = re.compile(rb"""[ \t\n\r]+|/\*(?s:.*?)\*/|//[^\n]*|"(?:[^"\\\n]|\\.)*"|[a-zA-Z_]\w*|[0-9]\w*|>>=|<<=|->|>=|<=|==|!=|\|\||&&|\+\+|--|>>|<<|[+\-*/&|^%]=|[(){}|&<>!=,;.:~\[\]?+\-*/%^]""")


def index(code):
    spans = {}
    end = 0
    for match in HEAD.finditer(code):
        name = match[1].decode("ascii")
        check(name not in spans and match.start() >= end, "ambiguous definition "+name)
        end = code.index(b"\n}\n", match.end()-1)+2
        spans[name] = slice(match.start(), end)
    return spans


def lex(raw):
    end = 0
    for m in LEXEME.finditer(raw):
        if m.start() != end:
            raise ValueError("unrecognized C token "+repr(raw[end:end+48]))
        end = m.end()
        t = m[0]
        if not t.isspace() and not t.startswith((b"/*", b"//")):
            yield t
    check(end == len(raw), "trailing C input")


def correspond(old, new):
    """Walk in lockstep. Preserve literals, all call names, and aliasing.

    The map is per definition. Include the identical names in the map too,
    since a later renaming must never capture an unchanged occurrence.
    """
    mapping, used = {}, set()
    for left, right in zip(lex(old), lex(new), strict=True):
        found = NAME.fullmatch(left)
        if found is None:
            if left != right:
                raise ValueError("different tokens "+repr((left, right)))
            continue
        other = NAME.fullmatch(right)
        check(other and other[1] == found[1], "different generated name family")
        if left not in mapping:
            check(right not in used, "captured name")
            mapping[left] = right
            used.add(right)
        check(mapping[left] == right, "inconsistent name")
    return {k: v for k, v in mapping.items() if k != v}


def groups(code, reached):
    if __package__:
        from . import sail_correspondence as tables
    else:
        import sail_correspondence as tables
    _, calls, _ = tables.source_tables(code.decode())
    decoder = {"z"+name.replace("z", "zz") for name in reached["decoder"].values()}
    check({name for name, (_, tag) in calls.items() if tag in reached["decoder"]} == decoder,
          "unexpected decoder set")
    return {
        "tables": ["z__DecodeA64_"+group for group in tables.GROUPS],
        "decoders": sorted(decoder),
        "instructions": sorted("z"+name.replace("z", "zz") for name in reached["execution"].values()),
        "profiles": ["z"+name for name in branch_project.SIGNATURES]+
                    ["zBRBEBranch", "zSPEBranch", "zSPEBranch__1"],
        "helpers": ["z"+name for name in pin.BASE_HELPERS]+["zExtend"],
        "system": ["zstep_model", "z__TryDecodeExecute", "zAArch64_TranslateAddress"],
    }


def compare(a, b):
    if a == b:
        return "identical"
    try:
        return "renumbered" if correspond(a, b) else "lexical"
    except ValueError:
        return "other"


def inventory(old, new, selected, complete=False):
    """Report unexpected and missing definitions separately, including helpers."""
    prior, fresh = index(old), index(new)
    classified = {}
    counts = {}
    for group, names in selected.items():
        check(set(names) <= prior.keys() & fresh.keys(), "absent "+group+" definition")
        check(len(set(names)) == len(names) and not set(names) & classified.keys(), "duplicate target")
        section = {key: compare(old[prior[key]], new[fresh[key]]) for key in names}
        counts[group] = dict(Counter(section.values()))
        classified.update(section)
    if complete:
        for key in sorted(prior.keys() & fresh.keys() - classified.keys()):
            classified[key] = compare(old[prior[key]], new[fresh[key]])
    return dict(old=len(prior), fresh=len(fresh), removed=sorted(prior.keys()-fresh.keys()),
                added=sorted(fresh.keys()-prior.keys()), groups=counts,
                totals=dict(Counter(classified.values())), definitions=classified)
