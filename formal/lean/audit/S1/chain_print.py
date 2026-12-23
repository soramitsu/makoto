"""Quote exact statements with shared rows and strings for the large chain inventories.

Literal chunks follow the append structure of ProjectionPrint. Lean can
then check corresponding strings without evaluating every long nested
append to a byte array. Check the concatenation against the observer
before emitting any chunks. Lean still proves the full printed equality.
"""

import re

from flow_terms import items, quote
import projection_terms


OPS = {"le": " ≤ ", "lt": " < ", "gt": " > ", "ge": " ≥ ", "eq": " = ", "ne": " ≠ ",
       "and": " ∧ ", "imp": " → ", "or": " ∨ ", "sub": " - ", "add": " + ", "mul": " * "}


def cat(*parts):
    pairs = [(p, quote(p)) if isinstance(p, str) else p for p in parts]
    return "".join(x for x, _ in pairs), "(" + " ++ ".join(y for _, y in pairs) + ")"


def fragment(t, names, atom=False):
    def child(raw):
        return fragment(raw, names, True)

    match t:
        case ["var", i]:
            return names[i]
        case ["bool", b]:
            return str(b).lower()
        case ["int", n]:
            return cat("(", n, " : Int)")
        case ["forall", x, "Int", body]:
            result = cat(f"∀ {x} : Int, ", fragment(body, names + [x]))
        case ["optionMatch", value, x, ["eq", _, rhs], _]:
            result = cat("match ", child(value), f" with | some {x} => ({x} = ",
                         child(rhs), ") | none => True")
        case ["app", name, args]:
            rest = (piece for a in args[1:] for piece in (" ", child(a)))
            result = cat(name + " ", child(args[0]), *rest)
        case ["decide", [op, a, b]]:
            result = cat("decide (", child(a), OPS[op], child(b), ")")
        case ["bnot", a]:
            result = cat("!", child(a))
        case ["not", a]:
            result = cat("¬", child(a))
        case [op, a, b] if op in OPS:
            result = cat(child(a), OPS[op], child(b))
        case _:
            raise ValueError(f"unsupported statement fragment {t!r}")
    return cat("(", result, ")") if atom else result


def statement(g):
    header = g["statement"].splitlines()[0]
    chunks = re.findall(r" \(([A-Za-z_0-9]+) : ([A-Za-z_0-9. ]+)\)", header)
    args = [cat(" (", n, " : ", k, ")") for n, k in chunks]
    joined = "".join(t for t, _ in args), "String.join " + items(v for _, v in args)
    parts = [cat("∀", joined, ",\n")]
    names = g["binders"]
    for i, t in enumerate(g["hyps"], 1):
        parts.append(cat("  (h", str(i), " : ", fragment(t, names), ") →\n"))
    parts.append(cat("  ", fragment(g["claim"], names)))
    if "".join(t for t, _ in parts) != g["statement"]:
        raise ValueError(f"statement chunks differ from {g['id']}")
    return [expr for _, expr in parts]


class Quoter:
    """Intern definitions within one case, including its source edits."""

    def __init__(self, *, signed=False):
        self.names = {}
        self.signed = signed

    def share(self, ty, body):
        key = ty, body
        return self.names.setdefault(key, f"term{len(self.names)}")

    def declarations(self):
        return "\n".join(f"private def {name} : {ty} := {body}"
                         for (ty, body), name in self.names.items())

    def rows(self, info):
        if type(info["rules"]) is not int or info["rules"] != 2:
            raise ValueError("expected rules version 2")
        goals = info["goals"]
        if len({g["id"] for g in goals}) != len(goals):
            raise ValueError("duplicate chain obligation identity")
        result = []
        for g in goals:
            name, kind, vs, hs, claim = projection_terms.row_parts(
                g, share=self.share, signed=self.signed)
            title, *lines, last = [self.share("String", s) for s in statement(g)]
            # Adjacent checks and edited programs often have identical scopes.
            # Reuse proofs only when the typed inputs and printed lines agree.
            checks = "(by decide +kernel), (by core_refl)"
            bs = self.share("Binders", f"⟨{vs}, {title}, {checks}⟩")
            p = self.share("Premises", f"⟨{bs}, {hs}, {items(lines)}, {checks}⟩")
            proof = f"proveRow {name} {kind} {p} {claim} {last} (by decide +kernel) (by core_refl)"
            result.append(self.share("Evidence", proof))
        return items(result)
