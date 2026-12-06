"""Render the scalar Ukehi syntax used by the mixed receipt qualification fixtures."""
from dataclasses import dataclass
import json
import re

import core_witness as core
import dag_witness as dag


SYMBOL = {"Add": "+", "Sub": "-", "Mul": "*", "Div": "/", "Mod": "%", "Eq": "=", "Ne": "≠",
          "Le": "≤", "Lt": "<", "Ge": "≥", "Gt": ">", "And": "∧",
          "Or": "∨", "Iff": "↔", "Imp": "→"}
COERCIONS = {"decide", "Makoto.toBool"}


@dataclass(frozen=True)
class Term:
    text: str
    lean: str
    atomic: bool = True

    def operand(self):
        return self.text if self.atomic else f"({self.text})"


def term(node, names):
    """Interpret each input constructor as both statement text and tagged Lean syntax."""
    match node:
        case ["Int", s] if isinstance(s, str):
            n = dag.integer(s)
            return Term(f"({n} : Int)", f"(.int ({n}))")
        case ["Var", i] if type(i) is int and i in names:
            return Term(names[i], f"(.var {core.natural(i)})")
        case ["Bool" | "Prop" as kind, b] if isinstance(b, bool):
            value = str(b).lower()
            return Term(str(b) if kind == "Prop" else value, f"(.{kind.lower()} {value})")
        case ["Infix", op, a, b] if op in SYMBOL:
            x, y = term(a, names), term(b, names)
            return Term(f"{x.operand()} {SYMBOL[op]} {y.operand()}",
                        f"(.infixOp .{op.lower()} {x.lean} {y.lean})", False)
        case ["App", ["Const", name], [p]] if name in COERCIONS:
            x = term(p, names)
            return Term(f"{name} {x.operand()}", f"(.app (.const {json.dumps(name)}) [{x.lean}])", False)
        case _:
            raise ValueError(f"unsupported or unbound scalar Ukehi term: {node!r}")


@dataclass(frozen=True)
class Goal:
    names: dict
    premises: list
    claim: Term
    statement: str


def render(source, printed, statement):
    """Check the complete ordered declaration, hypotheses and claim against the Rust printer."""
    names = {}
    declared = []
    for (i, kind), spelling in zip(source["binders"], source["spellings"], strict=True):
        if (type(i) is not int or i < 0 or i in names or kind not in {"Int", "Bool", "Prop"}
                or not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", spelling) or spelling in names.values()):
            raise ValueError("unsupported or duplicate scalar fixture declaration")
        names[i] = spelling
        declared.append([spelling, kind])
    premises = [term(h, names) for h in source["hyps"]]
    claim = term(source["claim"], names)
    indent = "  " if declared else ""
    lines = ["∀ " + " ".join(f"({n} : {k})" for n, k in declared) + ","] if declared else []
    lines.extend(f"{indent}(h{i} : {h.text}) →" for i, h in enumerate(premises, 1))
    result = "\n".join([*lines, indent + claim.text])
    actual = {"binders": declared, "claim": claim.text, "hyps": [h.text for h in premises], "statement": result}
    if printed != actual or result != statement:
        raise ValueError("raw Ukehi binders or operands differ from the canonical statement")
    return Goal(names, premises, claim, result)


def controls(source, printed, statement):
    """Check that changing each side of the raw-to-statement boundary is visible."""
    k, op, left, right = source["claim"]
    first, *rest = source["binders"]
    edits = [
        (source, statement + "\n"),
        (dict(source, claim=[k, op, right, left]), statement),
        (dict(source, hyps=list(reversed(source["hyps"]))), statement),
        (dict(source, spellings=list(reversed(source["spellings"]))), statement),
        (dict(source, binders=[[first[0], "Prop"], *rest]), statement),
    ]
    for i, premise in enumerate(source["hyps"]):
        match premise:
            case ["Infix", "Eq", lhs, ["App", ["Const", "decide"], args]]:
                hyps = source["hyps"].copy()
                hyps[i] = ["Infix", "Eq", lhs, ["App", ["Const", "Makoto.toBool"], args]]
                edits.append((dict(source, hyps=hyps), statement))
    for changed, text in edits:
        try:
            render(changed, printed, text)
        except ValueError:
            continue
        raise ValueError("a changed raw declaration, operand, hypothesis order or statement passed")
    # Both unary applications print their exact spelling, even when the
    # argument and the resulting Boolean value are identical.
    if "Bool" in (kind for _, kind in source["binders"]):
        expected = {"decide": "decide True", "Makoto.toBool": "Makoto.toBool True"}
        for name, text in expected.items():
            lift = term(["App", ["Const", name], [["Prop", True]]], {})
            if lift.text != text or lift.lean != f'(.app (.const "{name}") [(.prop true)])':
                raise ValueError(f"the scalar coercion {name} lost its spelling")
