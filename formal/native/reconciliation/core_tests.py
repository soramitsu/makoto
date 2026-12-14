"""Run changed Core through the executable translation without relying on digest pins."""
from copy import deepcopy

if __package__:
    from . import core_row, source
else:
    import core_row
    import source


def module(translation, original):
    def change(fn, site, path, value):
        program = deepcopy(translation.program)
        node = dict(core_row.sites(program["fns"][fn]["body"]))[site]
        for key in path[:-1]:
            node = node[key]
        core_row.require(node[path[-1]] != value, "no-op mutation")
        node[path[-1]] = value
        return core_row.Translation(program)

    add, row, batch = translation.add, translation.row, translation.batch
    binary = ("Let", "rv", "Binary")
    rejected = []
    for name, fn, site, path, value, reason in [
        ("badIndex", batch, 45, ("BoundsCheck", "index"), {"Copy": 9}, "checked index"),
        ("wrongColumn", batch, 46, ("Let", "rv", "Load", "local"), 2, "matching bound"),
        ("wrongCallee", batch, 61, ("Call", "callee", "Fn"), add, "unrecognised call"),
        ("uncheckedCast", batch, 118, ("Let", "rv", "Cast", "wrapping"), True, "unchecked cast"),
        ("unknownOp", add, 21, (*binary, "op"), "Mul", "unknown binary op"),
    ]:
        changed = change(fn, site, path, value)
        try:
            changed.translate()
        except ValueError as exc:
            if reason not in str(exc):
                raise
        else:
            raise ValueError("accepted changed Core " + name)
        rejected.append(name)

    code = """
namespace CoreControls
deriving instance DecidableEq for Totals, Outcome, Exit
private def good : Lengths := ⟨1, 1, 1, 1, 1, 1, 1, 1⟩
private def big : Lengths := ⟨65536, 65536, 65536, 65536, 65536, 65536, 65536, 65536⟩
private def zero : Totals := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def maint : Row := ⟨0, 1, 0, 1, 0, 0, 0, 4⟩
set_option linter.unusedVariables false
"""
    signatures = {
        "ADD": ("coreAdd", "(hi lo v : Word)", "(Option (Word × Word))"),
        "ROW": ("coreRecord", "(t : Totals) (r : Row)", "(Totals × Nat)"),
        "ENTRY": ("coreEntry", "(n : Lengths) (t : Totals)", "(Exit Totals)"),
        "ITERATION": ("coreIteration", "(n : Lengths) (i : Word) (caller t : Totals) (r : Row)",
                      "(Exit Totals)"),
    }
    semantic = []
    for name, fn, site, path, value, part, args in [
        ("carryBoundary", add, 4, (*binary, "op"), "Lt", "ADD", "0 top 0"),
        ("increment", add, 21, (*binary, "rhs"), source.integer(2), "ADD", "0 top 1"),
        ("scheduled", row, 43, ("Call", "args", 1, "Value"), {"Copy": 3}, "ROW", "zero maint"),
        ("overflow", row, 46, ("Return", "value"), source.integer(4, source.U8), "ROW",
         "{ zero with sh := top, sl := top } maint"),
        ("lengthCap", batch, 36, (*binary, "rhs"), source.integer(65536, source.SIZE),
         "ENTRY", "big zero"),
        ("loopGuard", batch, 44, (*binary, "op"), "Le", "ITERATION", "good 0 zero zero maint"),
        ("columnOrder", batch, 61, ("Call", "args", 2, "Value"), {"Copy": 42},
         "ITERATION", "good 0 zero zero maint"),
        ("failureStatus", batch, 80, ("Let", "rv", "Struct", "fields", 1),
         source.integer(0, source.U8), "ITERATION", "good 0 zero zero { maint with k := 2 }"),
    ]:
        altered = change(fn, site, path, value).translate()[part]
        core_row.require(original[part] != altered, "unchanged interpretation")
        ref, params, ty = signatures[part]
        code += f"""
private def changed_{name} {params} : Option {ty} :=
  {altered}
theorem reject_{name} : changed_{name} {args} ≠ {ref} {args} := by decide +kernel
"""
        semantic.append(name)
    return code + "end CoreControls\n", {"structural": rejected, "semantic": semantic}
