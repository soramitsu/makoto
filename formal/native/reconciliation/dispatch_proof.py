"""Emit closed, independently computed Lean inputs for the Arm dispatch check."""
import json

if __package__:
    from .dispatch_source import check
else:
    from dispatch_source import check

PRELUDE = """
namespace NiuePay.Dispatch
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
"""


def compact(items):
    return str(items).replace(" ", "")


def arms(values):
    return "["+",".join(f"({compact(tests)},{json.dumps(name)})" for tests, name in values)+"]"


def selector(entry, src, gen):
    return f'''import Dispatch
{PRELUDE}
def source{entry} : List Arm := {arms(src)}
def emitted{entry} : List Arm := {arms(gen)}

theorem select{entry} (w : Nat) :
    route true emitted{entry} w = route false source{entry} w ∧
    (route false source{entry} w).isSome = true := by
  rw [route_eq _ _ (by decide +kernel)]
  simp [route,convert,emitted{entry},source{entry},fixTest,change,hits,field,SailFields.slice,
    List.find?_cons]
  repeat' first | exact ⟨rfl, rfl⟩ | split
  all_goals simp_all <;> omega

#print axioms select{entry}
end NiuePay.Dispatch
'''


def row(r):
    return (f"⟨{r.tag},{compact(r.need)},{compact(r.avoid)},{str(r.nested).lower()},"
            f"{compact(r.invalid)},{json.dumps(r.target)},{compact(r.fields)},{json.dumps(r.location)}⟩")


def chunk(name, width, src, gen):
    f = ["import Dispatch", PRELUDE]
    for side, rows in (("source", src), ("emitted", gen)):
        f.append(f"def {side}{name} : List Row := [\n  "+",\n  ".join(map(row, rows))+"]")
    f.extend([f"theorem same{name} : Same source{name} emitted{name} :=",
              f"  translated (n := {width}) (by decide +kernel)",
              f"#print axioms same{name}", "end NiuePay.Dispatch", ""])
    return "\n".join(f)


def group_part(name, pieces):
    imports = ["import Dispatch"+p for p in pieces]
    decls = [*imports, PRELUDE]
    for side in ["source", "emitted"]:
        decls.append(f"def {side}{name} := "+" ++ ".join(side+p for p in pieces))
    proof = "same"+pieces[0]
    for piece in pieces[1:]:
        proof = f"append ({proof}) same{piece}"
    decls.extend([f"theorem same{name} : Same source{name} emitted{name} := {proof}",
                  f"#print axioms same{name}", "end NiuePay.Dispatch", ""])
    return "\n".join(decls)


def assemble(tables, fallback, misses, routes):
    check(fallback == misses, "throw locations differ")
    imports = ["import Dispatch"+name for name in [*tables, *routes]]
    lines = [*imports, PRELUDE]
    for side, flag, locs in [("source", "false", fallback), ("emitted", "true", misses)]:
        lines.append(f"def {side}Group (g : String) (w : Nat) (see : Int) : Outcome :=")
        for g in tables:
            lines.append(f'  if g = "{g}" then dispatch {flag} {side}{g} "{locs[g]}" w see else')
        lines.append('  (see, .undefined "")\n')
    names = ",\n    ".join("same"+g+" w see" for g in tables)
    lines.append(f'''theorem groups (g : String) (w : Nat) (see : Int) :
    emittedGroup g w see = sourceGroup g w see := by
  simp only [emittedGroup,sourceGroup,dispatch,{names}]

def select (c : Bool) (isa : String) (w : Nat) : Option String :=
  if isa = "A64" then route c (if c then emittedA64 else sourceA64) w
  else if isa = "A32" then route c (if c then emittedA32 else sourceA32) w
  else if isa = "T16" ∨ isa = "T32" then some isa else none

def decode (c : Bool) (isa : String) (w : Nat) (see : Int) : Outcome :=
  match select c isa w with
  | none => (see, .undefined "")
  | some g => if c then emittedGroup g w see else sourceGroup g w see

theorem decode_eq (isa : String) (w : Nat) (see : Int) :
    decode true isa w see = decode false isa w see := by
  have hs : select true isa w = select false isa w := by
    simp only [select,Bool.false_eq_true,if_false,if_true,(selectA32 w).1,(selectA64 w).1]
  unfold decode
  rw [hs]
  cases select false isa w with
  | none => rfl
  | some g => exact groups g w see

#print axioms groups
#print axioms decode_eq
end NiuePay.Dispatch
''')
    return "\n".join(lines)


def modules(src, gen):
    tables, fallback, routes = src
    others, misses, c_routes, _, _ = gen
    check(tables.keys() == others.keys() and routes.keys() == c_routes.keys(), "missing table")
    parts = {"Dispatch"+e: selector(e, r, c_routes[e]) for e, r in routes.items()}
    for g, rows in tables.items():
        check(len(rows) == len(others[g]), "different table lengths")
        n = 16 if g == "T16" else 32
        pieces = []
        for i in range(0, max(1, len(rows)), 128):
            piece = g+"Part"+str(i//128)
            parts["Dispatch"+piece] = chunk(piece, n, rows[i:i+128], others[g][i:i+128])
            pieces.append(piece)
        parts["Dispatch"+g] = group_part(g, pieces)
    parts["DispatchProgram"] = assemble(tables, fallback, misses, routes)
    return parts


def classify(tables):
    forced = []
    for group, rows in tables.items():
        for r in rows:
            if any(((value >> (i-lo)) & 1) != expected
                   for i,expected in r.invalid for lo,width,value in r.need
                   if (lo,width) == (0,0) or lo <= i < lo+width):
                forced.append(r.tag)
    check(len(forced) == 26, "different count of forced exceptions")
    return sorted(forced)


def classification(tables):
    forced = classify(tables)
    active = [g for g,rows in tables.items() if rows]
    lines = ["import DispatchExceptions", *("import Dispatch"+g for g in active), PRELUDE,
             f"def forcedTags : List Nat := {compact(forced)}",
             "def allGroups : List (List Row) := ["+",".join("source"+g for g in active)+"]"]
    for g in active:
        lines.append(f"theorem fixed{g} : source{g}.all (classified forcedTags) = true := by decide +kernel")
    lines.extend(["theorem checked : allGroups.all (fun rs => rs.all (classified forcedTags)) = true := by",
                  "  simp only [allGroups,List.all_cons,List.all_nil,Bool.and_true,"+
                  ",".join("fixed"+g for g in active)+"]",
                  """theorem fixedExceptions (rs : List Row) (table : rs ∈ allGroups) (r : Row) (mem : r ∈ rs)
    (w : Nat) (see : Int) (hit : eligible false w see r = true) :
    r.invalid.any (bad false w) = forcedTags.contains r.tag :=
  classification (List.all_eq_true.mp (List.all_eq_true.mp checked rs table) r mem) w see hit

#print axioms fixedExceptions
end NiuePay.Dispatch
"""])
    return "\n".join(lines)


def handlers(tables, functions, bindings):
    import re
    def tags_for(side):
        pairs = re.findall(r"\| \((\d+),xs\) => "+side+r"(\d+) xs",functions)
        check(all(a == b for a,b in pairs), "wrong call tag in "+side)
        return [int(a) for a,_ in pairs]
    tags = tags_for("source")
    check(tags == tags_for("generated") and set(map(str,tags)) == bindings.keys(),
          "different generated targets")
    names = {r.tag:r.target for g,rows in tables.items() if g.startswith("A64") for r in rows}
    check(len(set(tags)) == len(tags) == 62, "wrong decoder-body inputs")
    check(all(names[t] == bindings[str(t)][0] for t in tags), "different target symbol")
    body = ["import DispatchProgram", "namespace NiuePay.FullRetail",
            "def handler : Nat → Option String"]
    body.extend(f'  | {tag} => some "{names[tag]}"' for tag in tags)
    body.extend(["  | _ => none","end NiuePay.FullRetail",""])
    return "\n".join(body)
