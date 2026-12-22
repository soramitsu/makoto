"""Generate joins, row totals and a single closed execution theorem.

Inputs in the generated code are values, never axioms. In particular,
assembling the interval tree does not require trusting any of the Python
arithmetic, and a bad intermediate machine state prevents elaboration.
"""
import struct

if __package__:
    from .trajectory_data import CALLERS, FIRST, GROUPS, require
else:
    from trajectory_data import CALLERS, FIRST, GROUPS, require


PAGES = 4


def totals(boot, first, rows):
    arrays = [struct.unpack_from(f"<{rows}Q", boot, FIRST+1000000+column*8000000+8*first)
              for column in range(4)]
    kinds = boot[FIRST+first:FIRST+first+rows]

    def take(k, i):
        return sum(x for x, b in zip(arrays[i], kinds) if b == k)

    return (kinds.count(0), take(0, 0), take(0, 1), take(0, 2),
            kinds.count(1), take(1, 3), take(1, 1))


def literal(values):
    return "⟨"+",".join(map(str, values))+"⟩"


def module(name, imports, lines):
    return name, "".join(f"import {imp}\n" for imp in imports)+f"""
namespace NiuePay.Trajectory.{name}
set_option maxRecDepth 250000
set_option maxHeartbeats 200000000
set_option autoImplicit false
"""+"\n".join(lines)+f"\nend NiuePay.Trajectory.{name}\n"


def tree(lines, nodes):
    if len(nodes) == 1:
        return nodes[0]
    mid = len(nodes)//2
    a, x, left = tree(lines, nodes[:mid])
    b, y, right = tree(lines, nodes[mid:])
    t = tuple(l+r for l, r in zip(left, right))
    i = len(lines)
    lines.extend([f"def seg{i} := merge {a} {b}",
                  f"theorem ok{i} : Checked seg{i} {literal(t)} := combine {x} {y} rfl rfl"])
    return f"seg{i}", f"ok{i}", t


def interval(boot, call, first, end):
    pages = [f"Call{call:02d}Page{i:02d}" for i in range(first//GROUPS, (end+GROUPS-1)//GROUPS)]
    nodes, lines = [], []
    for i in range(first, end):
        page, j = divmod(i, GROUPS)
        p = f"Call{call:02d}Page{page:02d}"
        t = totals(boot, call*65535+i*256, 256)
        lines.extend([f"def item{i} := leaf {p}.data{j} {p}.state{j} {p}.state{j+1}",
                      f"theorem proof{i} : Checked item{i} {literal(t)} :=",
                      f"  checkedLeaf {p}.check{j} (by decide +kernel) (by decide +kernel)"])
        nodes.append((f"item{i}", f"proof{i}", t))
    root, check, summed = tree(lines, nodes)
    lines.extend([f"def sectionRows := {root}",
                  f"theorem checked : Checked sectionRows {literal(summed)} := {check}", "#print axioms checked"])
    name = f"Interval{call:02d}Part{first//(GROUPS*PAGES):02d}"
    return module(name, ["TrajectoryJoin", *pages], lines)


def section(boot, call, parts, count, tail, duration):
    edge = f"Call{call:02d}Edges"
    lines = [f"open {edge}"]
    nodes = []
    for j, p in enumerate(parts):
        first = j*GROUPS*PAGES
        n = min(GROUPS*PAGES, count-first)
        t = totals(boot, call*65535+first*256, n*256)
        nodes.append((f"{p}.sectionRows", f"{p}.checked", t))
    root, check, _ = tree(lines, nodes)
    small = literal(totals(boot, call*65535+count*256, tail))
    total = literal(totals(boot, call*65535, count*256+tail))
    lines.append(f"""
theorem direct : eval setupCode (reader data) entry = setup (reader data) entry := by
  exact (matchFrame_eq (by decide +kernel)).1

theorem ready : eval prepareCode (reader data) last = prepare (reader data) last := by
  exact (matchFrame_eq (by decide +kernel)).1

def whole := surround {root} data bits entry done

theorem checked : Checked whole {total} :=
  callChecked (v := {small}) {check} prologue epilogue rfl direct ready
    (by decide +kernel) (by decide +kernel)

theorem elapsed : whole.duration = {duration} := by decide +kernel
#print axioms direct
#print axioms ready
#print axioms checked
#print axioms elapsed""")
    return module(f"Section{call:02d}", [edge, *parts], lines)


def generate(boot):
    sizes, total = [], 0
    for i in range(16):
        count, tail = divmod(min(65535, 1000000-total), 256)
        parts = []
        for first in range(0, count, GROUPS*PAGES):
            name, src = interval(boot, i, first, min(first+GROUPS*PAGES, count))
            parts.append(name)
            yield name, src
        total += count*256+tail
        payments = boot[FIRST+total-tail:FIRST+total].count(1)
        duration = 67+5121*count+140+29*tail+8*payments+67
        sizes.append(duration)
        yield section(boot, i, parts, count, tail, duration)
    require(total == 1000000 and sum(sizes) == 20068507, "incomplete vector schedule")
    for i in range(17):
        yield bridge(i, sum(CALLERS[:i])+sum(sizes[:i]))
    yield closed(boot, sizes)


def bridge(i, index):
    imports = ["TrajectoryBridges"]
    if i:
        imports.append(f"Call{i-1:02d}Edges")
    if i < 16:
        imports.append(f"Call{i:02d}Edges")
    initial = "start" if i == 0 else f"(point Call{i-1:02d}Edges.done)"
    if i == 16:
        lines = [f"""def finishState := run outside 34 {index} {initial}

theorem publish :
    finishState.map (fun s => (s.1.pc,s.2)) = some (0x340000000,SegmentRetail.output) := by
  decide +kernel
#print axioms publish"""]
    else:
        lines = [f"""theorem across :
    run outside {CALLERS[i]} {index} {initial} = some (point Call{i:02d}Edges.entry) := by
  decide +kernel
#print axioms across"""]
    return module(f"Bridge{i:02d}", imports, lines)


def closed(boot, sizes):
    imports = ["TrajectoryControls", "TrajectoryTrip", "TrajectoryMachine"]+[f"Section{i:02d}" for i in range(16)]+[f"Bridge{i:02d}" for i in range(17)]
    lines = ["def table : Image := fun i =>"]
    for i in range(15):
        lines.append(f"  if i < {(i+1)*65535} then Section{i:02d}.whole.table i else")
    lines.append("  Section15.whole.table i")
    index, inputs, runs = 0, "", ""
    for i, (c, v) in enumerate(zip(CALLERS, sizes)):
        s = f"Section{i:02d}"
        e = f"Call{i:02d}Edges"
        lo, hi = i*65535, min((i+1)*65535, 1000000)
        total = literal(totals(boot, lo, hi-lo))
        lines.append(f"""
theorem here{i} : Contains table {s}.whole := by
  intro j lo hi
  change {lo} ≤ j at lo
  change j < {hi} at hi
  unfold table
  repeat' first | rw [if_pos (by omega)] | rw [if_neg (by omega)]

theorem rows{i} : Input table {lo} {hi} {total} :=
  {s}.checked.input table here{i}

theorem vector{i} : Runs imageCode table {v} {e}.entry {e}.done := by
  have h := {s}.checked.run table here{i}
  rw [{s}.elapsed] at h
  exact h

theorem call{i} :
    Trip table {c+v} {index} {"start" if i == 0 else f"(point Call{i-1:02d}Edges.done)"}
      (point {e}.done) :=
  Trip.join (bridge table Bridge{i:02d}.across) (segment {index+c} vector{i})""")
        inputs = f"joinRows ({inputs}) rows{i}" if i else f"rows{i}"
        runs = f"Trip.join ({runs}) call{i}" if i else f"call{i}"
        index += c+v
    require(index == 20069945, "wrong output window")
    lines.append(f"""
def sourceRows := rows table 0 1000000

theorem input : Input table 0 1000000 RetailResult.expected :=
  {inputs}

theorem source : RetailResult.Checked sourceRows (RetailResult.result sourceRows) :=
  RetailResult.source (by simp [sourceRows,rows]) input.good input.exactSums

theorem beforeOutput :
    Trip table 20069945 0 start (point Call15Edges.done) :=
  {runs}

theorem execute :
    (run (cpu table) 20069979 0 start).map (fun s => (s.1.pc,s.2)) =
      some (0x340000000,SegmentRetail.output) := by
  exact arrive (m := 34) beforeOutput Bridge16.publish

/-- All twelve words of the checked Core publication, in stored order. -/
theorem agreement (origin : Dispatch.Origin) :
    RetailResult.Checked sourceRows (RetailResult.result sourceRows) ∧
    (run (projected origin table) 20069979 0 start).map (fun s => (s.1.pc,s.2)) =
      some (0x340000000,RetailResult.encode
        (BlockedChain.publish (RetailResult.result sourceRows).outcome.totals)) := by
  refine ⟨source,?_⟩
  rw [projection,source.encoded]
  exact execute

theorem byteAgreement (origin : Dispatch.Origin) (i : Fin 96) :
    (run (projected origin table) 20069979 0 start).map (fun s => SegmentRetail.octet s.2 i.val) =
      some (RetailResult.byteAt
        (BlockedChain.publish (RetailResult.result sourceRows).outcome.totals) i.val) := by
  rw [projection,source.physical,← RetailResult.encoding.2.2 i]
  obtain ⟨y,h,out⟩ := Option.map_eq_some_iff.mp execute
  exact Option.map_eq_some_iff.mpr
    ⟨y,h,congrArg (fun p : Nat × Nat => SegmentRetail.octet p.2 i.val) out⟩

#print axioms input
#print axioms source
#print axioms beforeOutput
#print axioms execute
#print axioms agreement
#print axioms byteAgreement""")
    return module("RetailTrajectory", imports, lines)
