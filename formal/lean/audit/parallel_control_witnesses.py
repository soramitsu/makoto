"""Generate kernel-replayable word counterexamples for the compiled controls."""

import re

import parallel_dispatch
from parallel_guards import lift as lift_guard


def cursor_plan(callback):
    """Read the three edited expressions from the very body compiled by cc."""
    base = re.findall(r"uint64_t \*dst = \(uint64_t \*\)out( \+ first)?;", callback)
    loops = re.findall(r"for \(; ([^;]+); ([^)]+)\) \{", callback)
    if len(base) != 1 or len(loops) != 2:
        raise ValueError("unexpected cursor or pointer setup in callback control")
    bulk, tail = loops
    stride = re.fullmatch(r"i \+= ([1-9]\d*)", bulk[1])
    tails = {"i < count": "fun n i => decide (i < n)", "count - i > 1": "fun n i => decide (n - i > 1)"}
    if bulk[0] != "count - i >= 8" or not stride or tail[1] != "++i" or tail[0] not in tails:
        raise ValueError("unrecognized callback control")
    return "⟨" + ("true" if base[0] else "false") + f", {stride[1]}, {tails[tail[0]]}⟩"


def dispatch_model(c_source, name):
    lifted = parallel_dispatch.extract(c_source, parallel_dispatch.EMITTER.read_text())
    return lifted.split("import Std\n", 1)[1].replace(
        "Makoto.NativeLoops.DispatchAudit.Source", "ControlWitnesses." + name)


def write_witnesses(folder, callbacks, wrapper, changed_guard, changed_range, arity, runtime_shift,
                    grain, span, seed, multiplier, observations):
    shift = " 32" if runtime_shift else ""
    key = f"({seed} : Word)" if arity == 1 else "(fun j => mem (key + start + j))"
    mask = f"({seed} : Word)" if arity == 1 else "mask"
    mask_param = "_mask" if arity == 1 else "mask"
    plans = "\n".join(f"def {name} : Plan := {cursor_plan(source)}" for name, source in callbacks.items())
    guards = lift_guard(wrapper, arity, "beforeGuard") + lift_guard(changed_guard, arity, "afterGuard")
    # Give the compiled array a nonzero, aligned representative byte address.
    # The emitted predicate reads only equality, ordering and byte distances.
    base = 4096
    src_addrs = (f"(fun _ => {base})" if arity == 1 else
                 f"(fun k => if k.val = 0 then {base} else {base+span*2*8})")
    key_param = "_key" if arity == 1 else "key"
    code = ["import Stores\n", dispatch_model(parallel_dispatch.SOURCE.read_text(), "GoodDispatch"),
            dispatch_model(changed_range, "BadDispatch"), f"""
namespace ControlWitnesses
open Makoto.NativeLoops.MixLanes
set_option maxRecDepth 8192

structure Plan where
  offset : Bool
  stride : Word
  tail : Word → Word → Bool

{plans}
{guards}

abbrev Memory := Nat → Word
def initial (tag index : Nat) : Word :=
  BitVec.ofNat 64 (index+1) * {multiplier} + {seed} * BitVec.ofNat 64 tag

def startMem (a : Nat) : Word := initial (a/{span}) (a%{span})
def scalar (input {mask_param} : Word) : Word := mix input {mask}{shift}

def sequential (dst src key first count : Nat) : Memory :=
  (List.range' first count).foldl (fun m i a =>
    if a = dst + i then scalar (m (src+i)) (m (key+i)) else m a) startMem

/-- Commit one loaded group. Source and destination bases can differ in the
destination-pointer control. Each load sees the entire previous store. -/
def store (bulk : Bool) (dst src {key_param} cursor start : Nat) (mem : Memory) : Memory :=
  fun a =>
    if cursor + dst ≤ a ∧ a < cursor + dst + (if bulk then 8 else 1) then
      let input := fun j => mem (src + start + j)
      let words := if bulk then Callback.group8 input {key}{shift} else Callback.group1 input {key}{shift}
      words[a - (cursor + dst)]!
    else mem a

/-- Bounded concrete evaluation. Running out of fuel before returning
yields no word and cannot satisfy a witness equation. -/
def observe (p : Plan) (dst src key : Nat) (first count : Word) (address : Nat) :
    Nat → Word → Bool → Memory → Option Word
  | 0, _, _, _ => none
  | fuel+1, i, bulk, mem =>
    let atDst := (if p.offset then first.toNat else 0) + i.toNat
    let start := first.toNat + i.toNat
    if bulk && decide (8 ≤ count - i) then
      observe p dst src key first count address fuel (i+p.stride) true
        (store true dst src key atDst start mem)
    else if p.tail count i then
      observe p dst src key first count address fuel (i+1) false
        (store false dst src key atDst start mem)
    else some (mem address)

def result (p : Plan) (dst src first count a : Nat) :=
  observe p dst src {2*span} (BitVec.ofNat 64 first) (BitVec.ofNat 64 count) a (count+1) 0 true startMem
"""]
    for name, dst, src, first, count, address in (
            ("short_tail", 0, span, 3, 9, 11), ("short_stride", 0, 0, 3, 8, 10),
            ("wrong_base", 0, span, 3, 9, 0), ("wrong_guard", 1, 0, 0, 8, 2)):
        expected, observed = observations[name]
        args = f"{dst} {src} {first} {count} {address}"
        seq = f"sequential {dst} {src} {2*span} {first} {count} {address}"
        condition = (f"¬ beforeGuard 8 {base+8} {src_addrs} ∧ afterGuard 8 {base+8} {src_addrs}" if name == "wrong_guard"
                     else f"result original {args} = some {expected}")
        candidate = "original" if name == "wrong_guard" else name
        proof = "unfold beforeGuard afterGuard\n  " if name == "wrong_guard" else ""
        code.append(f"""
theorem {name}_differs :
    {condition} ∧ {seq} = {expected} ∧
    result {candidate} {args} = some {observed} ∧ ({expected} : Word) ≠ {observed} := by
  {proof}decide +kernel
run_cmd checkLaneAxioms `ControlWitnesses.{name}_differs
""")
    expected, observed = observations["wrong_range"]
    code.append(f"""
/-- All four disjoint workers read the original source words. Project their
writes onto just the observed destination, in the order used by the C stub. -/
def workerWord (worker : Word → Word → Word → Word × Word) (total atWord : Word) :=
  ([3, 2, 1, 0] : List Word).foldl (fun previous k =>
    let (start, len) := worker total 4 k
    if start ≤ atWord ∧ atWord < start + len then
      scalar (initial 1 atWord.toNat) (initial 2 atWord.toNat)
    else previous) (initial 0 atWord.toNat)

theorem wrong_range_differs :
    GoodDispatch.dispatch true {4*grain+1} {grain} = some 4 ∧
    BadDispatch.dispatch true {4*grain+1} {grain} = some 4 ∧
    scalar (initial 1 {grain}) (initial 2 {grain}) = {expected} ∧
    workerWord GoodDispatch.worker {4*grain+1} {grain} = {expected} ∧
    workerWord BadDispatch.worker {4*grain+1} {grain} = {observed} ∧
    ({expected} : Word) ≠ {observed} := by decide +kernel
run_cmd checkLaneAxioms `ControlWitnesses.wrong_range_differs

end ControlWitnesses
""")
    (folder / "ControlWitnesses.lean").write_text("\n".join(code))
