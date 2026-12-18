import LifetimeReturn

/-!
The timed wrapper now runs the linked destructor on the actual post-loop
headers and memory, including on a refused batch. A normal return and
a refusal both account for the original allocations before the final
count and status test. Failure of the reservation is a different path.
-/
namespace NiuePay.A64.Deferred.Capture.Projection.Lifetime
open NiuePay.Batch ColumnMemory DescriptorMemory
set_option maxRecDepth 12288
set_option maxHeartbeats 1600000
set_option format.width 200

open DeltaStream (Report)
open Bridge (Delivered Environment)
attribute [local irreducible] Bridge.execute Bridge.returnTo call Bridge.Edges.reserve issue

abbrev Outcome := Report × List Word × Option Bridge.Exit.Return

def continueAt (pc : Word) (x : Regs) (o : Report) (m : Memory) (z : Return)
    (ps : List Word) : Option Outcome := do
  if z.pc = pc then
    let a ← issue z.cpu.x ((Boundary.Image.caller.drop 220).take 4) z.cpu.mem
    return (o,ps,Bridge.returnTo x (fun _ _ => (z.cpu.x,a)) o m)
  else none

private def sequence (reservation : Option Nat) (loop : Option (Report × Memory))
    (release : Report → Memory → Option (Return × List Word))
    (resume : Report → Memory → Return → List Word → Option Outcome) : Option Outcome := do
  let edge ← reservation
  if edge = 25 then
    let (o,post) ← loop
    let (z,ps) ← release o post
    resume o post z ps
  else none

private theorem reached {reservation : Option Nat} {loop : Option (Report × Memory)}
    {release : Report → Memory → Option (Return × List Word)}
    {resume : Report → Memory → Return → List Word → Option Outcome}
    {o : Report} {post : Memory} {z : Return} {ps : List Word} {result : Option Bridge.Exit.Return}
    (edge : reservation = some 25) (ran : loop = some (o,post))
    (dropped : release o post = some (z,ps)) (done : resume o post z ps = some (o,ps,result)) :
    sequence reservation loop release resume = some (o,ps,result) := by
  rw [sequence,edge,ran]
  simp only [Option.bind_eq_bind,Option.bind_some,if_true,dropped,done]

def timed (x : Regs) (m : Memory) (e : Environment) (g : Generator.State)
    (slot : Refill.Slot) (f : Primitive) : Option Outcome :=
  sequence (Bridge.Edges.reserve m (Bridge.Init.sp x))
    (Bridge.execute (Bridge.Init.sp x) e g slot (x 0) (x 1).toNat m)
    (call e.slide f x) (continueAt (e.slide + 0x100001028) x)

variable {x : Regs} {initial m post : Memory} {v : Vectors} {b : Bases} {o : Report}
  {f : Primitive} {e : Environment} {g : Generator.State} {slot : Refill.Slot}

theorem continued {pc : Word} {z : Return} (ret : z.pc = pc)
    (x : Regs) (o : Report) (m : Memory) (ps : List Word) :
    continueAt pc x o m z ps = some (o,ps,Bridge.returnTo x (after z) o m) := by
  rw [continueAt,if_pos ret,issued]
  rfl

theorem cleanup (h : Bridge.Opening x initial m v b)
    (free : External f (Bridge.Init.sp x) (owned v b)) (aligned : e.slide.toNat % 4096 = 0)
    (ran : Bridge.execute (Bridge.Init.sp x) e g slot (x 0) (x 1).toNat m = some (o,post)) :
    ∃ z, timed x m e g slot f = some (o,owned v b,Bridge.normal x m e g slot (after z)) ∧
      Bridge.Released x (after z) o post ∧ (owned v b).Nodup ∧
      consume (owned v b) (owned v b) = some [] ∧ call e.slide f x o post = some (z,owned v b) := by
  obtain ⟨ready,ledger,edge⟩ := Bridge.opened h
  obtain ⟨r,y,w,done,state,_,cap,_⟩ :=
    Bridge.joined ready ledger e (fun _ => 0) g slot (x 0) (x 1).toNat (x 1).isLt h.capacity
  cases Option.some.inj (done.symm.trans ran)
  have ids := stable cap b
  have ext : External f (Bridge.Init.sp x) (owned w b) := ids.symm ▸ free
  obtain ⟨z,dropped,ret,ok⟩ := released (x := x) (o := o) state ext aligned
  rw [ids] at dropped
  refine ⟨z,?_,ok,unique h.space,(exhausted _ _).mpr rfl,dropped⟩
  exact (reached edge ran dropped (continued ret x o post (owned v b))).trans
    (congrArg (fun result => some (o,owned v b,result))
      (Bridge.observed h (after z) e g slot ran).symm)

theorem path (h : Bridge.Opening x initial m v b)
    (free : External f (Bridge.Init.sp x) (owned v b)) (aligned : e.slide.toNat % 4096 = 0)
    (out : RecordMemory.Valid (x 8))
    (apart : (Region.mk (Bridge.Init.sp x) 768).separate (totalsArea (x 8)))
    (ran : Bridge.execute (Bridge.Init.sp x) e g slot (x 0) (x 1).toNat m = some (o,post)) :
    ∃ ps result, timed x m e g slot f = some (o,ps,result) ∧ ps.Nodup ∧
      consume (owned v b) ps = some [] ∧
      (o.code = 0 → ∃ z, result = some z ∧ Delivered x z o.totals) ∧
      (o.code ≠ 0 → result = none ∧
        RecordMemory.Represents post (Bridge.record (Bridge.Init.sp x)) o.totals) := by
  obtain ⟨z,done,ok,once,all,_⟩ := cleanup h free aligned ran
  exact ⟨_,_,done,once,all,Bridge.success h ok out apart ran,Bridge.reject h ok ran⟩

theorem million (h : Bridge.Opening x initial m v b)
    (free : External f (Bridge.Init.sp x) (owned v b)) (aligned : e.slide.toNat % 4096 = 0)
    (g : Generator.State) (slot : Refill.Slot) (seed : x 0 = Retail.seed)
    (length : (x 1).toNat = 1000000) (out : RecordMemory.Valid (x 8))
    (apart : (Region.mk (Bridge.Init.sp x) 768).separate (totalsArea (x 8)))
    (i : Generator.Inputs) :
    ∃ t z, Generator.totals i = some t ∧
      timed x m e g slot f = some (⟨t,1000000,0⟩,(List.range 8).map b,some z) ∧
      ((List.range 8).map b).Nodup ∧ Delivered x z t := by
  obtain ⟨ready,ledger,_⟩ := Bridge.opened h
  have cap := h.capacity
  rw [length] at cap
  obtain ⟨t,m',_,spec,actual,_⟩ := Bridge.retail ready ledger e g slot cap i
  have ran : Bridge.execute (Bridge.Init.sp x) e g slot (x 0) (x 1).toNat m =
      some (⟨t,1000000,0⟩,m') := by rw [seed,length]; exact actual
  obtain ⟨ps,result,done,once,all,good,_⟩ := path h free aligned out apart ran
  obtain ⟨z,value,delivered⟩ := good rfl
  have room (j : Nat) (hj : j < 8) : 0 < (v j).cap :=
    Nat.lt_of_lt_of_le (by decide) (cap j hj)
  have ids := ((exhausted _ _).mp all).trans (full room b)
  rw [ids,value] at done
  rw [ids] at once
  exact ⟨t,z,spec,done,once,delivered⟩

#print axioms continued
#print axioms cleanup
#print axioms path
#print axioms million
end NiuePay.A64.Deferred.Capture.Projection.Lifetime
