import HostHeapFieldScan

/-! Structural steps extend the set of checked programs. The proof at
    the byte boundary uses the same arbitrary-budget contract. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def inspect (p : Schema.Program) (ids : List Nat) (patience depth : Nat) (f : Func) :
    Option Unit := do
  guard (Calls.declared p f)
  let code ← f.body
  let out ← scan p f ids patience depth (Static.begin f) code
  guard (out.next.isNone && out.exits.isEmpty)

def check (p : Schema.Program) (ids : List Nat) (patience depth : Nat) : Bool :=
  ids.all fun i => match p.fns[i]? with
    | some f => (inspect p ids patience depth f).isSome
    | none => false

variable {p : Schema.Program} {ids : List Nat} {patience depth n i : Nat} {g : Func}

theorem member (ok : check p ids patience depth = true)
    (mem : i ∈ ids) (index : p.fns[i]? = some g) :
    Calls.declared p g = true ∧
    ∃ code, g.body = some code ∧ scan p g ids patience depth (Static.begin g) code = some ⟨none,[]⟩ := by
  unfold check at ok
  have pass := List.all_eq_true.mp ok i mem
  rw [index] at pass
  change (inspect p ids patience depth g).isSome = true at pass
  obtain ⟨_,pass⟩ := Option.isSome_iff_exists.mp pass
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] at pass
  obtain ⟨_,decl,code,found,⟨_,_⟩,ran,noneNext,noExits⟩ := pass
  cases noneNext
  cases noExits
  exact ⟨decl,code,found,ran⟩

theorem checked (obs : Obs) (ok : check p ids patience depth = true) (n : Nat) :
    Borrow.Issued obs p ids n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i g mem index
    obtain ⟨decl,code,body,ran⟩ := member ok mem index
    refine ⟨decl,code,body,?_⟩
    intro child program owner
    subst p g
    cases n with
    | zero => exact Borrow.exhausted
    | succ d => exact scanned child (ih d (by omega)) patience depth ran

variable {obs : Obs} {f : Func} {bytes : List UInt8} {fid : Nat}

def verify (bytes : List UInt8) (fid : Nat) (ids : List Nat) (patience depth : Nat) :
    Option (Schema.Program × Func) := do
  let p ← Raw.decodeAll bytes
  guard (Bridge.declarations p && GateRaw.Drive.bodyless p)
  let f ← p.fns[fid]?
  guard (fid ∈ ids ∧ check p ids patience depth = true)
  return (p,f)

theorem certified (ok : verify bytes fid ids patience depth = some (p,f)) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ p.fns[fid]? = some f ∧
    ∀ input : VC.Input, input.fid = fid → Static.Admissible p f input.args →
      input.args.all (Full.Value.every label) = true → 0 < input.budget.depth → VC.satisfies p input obs true post := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,read,_,⟨decl,hosts⟩,_,index,_,⟨memberOk,pass⟩,rfl,rfl⟩ := ok
  refine ⟨Raw.uniqueAt read,index,?_⟩
  intro req eq args names positive
  subst fid
  exact VC.functionIff.mp (Borrow.anyDepth index (checked obs pass req.fuel memberOk index) args names decl hosts positive)

theorem entry {req : HostBox.Request obs}
    (ok : verify bytes req.fid ids patience depth = some (p,f))
    (args : Static.Admissible p f req.args)
    (names : req.args.all (Full.Value.every label) = true) :
    match HostReserve.entry bytes req with
    | .rejected why _ _ => why = .limit
    | .success out =>
      (∃ c t, Raw.beginAt machine p req.fid = some c ∧ Calls.prepare p f req.args = some t ∧
        Raw.Full.Correct machine (HostReserve.engine obs req.oracle) p f req.budget c
          (HostBox.start req f t) out) ∧ Static.Has p false f.ret out.value ∧
      req.next ≤ out.memory.next ∧
      (out.value.owners ++ Calls.engine.books out.memory.host.calls).Nodup ∧
      ∃ issued, BoxOracle.grants req.oracle out.memory.next =
          BoxOracle.grants req.oracle req.next + issued.length ∧
        (out.value.owners ++ Calls.engine.books out.memory.host.calls).Perm
          (Calls.seen (Calls.viewsOf f) 0 req.args ++ issued) := by
  obtain ⟨_,index,safe⟩ := certified (obs := obs) ok
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨q,read,_,_,_,_,_,_,eq,_⟩ := ok
  subst q
  simp only [HostReserve.entry,read]
  by_cases zero : req.budget.depth = 0
  · simp [HostReserve.enter,zero]
  let x : VC.Input := ⟨req.fid,req.args,req.budget,req.fuel,req.next,req.world,req.input⟩
  obtain ⟨_,g,c,t,slot,init,prep,run⟩ := safe x rfl args names (Nat.pos_of_ne_zero zero)
  cases Option.some.inj (index.symm.trans slot)
  have result := run req.oracle req.tape
  have same : VC.actual x req.oracle req.tape = req := rfl
  simp only [same] at result
  cases outcome : HostReserve.enter p req with
  | rejected why site ticks =>
    rw [outcome] at result
    exact result.1
  | success out =>
    rw [outcome] at result
    obtain ⟨correct,typed,number,unique,issued,_,count,owned⟩ := result
    exact ⟨⟨c,t,init,prep,correct⟩,typed,number,unique,issued,count,owned⟩

#print axioms checked
#print axioms certified
#print axioms entry
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Field
