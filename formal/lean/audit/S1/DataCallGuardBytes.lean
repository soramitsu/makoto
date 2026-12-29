import DataCallGuardStep
import DataCallMixedRule

/-! Every reached call has a statically selected row with true hypotheses.
    The raw and data frame identities are obtained from the machine trace. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [Meaning] {p : Program} {sites : List Site} {M : Nat → Nat} {f : Func}
  {c : Config Window} {b : Budget} {s : State}

theorem facts {entry : Func} (inv : Inv Mixed.rule p M c s) (align : Origin.Aligned c s)
    (ok : InvAt p sites entry b c s) : Facts sites p c s := by
  intro w k x next dst i xs ghosts f g top found kind here target need
  obtain ⟨_,⟨j,st,stands,_,model,_⟩,_⟩ := inv.both
  cases Option.some.inj (stands.fn.symm.trans here)
  obtain ⟨cur,_⟩ := ok
  rw [top] at cur
  obtain ⟨u,code,active,_⟩ := cur
  rw [fetched found,Origin.current align] at code
  cases code with
  | ordinary covered _ _ =>
    obtain ⟨a,mem,caller,site,callee,args,eq⟩ := covered _ _ _ _ _ _ kind here target need
    refine ⟨a,mem,caller,site,callee,args,?_⟩
    rw [eq,List.append_nil]
    exact knownFacts model xs
  | guarded words covered _ | carry _ words covered _ =>
    obtain ⟨a,mem,caller,site,callee,args,eq⟩ := covered _ _ _ _ _ _ kind here target need
    obtain ⟨left,right⟩ := words _ here
    refine ⟨a,mem,caller,site,callee,args,?_⟩
    rw [eq,List.forall_mem_append]
    exact ⟨knownFacts model xs,by simpa using trueAt model left right active xs⟩
  | control valid _ _ | controlLast valid _ _ =>
    rw [kind] at valid
    contradiction
  | keep => cases kind
  | letCompare => cases kind
  | split | fork | forkLast => cases kind

theorem required {fid : Nat} {args : List Value} {m : Store} {input : Oracle}
    (ok : accepts Mixed.rule p = true) (all : All p sites)
    (cert : ∀ a ∈ sites, Checked a p) (begins : Begins p fid args b f c m) :
    Obliged Mixed.needs p f b c (boot f fid m b input) := by
  refine StoreView.along Mixed.lends ok (sites := sites) (fun inv fs => Mixed.owes cert inv fs)
    (entered (ofAccepts ok begins.2.1 begins.2.2.1) begins input)
    (bootSynced (input := input) begins.1 begins.2.2.1) ?_
  intro n z s path inv
  exact facts inv (Origin.trace begins path).2 (trace all begins path)

theorem withSites {bytes : List UInt8} {code : Block} {fid k n : Nat} {args : List Value}
    (read : decodeAt k bytes = some p) (ok : accepts Mixed.rule p = true)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (good : Static.Admissible p f args)
    (all : All p sites) (cert : ∀ a ∈ sites, Checked a p) :
    (∀ q, Represents bytes q ↔ q = p) ∧
    ((∃ out, entryAt k bytes fid args b n = .success out ∧ Ensures p fid args b n out ∧ Lengths p f args out) ∨
    ∃ why i ticks, entryAt k bytes fid args b n = .rejected why i ticks ∧
      why ∈ [Fault.bounds,.overflow,.divZero,.shift,.variant,.unreachable,.limit]) := by
  refine ⟨uniqueAt read,Calls.fromBytesAt read Mixed.lends ok index body good ?_⟩
  exact fun _ _ begins => required ok all cert begins

#print axioms required
#print axioms facts
#print axioms withSites
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard
