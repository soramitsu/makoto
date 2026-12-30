import HostFlowDynamicOfudaSource

/-! Compare the two Windows projections. The base and evidence fields
    are specific to each release. The ordered public statement field,
    source span and regenerated claim must agree at every index. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Generated.Ofuda
open NativeProof EvidenceReplay

def publicEntry (r : Entry) := (r.id,r.cls,r.goal,r.span)

def paired (x y : Header) : Bool :=
  x.target == "x86_64-pc-windows-msvc" && y.target == "aarch64-pc-windows-msvc" &&
  x.package == y.package && x.profile == y.profile &&
  decide (x.entries.map publicEntry = y.entries.map publicEntry)

variable {x y : Header} {bs xf yf : Bytes} {xs ys : List Bytes} {i : Nat} {r : Entry}
    {p q : Schema.Program} {t u : Packet} {ids other : List Nat} {ls more : List Line}
    {depth budget depth' budget' : Nat}

theorem pairFacts (hit : paired x y = true) :
    x.target = "x86_64-pc-windows-msvc" ∧ y.target = "aarch64-pc-windows-msvc" ∧
    x.package = y.package ∧ x.family = y.family ∧
    x.entries.map publicEntry = y.entries.map publicEntry := by
  simp only [paired,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  obtain ⟨⟨⟨⟨left,right⟩,pkg⟩,version⟩,keys⟩ := hit
  refine ⟨left,right,pkg,?_,keys⟩
  unfold Header.profile at version
  cases hx : x.family <;> cases hy : y.family <;> rw [hx,hy] at version <;>
    first | rfl | exact absurd version (by decide)

theorem pairAt (hit : paired x y = true) (pos : x.entries[i]? = some r) :
    ∃ s, y.entries[i]? = some s ∧ s.id = r.id ∧ s.cls = r.cls ∧ s.goal = r.goal ∧
      s.span = r.span := by
  have eq := congrArg (fun a => a[i]?) (pairFacts hit).2.2.2.2.symm
  simp only [List.getElem?_map,pos,Option.map_some] at eq
  obtain ⟨s,index,fields⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨s,index,by simpa only [publicEntry,Prod.mk.injEq] using fields⟩

theorem shared (hit : paired x y = true)
    (left : verify bs xf xs depth budget = some (p,t,ids,x,ls))
    (right : verify bs yf ys depth' budget' = some (q,u,other,y,more)) :
    p = q ∧ t = u ∧ ids = other ∧ ls = more := by
  obtain ⟨_,_,a,b⟩ := verified.mp left
  obtain ⟨_,_,c,d⟩ := verified.mp right
  obtain ⟨one,gen,_,pending⟩ := Automatic.accepted.mp (Automatic.rechecked.mp b).1
  obtain ⟨two,made,_,tasks⟩ := Automatic.accepted.mp (Automatic.rechecked.mp d).1
  cases Option.some.inj (one.symm.trans two)
  cases Option.some.inj (gen.symm.trans made)
  have familyEq := (pairFacts hit).2.2.2.1
  simp only [labels,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,familyEq] at a
  simp only [labels,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at c
  obtain ⟨_,_,_,suggestX,_,bindX,_,_,rfl⟩ := a
  obtain ⟨_,_,_,suggestY,_,bindY,_,_,rfl⟩ := c
  cases Option.some.inj (suggestX.symm.trans suggestY)
  exact ⟨rfl,rfl,Option.some.inj (pending.symm.trans tasks),Option.some.inj (bindX.symm.trans bindY)⟩

theorem bothAt (hit : paired x y = true)
    (left : verify bs xf xs depth budget = some (p,t,ids,x,ls))
    (right : verify bs yf ys depth' budget' = some (q,u,other,y,more))
    (pos : x.entries[i]? = some r) :
    ∃ s k g a b ca cb, y.entries[i]? = some s ∧ publicEntry s = publicEntry r ∧
      ls[i]? = some (k,g) ∧ more[i]? = some (k,g) ∧ k.id = r.id ∧ k.cls = r.cls ∧
      (published t)[i]? = some g ∧ (published u)[i]? = some g ∧
      xs[i]? = some a ∧ ys[i]? = some b ∧
      EvidenceRead.read a = some ca ∧ EvidenceRead.read b = some cb ∧
      EvidenceWire.canonical ca = some a ∧ EvidenceWire.canonical cb = some b ∧
      ca.toExpected = x.ask r ∧ cb.toExpected = y.ask s ∧
      replayClaim p x.profile x.base a g = true ∧ replayClaim q y.profile y.base b g = true ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := shared hit left right
  obtain ⟨s,here,idEq,clsEq,goalEq,spanEq⟩ := pairAt hit pos
  obtain ⟨k,g,a,ca,line,name,kind,pub,raw,parsed,encoded,stamp,pass,truth⟩ := atPosition left pos
  obtain ⟨k',g',b,cb,line',_,_,_,raw',parsed',encoded',stamp',pass',_⟩ := atPosition right here
  cases Option.some.inj (line.symm.trans line')
  exact ⟨s,k,g,a,b,ca,cb,here,by simp only [publicEntry,idEq,clsEq,goalEq,spanEq],
    line,line',name,kind,pub,pub,raw,raw',parsed,parsed',encoded,encoded',stamp,stamp',pass,pass',truth⟩

#print axioms pairFacts
#print axioms pairAt
#print axioms shared
#print axioms bothAt
end Generated.Ofuda
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
