import WindowsDomainRecord

/-! Successful replay characterizes exactly the transcript of a complete
    check. Every admissible tuple has one row in its original position.
    The supplied grant and refusal lists pass the invocation verifier. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Domain
open Schema Raw.Full Invocation
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {bs : List UInt8} {q : Request} {limit : Nat} {k : Plan}
    {xs : Tuple} {ys : List Tuple} {es : List Evidence}

theorem replayIff : replay bs q limit es = some k ↔
    check bs q limit = some k ∧ record k q = some es := by
  simp only [replay,check,record,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq,fused]
  constructor
  · rintro ⟨k,built,_,⟨all,made⟩,_,rfl,rfl⟩
    exact ⟨⟨k,built,(),all,rfl⟩,made⟩
  rintro ⟨⟨k,built,_,all,rfl⟩,made⟩
  exact ⟨k,built,es,⟨all,made⟩,(),rfl,rfl⟩

theorem canRecord (all : ys.all (checkOne k q) = true) :
    ∃ es, ys.mapM (collect k q false) = some es := by
  induction ys with
  | nil => exact ⟨[],rfl⟩
  | cons x ys ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp all
    obtain ⟨es,more⟩ := ih tail
    change checkOne k q x = true at head
    simp only [checkOne,Option.any_eq_true] at head
    obtain ⟨a,hit,_⟩ := head
    have first : collect k q false x = some ⟨x,a.grant,a.refusal⟩ := by simp [collect,hit,guard]
    exact ⟨⟨x,a.grant,a.refusal⟩ :: es, by simp [more,first]⟩

theorem replayComplete (ok : check bs q limit = some k) :
    ∃ es, replay bs q limit es = some k := by
  obtain ⟨built,all⟩ := checked.mp ok
  obtain ⟨es,recorded⟩ := canRecord ((everyIff built).mpr all)
  exact ⟨es,replayIff.mpr ⟨ok,recorded⟩⟩

theorem replayed (ok : replay bs q limit es = some k) :
    es.map Evidence.args = k.inputs ∧ (es.map Evidence.args).Nodup ∧
      ∀ e ∈ es, ∃ a, Invocation.verify bs {q with args := e.args} e.grant e.refusal = some a := by
  obtain ⟨valid,made⟩ := replayIff.mp ok
  obtain ⟨built,all⟩ := checked.mp valid
  obtain ⟨_,_,unique,domain⟩ := inputsExact built
  obtain ⟨order,each⟩ := regular made
  refine ⟨order,order.symm ▸ unique,?_⟩
  intro e mem
  obtain ⟨a,hit,g,r⟩ := each e mem
  rw [sameRow built] at hit
  have inside : e.args ∈ k.inputs := order ▸ List.mem_map_of_mem mem
  obtain ⟨m,_⟩ := hasModel built
  obtain ⟨legal,bound⟩ := (domain m e.args).mp inside
  obtain ⟨c,regen,good⟩ := all m e.args legal bound
  cases Option.some.inj (hit.symm.trans regen)
  exact ⟨a,Invocation.verified.mpr ⟨hit,g,r,good⟩⟩

theorem replayedAt {m : Goal.Meaning} (ok : replay bs q limit es = some k)
    (admit : Static.Admissible k.core k.fn xs) (req : @Goal.Requires m k.core k.fn xs) :
    ∃ e ∈ es, e.args = xs ∧ (∀ d ∈ es, d.args = xs → d = e) ∧
      ∃ a, Invocation.verify bs {q with args := xs} e.grant e.refusal = some a := by
  have built := (checked.mp (replayIff.mp ok).1).1
  obtain ⟨order,_,each⟩ := replayed ok
  have mem := ((inputsExact built).2.2.2 m xs).mpr ⟨admit,req⟩
  rw [← order] at mem
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp mem
  refine ⟨e,found,rfl,?_,each e found⟩
  intro d inside same
  obtain ⟨a,left⟩ := each d inside
  obtain ⟨b,right⟩ := each e found
  rw [same] at left
  obtain ⟨h,g,r,_⟩ := Invocation.verified.mp left
  obtain ⟨j,u,v,_⟩ := Invocation.verified.mp right
  cases Option.some.inj (h.symm.trans j)
  exact Evidence.mk.injEq .. |>.mpr ⟨same,g.trans u.symm,r.trans v.symm⟩

#print axioms replayIff
#print axioms canRecord
#print axioms replayComplete
#print axioms replayed
#print axioms replayedAt
end Makoto.S1.Cooperative.Network.Typed.Fork.Domain
