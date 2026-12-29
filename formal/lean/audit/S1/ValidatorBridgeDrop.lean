import ValidatorBridgeDropPath

/-! A checked explicit Drop retires exactly the owners of the value
    taken from the store. The E0923 no-linear test applies at every
    projection depth and through ranges. -/
namespace Makoto.S1.ValidatorBridge.Linearity.Drops
open Schema Raw.Full Raw.Full.Static
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Program} {f : Func} {t u : Ty} {st z : St} {q : Place}
  {n i k : Nat} {ts : List Ty}

def InScope (p : Program) (t : Ty) : Prop :=
  bounded p 64 t = true ∨ ∃ it, t = .Seq (.Int it)

theorem ghost {ok : List Proj → Proj → Option Nat → Bool} {pre r : List Proj} {it : IntTy}
    (path : follow p ok pre (.Seq (.Int it)) r = some t) : t = .Seq (.Int it) := by
  cases r with
  | nil => cases path; rfl
  | cons a r =>
    cases a <;> try simp [follow,fields,strip,Static.row] at path
    case Variant k =>
      cases r with
      | nil => simp [follow] at path
      | cons b r =>
        cases b <;> simp [follow,Static.payload,strip] at path

theorem base (closed : Closed p f) (types : place p f st q = some t) : InScope p t := by
  simp only [Static.place,Option.bind_eq_bind,Option.bind_eq_some_iff] at types
  obtain ⟨d,decl,path⟩ := types
  rcases Bool.or_eq_true_iff.mp (closed.locals _ _ decl) with small|spec
  · exact .inl (projection path small)
  unfold ghostSlot at spec
  split at spec <;> try contradiction
  rename_i it eq
  rw [eq] at path
  exact .inr ⟨it,ghost path⟩

theorem atSpot (closed : Closed p f) (types : spot p f st q = some t) : InScope p t := by
  unfold spot at types
  split at types
  · exact base closed types
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.exists] at types
    obtain ⟨_,first,u,_,shape,_,_,rfl⟩ := types
    rcases base closed first with small|⟨it,rfl⟩
    · exact .inl (show bounded p 63 u = true from element small shape)
    · simp [Static.row,strip] at shape

theorem admitted (closed : Closed p f) (types : spot p f st q = some t)
    (test : linear p 64 t = false) : Linearity.check p t = false := by
  rcases atSpot closed types with small|⟨it,rfl⟩
  · exact (agrees small).symm.trans test
  · apply Bool.eq_false_iff.mpr
    intro h
    rw [check_iff,unfoldLinear] at h
    simp [key,marked,peel] at h

variable {s : Store}

theorem extracted (model : Models p f st s) (ok : atomic p f st (.Drop q) = some z) :
    ∃ t v r, spot p f st q = some t ∧ linear p 64 t = false ∧
      Raw.Full.take s q false = some (v,r) ∧ Has p false t v := by
  simp only [atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Bool.not_eq_eq_eq_not,
    Bool.not_true] at ok
  obtain ⟨t,types,_,⟨safe,_,test⟩,ok⟩ := ok
  split at ok
  · rename_i root
    have one : solo q.proj = true := by rw [root]; rfl
    obtain ⟨v,_,pi,x,atV,_,go,here,_,good,_⟩ := complete' model (spotSingle types one) safe
    obtain ⟨w,write⟩ := writes (new := empty) (reads go)
    obtain ⟨r,store⟩ := stores (slotLt atV) w
    refine ⟨t,x,r,types,test,?_,good⟩
    simp [Raw.Full.take,partly,singleCut one,here,hasLive good,guard,write,store]
  · simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨_,gap,_⟩ := ok
    obtain ⟨v,r,took,good,_⟩ := takes model types safe gap
    exact ⟨t,v,r,types,test,took,good⟩

theorem correct (closed : Closed p f) (model : Models p f st s)
    (ok : atomic p f st (.Drop q) = some z) :
    ∃ t v r, spot p f st q = some t ∧ Linearity.check p t = false ∧
      Raw.Full.take s q false = some (v,r) ∧ Has p false t v ∧ v.every (unmarked p) = true ∧
      let final := {r with retired := v.owners ++ s.retired}
      perform f s (.Drop q) = .ok {data := final} ∧ Models p f z final := by
  obtain ⟨t,v,r,types,test,took,good⟩ := extracted model ok
  have no := admitted closed types test
  have safe : ¬Linear p t := by rw [← check_iff,no]; simp
  refine ⟨t,v,r,types,no,took,good,clear good safe,?_⟩
  have ran : perform f s (.Drop q) = .ok {data := {r with retired := v.owners ++ s.retired}} := by
    simp [perform,dropTakes,took,(takeCount 0 took).2,must]; rfl
  have next := atomicOk model ok
  rw [ran] at next
  exact ⟨ran,next.2.2⟩

#print axioms admitted
#print axioms correct
end Makoto.S1.ValidatorBridge.Linearity.Drops
