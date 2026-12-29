import HostHeapEarlyScan

/-! Every successful scan reaches a checked return in the original
    window of the chosen arm or one of its enclosing blocks. -/
namespace Makoto.S1.HostReserve.StaticBox.Early
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st : Static.St} {a : Cost}
    {visit : Visit} {code : Block} {tail : List Block} {op : Schema.Operand}
    {arms : List SwitchArm}

theorem selected (sub : Sound p visit)
    (ok : (Fork.switched p (pending visit (code::tail)) f st op arms).map (·.2) = some a) :
    Choice p f st (.Switch op arms) code tail a ∧ a.draws ≤ a.ticks := by
  obtain ⟨⟨z,_⟩,ran,rfl⟩ := Option.map_eq_some_iff.mp ok
  have counted {f u body v c} (checked : pending visit (code::tail) f u body = some (v,c)) :
      Reaches p f u body (code::tail) c ∧ c.draws ≤ c.ticks := by
    obtain ⟨_,path,eq⟩ := Option.map_eq_some_iff.mp checked
    cases eq
    exact sub path
  obtain ⟨bound,actual⟩ := Fork.chosen (fun h => (counted h).2) ran
  refine ⟨?_,bound⟩
  intro obs s closed live o site loc
  obtain ⟨out,adv,arm,mid,post,cost,step,plan,solo,fixed,frame,body,_,time⟩ :=
    actual (s := s) closed live o site loc
  exact ⟨out,adv,arm,mid,cost,step,plan,solo,fixed,frame,(counted body).1,time⟩

theorem checked (sub : Sound p visit) (ok : step p visit f st tail code = some a) :
    Reaches p f st code tail a ∧ a.draws ≤ a.ticks := by
  unfold step at ok
  split at ok
  · cases tail with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨path,bound⟩ := sub ok
      exact ⟨resume path,bound⟩
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq,Bool.and_eq_true,List.isEmpty_iff,
      Across.exit,Option.isSome_iff_exists] at ok
    obtain ⟨_,⟨rfl,quiet,_,leave⟩,rfl⟩ := ok
    exact ⟨terminal quiet leave,by decide⟩
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists] at ok
    obtain ⟨_,quiet,ty,mid,check,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i eq
    cases eq
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,one,_,two,rfl⟩ := ok
    obtain ⟨left,bl⟩ := sub one
    obtain ⟨right,br⟩ := sub two
    exact ⟨branch (conditional quiet check left right),by simp only [Fork.bounds];omega⟩
  · obtain ⟨choice,limit⟩ := selected sub ok
    exact ⟨branch choice,limit⟩
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨u,c,edge,h,rest,rfl⟩ := ok
    rename_i stmt site loc xs _ _ _
    obtain ⟨action,limit⟩ := simpleStep (site := site) (loc := loc) sub edge
    obtain ⟨path,bound⟩ := sub rest
    exact ⟨prepend action path,Nat.add_le_add limit bound⟩

theorem scanned (p : Schema.Program) (n : Nat) : Sound p (scan p n) := by
  induction n with
  | zero => intro f st code tail a ok;contradiction
  | succ n ih => intro f st code tail a ok;exact checked ih ok

#print axioms selected
#print axioms checked
#print axioms scanned

end Makoto.S1.HostReserve.StaticBox.Early
