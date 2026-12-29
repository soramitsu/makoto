import HostMixedRename

/-! Every enabled transition and every refusal is preserved
    by transport, including both spawn choices and a failed lock. -/
namespace Makoto.S1.Tasks.Transport
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {Q P V F : Type} {m : Machine Q V F} {d : Machine P V F}
    {r : Pool Q V} {i t : Nat} {q : Q} {src dst : State Q V F}
    {z : State P V F} {a : Action Q V F} {f : Q → P}


variable [DecidableEq V]

theorem forward (h : Agrees f m d) (go : Fire m r i t a dst) :
    Fire d (pool f r) i t (action f a) (state f dst) := by
  cases go with
  | next =>
    simp only [action,state,Pool.resume,pool,augment,Option.map_some,thread]
    exact .next
  | host ok =>
    simp only [action,state,Pool.resume,pool,augment,Option.map_some,thread]
    exact .host ok
  | fault => exact .fault
  | exit yes => exact .exit yes
  | finish no =>
    simp only [action,state,pool,augment,Option.map_some,thread]
    exact .finish no
  | spawnNo =>
    simp only [action,state,Pool.resume,pool,augment,Option.map_some,thread]
    exact .spawnNo
  | spawnYes =>
    simp only [action,state,Pool.resume,pool,extendJobs,augment,Option.map_some,thread]
    exact .spawnYes
  | join found =>
    have child := (done (f := f) (r := r)).mpr found
    simp only [action,state,Pool.resume,pool,augment,Option.map_some,Option.map_none,thread]
    exact .join child
  | newCell =>
    simp only [action,state,Pool.resume,pool,augment,Option.map_some,thread]
    exact .newCell
  | intoInner found =>
    simp only [action,state,Pool.resume,Pool.replaceCell,pool,augment,Option.map_some,thread]
    exact .intoInner found
  | withLock found ran =>
    simp only [action,state,Pool.resume,Pool.replaceCell,pool,augment,Option.map_some,thread]
    exact .withLock found ran
  | lockFault found ran => exact .lockFault found ran
  | @atomic j tag op old found =>
    have step := Tasks.Fire.atomic (m := d) (r := pool f r) (i := i) (tag := t)
      (op := atomic f op) (j := j) (t := tag) (old := old) found
    simpa only [action,state,Pool.resume,Pool.replaceCell,pool,augment,Option.map_some,thread,
      h.wrap,commit] using step


theorem backward (h : Agrees f m d) (go : Fire d (pool f r) i t (action f a) z) :
    ∃ dst, Fire m r i t a dst ∧ state f dst = z := by
  cases a <;> cases go
  case next => refine ⟨_,.next,?_⟩; simp only [state,Pool.resume,pool,augment,Option.map_some,thread]
  case host ok =>
    refine ⟨_,.host ok,?_⟩
    simp only [state,Pool.resume,pool,augment,Option.map_some,thread,Function.comp_apply]
  case fault => exact ⟨_,.fault,rfl⟩
  case exit yes => exact ⟨_,.exit yes,rfl⟩
  case finish no =>
    refine ⟨_,.finish no,?_⟩
    simp only [state,pool,augment,Option.map_some,thread]
  case spawnNo =>
    refine ⟨_,.spawnNo,?_⟩
    simp only [state,Pool.resume,pool,augment,Option.map_some,thread,Function.comp_apply]
  case spawnYes =>
    refine ⟨_,.spawnYes,?_⟩
    simp only [state,Pool.resume,pool,extendJobs,augment,Option.map_some,thread,Function.comp_apply]
    rfl
  case join found =>
    refine ⟨_,.join (done.mp found),?_⟩
    simp only [state,Pool.resume,pool,augment,Option.map_some,Option.map_none,thread,Function.comp_apply]
  case newCell =>
    refine ⟨_,.newCell,?_⟩
    simp only [state,Pool.resume,pool,augment,Option.map_some,thread,Function.comp_apply]
  case intoInner found =>
    refine ⟨_,.intoInner found,?_⟩
    simp only [state,Pool.resume,Pool.replaceCell,pool,augment,Option.map_some,thread,Function.comp_apply]
  case withLock found ran =>
    refine ⟨_,.withLock found ran,?_⟩
    simp only [state,Pool.resume,Pool.replaceCell,pool,augment,Option.map_some,thread,Function.comp_apply]
  case lockFault found ran => exact ⟨_,.lockFault found ran,rfl⟩
  case atomic found =>
    refine ⟨_,.atomic found,?_⟩
    simp only [state,Pool.resume,Pool.replaceCell,pool,augment,Option.map_some,thread,h.wrap,commit]

#print axioms forward
#print axioms backward
end Makoto.S1.Tasks.Transport
