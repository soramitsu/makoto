import HostHeapUnwindSwitch

/-! Use the existing static round and its fixed point. A jump from
    the head may cross this loop, but cannot target its own head.
    The body can return to the invariant, leave, or jump farther. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Unwind
open Early (Fits Exits Back)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Allowed (r : Static.Round) (leave : Bool) : Nat → Static.St → Prop
  | 0,e => if leave then e ∈ r.leave else e ∈ r.back
  | d+1,e => (leave,d,e) ∈ r.outs

def Turn {obs : Obs} (n : Nat) (j : Job obs) (st : Static.St) (l : Raw.Loop)
    (r : Static.Round) :=
  ∃ a, Runs n j st l.head a ∧
    (∀ b d e, (b,d,e) ∈ a.exits → ∃ h, d = h+1 ∧ (b,h,e) ∈ r.outs) ∧
    ∀ v, a.next = some v →
      ∃ u b, Static.operand j.p j.f v l.cond = some (.Bool,u) ∧ Runs n j u l.body b ∧
        u ∈ r.leave ∧ (∀ e, b.next = some e → e ∈ r.back) ∧
        ∀ leave d e, (leave,d,e) ∈ b.exits → Allowed r leave d e

def pass (p : Schema.Program) (f : Func) (visit : Scan) (l : Raw.Loop) :=
  Static.round p f (fun st => visit st l.head) l.cond (fun st => visit st l.body)

def result (r : Static.Round) : Static.Out := ⟨Static.meet r.leave,r.outs⟩

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Static.Out} {xs ys rest : Block} {x : Window}
    {visit : Scan} {round : Static.Round}

theorem turn (sub : Sound n j visit) (ok : pass j.p j.f visit l st = some round) :
    Turn n j st l round := by
  simp only [pass,Static.round,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨a,head,_,deep,ok⟩ := ok
  have exits : ∀ b d e, (b,d,e) ∈ a.exits → ∃ h, d = h+1 ∧ (b,h,e) ∈ Static.outer a.exits := by
    intro b d e mem
    cases d with
    | zero => simpa using List.all_eq_true.mp deep _ mem
    | succ d => exact ⟨d,rfl,Static.ofOuter mem⟩
  split at ok
  · rename_i v next
    simp only [Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq,Prod.exists] at ok
    obtain ⟨_,u,tested,_,rfl,b,body,rfl⟩ := ok
    refine ⟨a,sub head,?_,?_⟩
    · intro flag d e mem
      obtain ⟨h,rfl,inside⟩ := exits flag d e mem
      exact ⟨h,rfl,List.mem_append.mpr (.inl inside)⟩
    intro w eq
    cases Option.some.inj (next.symm.trans eq)
    refine ⟨u,b,tested,sub body,by simp,?_,?_⟩
    · intro e h
      exact List.mem_append.mpr (.inl (by simp [h]))
    intro flag d e mem
    cases d with
    | succ d => exact List.mem_append.mpr (.inr (Static.ofOuter mem))
    | zero =>
      cases flag
      · exact List.mem_append.mpr (.inr (Static.ofHere mem))
      exact List.mem_cons_of_mem _ (Static.ofHere mem)
  · rename_i no
    cases Option.some.inj ok
    refine ⟨a,sub head,exits,?_⟩
    intro v eq
    exact (no v eq).elim

theorem fit {entries : List Static.St} (ready : Ready j st s) (mem : st ∈ entries) :
    Fits j (Static.meet entries) s := by
  obtain ⟨v,found,sub⟩ := Static.met (p := j.p) (f := j.f) mem
  exact ⟨v,found,ready.weaken sub⟩

#print axioms turn
#print axioms fit
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Unwind
