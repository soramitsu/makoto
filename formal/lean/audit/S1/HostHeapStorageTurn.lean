import HostHeapStorageBranch

/-! Establish storage preservation for both parts of the static
    loop round. This includes exits crossing a loop head. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Turn {obs : Obs} (n : Nat) (j : Job obs) (st : Static.St) (l : Raw.Loop)
    (r : Static.Round) :=
  ∃ a, Runs n j st l.head a ∧
    (∀ b d e, (b,d,e) ∈ a.exits → ∃ h, d = h+1 ∧ (b,h,e) ∈ r.outs) ∧
    ∀ v, a.next = some v →
      ∃ u b, Static.operand j.p j.f v l.cond = some (.Bool,u) ∧ Runs n j u l.body b ∧
        u ∈ r.leave ∧ (∀ e, b.next = some e → e ∈ r.back) ∧
        ∀ leave d e, (leave,d,e) ∈ b.exits → Allowed r leave d e

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Static.Out} {xs ys rest : Block} {x : Window}
    {visit : Unwind.Scan} {round : Static.Round}

theorem turn (sub : Sound n j visit) (ok : Unwind.pass j.p j.f visit l st = some round) :
    Turn n j st l round := by
  simp only [Unwind.pass,Static.round,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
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

theorem choose (names : Named s) (ok : Ready j st s) (check : Static.operand j.p j.f st l.cond = some (.Bool,u))
    (tick : Nat) (k : Spine Window) :
    ∃ (t : Memory obs) (q : Bool), t.next = s.next ∧ t.stock = s.stock ∧ Ready j u t ∧ Named t ∧ Layer.Kept s t ∧
      j.path 1 tick (.loop l .head false::k) s tick (next l k q) t := by
  obtain ⟨q,out,ran,model⟩ := Static.branchOk ok.frame.model check
  have post := ok.frame.put (Calls.declaredParts ok.declared).2.1 model (ok.frame.tickets.branch ran)
  have fixed : Calls.Fixed j.p j.f s.host.calls.live.store out :=
    fun _ _ _ _ => Calls.insideStays (f := j.f) (k := .If l.cond [] [])
      (d := {data := out,advice := {condition := q}}) (by simp [Calls.whole]) ran
  have frame := ok.write post fixed 0 s.stock
  refine ⟨put s 0 s.stock out,q,rfl,rfl,frame,branched names ran,rfl,?_⟩
  apply advance (mark := if q then .enter else .next) (a := {condition := q}) frame
  · change HostBox.ordinary s ((Machine.engine obs).branch
      ⟨s.host.calls,s.host.world,s.host.tape⟩ l.cond) = _
    simp only [Machine.engine,Calls.branch,Calls.condStill check,ran]
    rfl
  cases q <;> rfl

#print axioms turn
#print axioms choose
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
