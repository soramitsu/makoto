import HostHeapBorrowBranch

/-! Checked loop heads, fallthrough and pending jumps all carry the
    active label invariant even when the loop makes recursive calls. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open Storage (Named Valid Keep)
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

theorem repeated (ok : Turn n j st l round)
    (back : ∀ e ∈ round.back, Static.Sub j.p j.f e st)
    (names : Named s) (ready : Ready j st s) (depth : j.saved.length + 1 + d ≤ j.b.depth)
    (le : d ≤ n) (room : Room j tick s d) (first : Bool) (k : Spine Window) :
    Reach j d tick (.loop l .top first::k) s
      (Keep j (result round) k (Back j (Static.meet round.leave) k)) := by
  obtain ⟨a,head,escape,normal⟩ := ok
  induction d using Nat.strongRecOn generalizing tick s first with
  | ind d ih =>
    cases d
    · exact Reach.zero
    rename_i d
    have space : Room j (tick+1) s d := by
      simp only [Room] at room ⊢
      constructor <;> omega
    have start := Lap.top (tick := tick) (first := first) (k := k) (l := l) ready
      (by have := space.1;omega)
    have reached := close head (show d ≤ n by omega) names ready (by omega)
      space (.loop l .head false::k)
    refine Reach.one start rfl (Reach.bind reached ?_)
    intro i z h input lt left headOut
    obtain ⟨stillNamed,headOut⟩ := headOut
    rcases headOut with ⟨b,v,e,mem,still,hop⟩|⟨rfl,v,eq,live⟩
    · obtain ⟨g,rfl,member⟩ := escape b v e mem
      exact Reach.here left ⟨stillNamed,.inl ⟨b,g,e,member,still,
        fun target eq => hop target (by rw [Raw.unwind];exact eq)⟩⟩
    obtain ⟨u,b,tested,body,leave,fall,jumps⟩ := normal v eq
    obtain ⟨mid,q,_,names,typed,namedMid,stable,step⟩ := Storage.choose (l := l) stillNamed live tested z k
    have remaining : Room j z mid (d-i-1) := by
      simp only [Room,names] at left ⊢
      constructor <;> omega
    refine Reach.before step stable ?_
    cases q with
    | false => exact Reach.here remaining ⟨namedMid,.inr ⟨rfl,Unwind.fit typed leave⟩⟩
    | true =>
      have ran := close body (show d-i-1 ≤ n by omega) namedMid typed (by omega)
        remaining (.loop l .body false::k)
      refine Reach.bind ran ?_
      intro m final stack last shorter paid bodyOut
      have time : final < j.b.steps := by have := paid.1;omega
      have roomAfter : Room j (final+1) last (d-i-1-m-1) := by
        simp only [Room] at paid ⊢
        constructor <;> omega
      obtain ⟨lastNamed,bodyOut⟩ := bodyOut
      rcases bodyOut with ⟨flag,g,e,mem,still,hop⟩|⟨rfl,e,found,post⟩
      · have route := jumps flag g e mem
        cases g with
        | succ g =>
          exact Reach.here paid ⟨lastNamed,.inl ⟨flag,g,e,route,still,
            fun target eq => hop target (by rw [Raw.unwind];exact eq)⟩⟩
        | zero =>
          cases flag
          · refine Reach.before (hop (.loop l .top false::k) rfl time) rfl ?_
            exact ih _ (by omega) lastNamed (still.weaken (back e route)) (by omega) (by omega) roomAfter false
          exact Reach.before (hop k rfl time) rfl
            (Reach.here roomAfter ⟨lastNamed,.inr ⟨rfl,Unwind.fit still route⟩⟩)
      refine Reach.before (Lap.back (k := k) (l := l) post) rfl ?_
      refine ih _ (by omega) lastNamed (post.weaken (back e (fall e found))) (by omega) (by omega) ?_ false
      simp only [Room] at paid ⊢
      constructor <;> omega

#print axioms turn
#print axioms repeated
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Borrow
