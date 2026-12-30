import HostHeapStorageTurn

/-! Execute a loop under finite fuel. A break exits directly,
    a continue resumes at the next top without a synthetic pop,
    and a deeper jump is handed to the next enclosing loop. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
open Early (Fits Exits Back)
open Unwind (Jump Result Scan merged joined result Allowed)
open StaticVec (label)
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {j : Job obs} {st u v : Static.St} {k m h : Spine Window}
    {s t r : Memory obs} {tick at' n d i : Nat} {l : Raw.Loop}
    {a b : Static.Out} {xs ys rest : Block} {x : Window}
    {round : Static.Round}

theorem repeated (ok : Turn n j st l round)
    (back : ∀ e ∈ round.back, Static.Sub j.p j.f e st)
    (names : Named s) (ready : Ready j st s) (depth : j.saved.length + 1 + d ≤ j.b.depth)
    (le : d ≤ n) (room : Room j tick s d) (first : Bool) (k : Spine Window) :
    Early.Reach j d tick (.loop l .top first::k) s
      (Keep j (result round) k (Back j (Static.meet round.leave) k)) := by
  obtain ⟨a,head,escape,normal⟩ := ok
  induction d using Nat.strongRecOn generalizing tick s first with
  | ind d ih =>
    cases d
    · exact Early.Reach.zero
    rename_i d
    have space : Room j (tick+1) s d := by
      simp only [Room] at room ⊢
      constructor <;> omega
    have start := Lap.top (tick := tick) (first := first) (k := k) (l := l) ready
      (by have := space.1;omega)
    have reached := close head (show d ≤ n by omega) names ready (by omega)
      space (.loop l .head false::k)
    refine Early.Reach.one start rfl (Early.Reach.bind reached ?_)
    intro i z h input lt left headOut
    obtain ⟨stillNamed,headOut⟩ := headOut
    rcases headOut with ⟨b,v,e,mem,still,hop⟩|⟨rfl,v,eq,live⟩
    · obtain ⟨g,rfl,member⟩ := escape b v e mem
      exact Early.Reach.here left ⟨stillNamed,.inl ⟨b,g,e,member,still,
        fun target eq => hop target (by rw [Raw.unwind];exact eq)⟩⟩
    obtain ⟨u,b,tested,body,leave,fall,jumps⟩ := normal v eq
    obtain ⟨mid,q,_,names,typed,namedMid,stable,step⟩ := Storage.choose (l := l) stillNamed live tested z k
    have remaining : Room j z mid (d-i-1) := by
      simp only [Room,names] at left ⊢
      constructor <;> omega
    refine Early.Reach.before step stable ?_
    cases q with
    | false => exact Early.Reach.here remaining ⟨namedMid,.inr ⟨rfl,Unwind.fit typed leave⟩⟩
    | true =>
      have ran := close body (show d-i-1 ≤ n by omega) namedMid typed (by omega)
        remaining (.loop l .body false::k)
      refine Early.Reach.bind ran ?_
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
          exact Early.Reach.here paid ⟨lastNamed,.inl ⟨flag,g,e,route,still,
            fun target eq => hop target (by rw [Raw.unwind];exact eq)⟩⟩
        | zero =>
          cases flag
          · refine Early.Reach.before (hop (.loop l .top false::k) rfl time) rfl ?_
            exact ih _ (by omega) lastNamed (still.weaken (back e route)) (by omega) (by omega) roomAfter false
          exact Early.Reach.before (hop k rfl time) rfl
            (Early.Reach.here roomAfter ⟨lastNamed,.inr ⟨rfl,Unwind.fit still route⟩⟩)
      refine Early.Reach.before (Lap.back (k := k) (l := l) post) rfl ?_
      refine ih _ (by omega) lastNamed (post.weaken (back e (fall e found))) (by omega) (by omega) ?_ false
      simp only [Room] at paid ⊢
      constructor <;> omega

#print axioms repeated
end Makoto.S1.HostReserve.StaticBox.Lap.Nested.Storage
