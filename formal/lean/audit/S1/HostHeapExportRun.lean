import HostHeapExportFinish

/-! Each ordinary step charges one tick. The only way to exhaust
    fresh names is to exhaust at least that much evaluator fuel. -/
namespace Makoto.S1.HostReserve.Shared.Export
open Schema Raw Full Raw.Full.SharedHeap
open Alias (Receipt)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
open Alias (point)

variable {p : Schema.Program} {f : Func} {a : Interface} {o : Heap.Oracle}
    {args : List Full.Value} {base count fid tick site cost : Nat} {r z : Inventory} {s : State}
    {op : StmtKind} {u : Pending} {x y : Window} {sp : Span} {code : Block}

theorem proceed (h : Header p f a) (good : Static.Admissible p f args)
    (inv : Aligned p f a o args base r s)
    (pos : machine.rest x = ⟨op,site,sp⟩::code)
    (found : machine.fetch x = some (⟨op,site,sp⟩,y))
    (ok : transition p f a r op = some z)
    (after : ∀ t, Aligned p f a o args base z t →
      Run p f a o args base u count (point fid y [] (tick+1)) t cost) :
    Run p f a o args base u count (point fid x [] tick) s (cost+1) := by
  intro b fuel room
  cases fuel with
  | zero => exact ⟨rfl,.inr (Nat.succ_pos _)⟩
  | succ k =>
    obtain ⟨t,eff,next,paid,enough,planned,notSwitch,notReturn⟩ :=
      progress (site := site) (loc := sp) h good inv (by omega) ok
    have valid : Full.valid (engine a o) p f s t := by
      unfold Full.valid
      rw [books,books]
      exact ⟨next.left.shaped h good,(effectKept inv.good eff).2,next.good.owners,paid⟩
    have reply : effectAt machine (engine a o) p f s (point fid x [] tick).live.stack =
        .ok {data := t} := by
      change effectAt machine (engine a o) p f s [.block x] = _
      rw [effectAt,found]
      change perform a o p f s op = _
      cases op <;> first | exact (notReturn _ rfl).elim | simp only [perform,eff]
    rw [drive]
    by_cases short : b.steps ≤ tick
    · have spent' : spent machine b (point fid x [] tick) = true := by simp [spent,point,found,short]
      rw [if_pos spent']
      exact ⟨rfl,.inl (by change b.steps < tick+(cost+1);omega)⟩
    have free : spent machine b (point fid x [] tick) = false := by simp [spent,point,found,short]
    have event : step machine p b {} (point fid x [] tick) =
        ⟨.next,.running,point fid y [] (tick+1)⟩ := by
      rw [Static.fetched' (k := []) rfl found (Nat.lt_of_not_ge short) rfl,planned]
      rfl
    have choice : ({} : Advice) ∈ Full.policy.choices (erase machine (point fid x [] tick)) := by
      simp only [Full.policy,point,erase,eraseFrame,List.map_cons,eraseCont,pos]
      cases op <;> first | exact (notSwitch _ _ rfl).elim | simp
    simp only [free,Bool.false_eq_true,if_false,reply,valid.1,if_true,event]
    have rest := after t next b k (by omega)
    cases ran : drive machine (engine a o) p f b k (point fid y [] (tick+1)) t with
    | rejected why site count =>
      rw [ran] at rest
      refine ⟨rest.1,?_⟩
      have more := rest.2
      simp only [point] at more ⊢
      omega
    | success out =>
      rw [ran] at rest
      obtain ⟨⟨allowed,control,size,final,cuts,cut,all⟩,time,length,
        earlier,draws,gone,empty,issued,tail,hist,witnesses⟩ := rest
      refine ⟨⟨⟨choice,?_⟩,?_,congrArg Nat.succ size,Full.ended valid final,t::cuts,?_,?_⟩,
        ?_,congrArg Nat.succ length,earlier,draws,gone,empty,issued,t::tail,?_,?_⟩
      · simp only [event]
        exact fun _ => allowed
      · simp [run,event,continuing,control]
      · exact congrArg (t::·) cut
      · intro v mem
        rcases List.mem_cons.mp mem with rfl|inside
        · exact valid
        exact Full.composed valid (all v inside)
      · change out.state.ticks = tick+(cost+1)
        change out.state.ticks = tick+1+cost at time
        omega
      · exact congrArg (t::·) hist
      intro v mem
      rcases List.mem_cons.mp mem with rfl|inside
      · exact ⟨z,next⟩
      exact witnesses v inside

theorem execute (h : Header p f a) (good : Static.Admissible p f args)
    (inv : Aligned p f a o args base r s) (pos : machine.rest x = code)
    (ok : scan p f a r code = some (u,count)) :
    Run p f a o args base u count (point fid x [] tick) s code.length := by
  induction code generalizing x tick r s with
  | nil => contradiction
  | cons stmt tail ih =>
    obtain ⟨op,site,sp⟩ := stmt
    obtain ⟨y,found,more⟩ := StaticBox.Series.head pos
    rw [scan] at ok
    split at ok
    · rename_i empty
      rw [List.isEmpty_iff.mp empty] at pos ⊢
      exact finish h good inv pos found ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨z,checked,later⟩ := ok
    exact proceed h good inv pos found checked fun t valid => ih valid more later

#print axioms proceed
#print axioms execute
end Makoto.S1.HostReserve.Shared.Export
