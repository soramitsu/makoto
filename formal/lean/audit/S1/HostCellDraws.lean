import HostCellPublish

/-! One heap oracle may serve ordinary allocations and shared wrappers.
    Box and Vec grants consume a prefix of the ordinary stock. A wrapper
    reuses a scheduler identity, so its grant contributes to the grant
    count but consumes no ordinary identity. Keep denied wrapper attempts
    in the ordered list of draw positions too. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Draws (o : Heap.Oracle) (s t : BoxOracle.State) (shared : List Nat) : Prop where
  mono : s.next ≤ t.next
  ordered : shared.Pairwise (· < ·)
  between : ∀ n ∈ shared, s.next ≤ n ∧ n < t.next
  account : ∃ issued, s.stock = issued ++ t.stock ∧
    BoxOracle.grants o t.next =
      BoxOracle.grants o s.next + issued.length + (shared.filter o).length

namespace Draws
variable {o : Heap.Oracle} {s t u : BoxOracle.State} {xs ys : List Nat}
  {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q z : Node obs}
  {ctrl : Raw.Config Raw.Window} {site dst callee src : Nat} {h : SharedCells.Handle}

theorem distinct (run : Draws o s t xs) : xs.Nodup :=
  run.ordered.imp (fun lt => Nat.ne_of_lt lt)

theorem trans (left : Draws o s t xs) (right : Draws o t u ys) :
    Draws o s u (xs ++ ys) := by
  refine ⟨Nat.le_trans left.mono right.mono,
    List.pairwise_append.mpr ⟨left.ordered,right.ordered,?_⟩,?_,?_⟩
  · exact fun a x b y => Nat.lt_of_lt_of_le (left.between a x).2 (right.between b y).1
  · intro n mem
    rcases List.mem_append.mp mem with x|y
    · exact ⟨(left.between n x).1,Nat.lt_of_lt_of_le (left.between n x).2 right.mono⟩
    · exact ⟨Nat.le_trans left.mono (right.between n y).1,(right.between n y).2⟩
  · obtain ⟨a,prior,first⟩ := left.account
    obtain ⟨b,later,second⟩ := right.account
    refine ⟨a ++ b,by rw [prior,later,List.append_assoc],?_⟩
    rw [List.filter_append,List.length_append,List.length_append]
    omega

theorem ordinary (run : BoxOracle.Flow o s t) : Draws o s t [] := by
  exact ⟨run.1,by simp,by simp,by simpa using run.2⟩

theorem unchanged (cursor : t.next = s.next) (stock : t.stock = s.stock) :
    Draws o s t [] :=
  ordinary ⟨Nat.le_of_eq cursor.symm,[],by simp [stock],by simp [cursor]⟩

theorem wrapper (cursor : t.next = s.next+1) (stock : t.stock = s.stock) :
    Draws o s t [s.next] := by
  refine ⟨by omega,List.pairwise_singleton _ _,by simp [cursor],[],by simp [stock],?_⟩
  cases bit : o s.next <;> simp [cursor,BoxOracle.grants,bit]

theorem publishedFrame :
    Draws o (HostBox.box q.data) (HostBox.box (published o q ctrl dst src h).data)
      [q.data.next] := wrapper rfl rfl

theorem publication (step : publish p b o q site dst callee src h = some z) :
    Draws o (HostBox.box q.data) (HostBox.box z.data) [q.data.next] := by
  obtain ⟨next,_,_,_,_,_,rfl⟩ := publishExact step
  exact publishedFrame

variable {C : Type} {cur : Raw.Cursor C} {f : Func} {stack : Raw.Spine C}
  {state : HostBox.Memory obs} {d : HostBox.Change obs} {n : Nat} {c : Raw.Config C}
  {out : Answer C (HostBox.Memory obs) Raw.Full.Value}

theorem effect (ok : effectAt cur (HostReserve.engine obs o) p f state stack = .ok d) :
    Draws o (HostBox.box state) (HostBox.box d.data) [] :=
  ordinary (HostReserve.effectFlow ok)

theorem driven (ok : drive cur (HostReserve.engine obs o) p f b n c state = .success out) :
    Draws o (HostBox.box state) (HostBox.box out.memory) [] :=
  ordinary (HostReserve.driveFlow ok)

/-- Ordinary grant accounting holds exactly when every shared attempt
    in the interval was refused. A successful wrapper cannot be hidden
    by choosing different names for the ordinary prefix. -/
theorem ordinaryIff (run : Draws o s t xs) :
    BoxOracle.Flow o s t ↔ ∀ n ∈ xs, o n = false := by
  obtain ⟨issued,stock,count⟩ := run.account
  constructor
  · rintro ⟨_,other,stock',count'⟩
    have eq := congrArg List.length (stock.symm.trans stock')
    simp only [List.length_append] at eq
    have none : xs.filter o = [] := List.length_eq_zero_iff.mp (by omega)
    intro n mem
    exact Bool.not_eq_true _ |>.mp (List.filter_eq_nil_iff.mp none n mem)
  · intro refused
    have none : xs.filter o = [] := List.filter_eq_nil_iff.mpr
      (fun n mem => by simp [refused n mem])
    exact ⟨run.mono,issued,stock,by simpa [none] using count⟩

/-- A complete composition across two publication sites and an
    arbitrary ordinary segment between them. -/
theorem pair {before after : BoxOracle.State} {r w : Node obs}
    {site' dst' callee' src' : Nat} {h' : SharedCells.Handle}
    (prior : BoxOracle.Flow o before (HostBox.box q.data))
    (first : publish p b o q site dst callee src h = some z)
    (middle : BoxOracle.Flow o (HostBox.box z.data) (HostBox.box r.data))
    (second : publish p b o r site' dst' callee' src' h' = some w)
    (later : BoxOracle.Flow o (HostBox.box w.data) after) :
    Draws o before after [q.data.next,r.data.next] :=
  ((((ordinary prior).trans (publication first)).trans (ordinary middle)).trans
    (publication second)).trans (ordinary later)

#print axioms trans
#print axioms publication
#print axioms effect
#print axioms driven
#print axioms ordinaryIff
#print axioms pair
end Draws
end Makoto.S1.HostLive.StaticFlow.CellStep
