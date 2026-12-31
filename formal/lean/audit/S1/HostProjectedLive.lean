import HostProjectedGuards

/-! Transport the finite guard check along arbitrary live raw prefixes,
    independently of the allocation choices. The guard at the next site
    is valid even for a prefix followed by budget exhaustion. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open StaticBox.Lap.Nested
open StaticBox HostBox
variable {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs}
    {site fuel tick fid : Nat} {loc : Schema.Span} {x next : Window}
    {bytes : List UInt8} {code : Block}

theorem guarded {n : Nat} {endAt : Config Window}
    (decl : Calls.declared p f = true)
    (checked : scan p f st code = true) (h : Context p f a st m)
    (pos : machine.rest x = code) (stock : n < m.stock.length)
    (room : tick+n < a.budget.steps)
    (checkedInputs : guards p code m = true)
    (path : Live machine (engine obs a.oracle) p f a.budget n
      (Across.point a.fid x [] [] tick) m endAt z)
    (slot : code[n]? = some ⟨k,site,loc⟩) : ¬ BadIndex z k := by
  intro bad
  induction n generalizing code x m st tick with
  | zero =>
    cases path
    cases code with
    | nil => contradiction
    | cons stmt tail =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at slot
      subst stmt
      rw [guards] at checkedInputs
      exact inside (Bool.and_eq_true_iff.mp checkedInputs).1 bad
  | succ n ih =>
    cases code with
    | nil => contradiction
    | cons stmt tail =>
      rw [List.getElem?_cons_succ] at slot
      have left : (tail.any fun a => bound a.kind) = true := by
        refine List.any_eq_true.mpr ⟨_,List.mem_of_getElem? slot,?_⟩
        obtain ⟨_,_,_,rfl,_⟩ := bad
        rfl
      obtain ⟨op,i,sp⟩ := stmt
      obtain ⟨w,found,rest⟩ := Series.head pos
      cases tail with
      | nil => contradiction
      | cons item tail =>
        rw [scan] at checked
        split at checked <;> try contradiction
        rename_i u valid
        cases path with
        | more go path =>
          have event := go.1
          simp only [Across.point,effectAt,found] at event
          change perform a.oracle p m op = .ok _ at event
          rcases h.act decl (by omega) valid i sp with
            ⟨_,reject⟩|⟨out,ran,after,plan⟩
          · rw [event] at reject
            contradiction
          rw [ran] at event
          cases event
          have next := later valid checkedInputs left ran
          obtain ⟨used,_,state,_⟩ := resume (tick := tick) after found (by omega) ran plan a.fid 0
          dsimp only at path
          rw [state] at path
          exact ih (tick := tick+1) checked after rest (by omega) (by omega) next path slot

#print axioms guarded
end Makoto.S1.HostReserve.Projected
