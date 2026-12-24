import LoanCounterSafety

/-! Derive the local rules from typed scalar slots, the decoded graph
and the concrete call plans. An iteration may choose any legal order. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Loop
open Fixture (Row)
open CoreVC.Native.Example.CheckedMixed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

variable {p : Schema.Program} {o : Schedule} {ord : Sequence.Orders}
  {s : Frame} {n i k : Nat} {x y u v : Row}

theorem same_op (link : Corresponds p prog) (op : Op) :
    applyOp p ord s op = applyOp merged ord s op := by
  cases op <;> try rfl
  · simp only [applyOp,suspendedStep,link.loans,link.calls,linked.loans,linked.calls]
  · simp only [applyOp,suspendedExit,link.loans,link.calls,linked.loans,linked.calls]

theorem same_block (link : Corresponds p prog) (ops : List Op) :
    block p ord ops s = block merged ord ops s := by
  have f : applyOp p ord = applyOp merged ord := funext fun _ => funext (same_op link)
  simp only [block,f]

/-- The original input is live, conservation holds, and the final
dispatch's result is invariant under each nested call. -/
def Inv (n : Nat) (final : Value) (i k : Nat) (s : Frame) :=
  n ≤ 255 ∧ i+k = n ∧ s 0 = some (.num .u8 n) ∧
  ∃ a b c d, Live s k i (rows a b c d) ∧ written a b c d = final

def Post (n : Nat) (final : Value) (r : Answer) :=
  observe r = (.num .u16 n,some final,n) ∧
  r.frame 0 = some (.num .u8 n) ∧ r.frame 2 = some (.num .u8 0) ∧
  r.frame 3 = some (.num .u16 n) ∧ r.frame 4 = some (.scalar (.flag false))

theorem rules (link : Corresponds p prog) (n : Nat) (final : Value) :
    Obligations p code (Inv n final) (Post n final) := by
  intro i k s inv order legal
  obtain ⟨fit,eq,arg,a,b,c,d,live,rfl⟩ := inv
  apply (wp_iff _).mpr
  rw [same_block link,test _ _ live]
  refine ⟨_,rfl,?_⟩
  cases k with
  | zero =>
    simp only [Nat.add_zero] at eq
    subst i
    refine ⟨rfl,(wp_iff _).mpr ?_⟩
    rw [same_block link]
    refine ⟨_,finish (keep live false) legal,.num .u16 n,live.2.2,?_⟩
    exact ⟨rfl,arg,live.2.1,live.2.2,rfl⟩
  | succ k =>
    refine ⟨rfl,(wp_iff _).mpr ?_⟩
    rw [same_block link]
    refine ⟨_,iterate (keep live true) (by omega) legal,fit,by omega,arg,
      a,b,Dispatch.postLeft b c,Dispatch.postRight b d,?_,rfl⟩
    exact (stable ..).1

theorem entry (link : Corresponds p prog) (fit : n ≤ 255) (ord : Sequence.Orders)
    (x y u v : Row) :
    ∃ s, block p ord code.setup (argument n (rows x y u v)) = some s ∧
      Inv n (written x y u v) 0 n s := by
  rw [same_block link]
  exact ⟨_,rfl,fit,Nat.zero_add _,rfl,x,y,u,v,⟨rfl,rfl,rfl⟩,rfl⟩

theorem certified (link : Corresponds p prog) (parsed : program p = some code)
    (fit : n ≤ 255) (legal : Legal o) (x y u v : Row) :
    ∃ r, Post n (written x y u v) r ∧
      ∀ fuel, run p o fuel n (rows x y u v) = if n < fuel then some r else none := by
  obtain ⟨s,init,live⟩ := entry link fit (o 0) x y u v
  obtain ⟨r,final,_,exec⟩ := total_wp (rules link n _) live legal
  have ok : n < 256 := by omega
  exact ⟨r,final,fun fuel => by
    simp only [run,parsed,guard,ok,if_true,pure,bind,Option.bind_some,init,exec]⟩

/-- At every reachable guard the original contract and the remaining
work hold. Changing all future writeback orders cannot change the
observable answer. -/
theorem resume (link : Corresponds p prog) (dom : n ≤ 255) {start : Frame}
    (init : block p ord code.setup (argument n (rows x y u v)) = some start)
    (path : Reached p code start i s) :
    ∃ k, Inv n (written x y u v) i k s ∧ ∀ future, Legal future →
      ∀ fuel, (cycle p code future fuel i s).map observe =
        if k < fuel then some (.num .u16 n,some (written x y u v),n) else none := by
  obtain ⟨a,eq,initial⟩ := entry link dom ord x y u v
  rw [init] at eq
  cases eq
  obtain ⟨k,_,live⟩ := invariant_at (rules link _ _) initial path
  refine ⟨k,live,?_⟩
  intro future legal fuel
  obtain ⟨r,post,_,exec⟩ := total_wp (rules link _ _) live legal
  rw [exec]
  split
  · exact congrArg some post.1
  · rfl

theorem source :
    Windows.CoreBytes.Projected raw Schema.decode merged ∧
    ∀ p, Windows.CoreBytes.Projected raw Schema.decode p →
      ∀ n : Nat, n ≤ 255 → ∀ x y u v,
        (∃ t j w, Execution p n x y u v t j w) ∧
        ∀ o, Legal o →
          Post n (written x y u v) (answer n x y u v) ∧
          ∀ fuel, run p o fuel n (rows x y u v) =
            if n < fuel then some (answer n x y u v) else none := by
  refine ⟨projected,?_⟩
  intro p read n fit x y u v
  cases projected.unique read
  refine ⟨execute linked (by omega) _ _ _ _,fun o legal => ?_⟩
  obtain ⟨r,post,all⟩ := certified linked actual_code fit legal x y u v
  have h := all (n+1)
  rw [direct fit legal] at h
  have eq : answer n x y u v = r := by simpa using h
  exact ⟨eq.symm ▸ post,fun _ => direct fit legal _ _ _ _ _⟩

#print axioms rules
#print axioms certified
#print axioms resume
#print axioms source
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Loop
