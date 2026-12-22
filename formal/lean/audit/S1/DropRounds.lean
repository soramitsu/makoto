import DropCases

/-! A successful replacement in the inner loop is followed by a
continue to the outer loop. The other arm exits both loops. The
replacement can repeat any number of times before the borrowed
root is returned to its caller. -/
namespace Makoto.S1.Drops.Cases

def replace : Body :=
  .seq (.act (.checked (step layout left .release)))
    (.seq (.act (.checked (step layout left .install))) (.cont 1))

def repeatBody (test : Store → Bool) : Body := .branch test replace (.brk 1)

def loop (c : Body) : Body := .loop (Models layout full) (measureOrder fun _ => 0) c

def nested (test : Store → Bool) : Body :=
  .seq (loop (loop (repeatBody test))) (.ret fun _ => ())

theorem replacement : Checks layout full replace (one (.cont 1) full) := by
  have take := atom (layout := layout) (h := full) (p := left) (action := .release)
    (by decide)
  have put := atom (layout := layout) (h := after full left .release)
    (p := left) (action := .install) (by decide)
  have proof := take.seq rfl (put.seq rfl (cont (n := 1)))
  have eq : after (after full left .release) left .install = full := by decide
  rw [eq] at proof
  have result : seq (one .next (after full left .release))
      (seq (one .next full) (one (.cont 1) full)) = one (.cont 1) full := by
    funext x
    by_cases e : x = .next <;> simp [one,seq,join,e]
  rw [result] at proof
  exact proof

def destinations (d : Nat) : Exits := branch (one (.cont d) full) (one (.brk d) full)

private theorem jumps {s : Store} {x : Flow Unit} {d : Nat}
    (out : Summary layout (destinations d) s x) :
    (x = .brk d ∨ x = .cont d) ∧ Models layout full s := by
  by_cases b : x = .brk d
  · subst x
    simpa [Summary,At,destinations,branch,one,join] using out
  by_cases c : x = .cont d
  · subst x
    simpa [Summary,At,destinations,branch,one,join] using out
  simp [Summary,At,destinations,branch,one,join,b,c] at out

theorem nested_checked (test : Store → Bool) :
    Checks layout full (nested test) (one (.ret ()) full) := by
  have arms : Checks layout full (repeatBody test) (destinations 1) :=
    Checks.branch test replacement brk
  have inner : Checks layout full (loop (repeatBody test)) (destinations 0) := by
    apply arms.loop
    intro s x out
    obtain ⟨rfl | rfl,valid⟩ := jumps out <;>
      exact ⟨full,by decide,valid⟩
  have outer : Checks layout full (loop (loop (repeatBody test))) (one .next full) := by
    apply inner.loop
    intro s x out
    obtain ⟨rfl | rfl,valid⟩ := jumps out <;>
      exact ⟨full,by decide,valid⟩
  have result := outer.seq rfl exit
  have eq : seq (one .next full) (one (.ret ()) full) = one (.ret ()) full := by
    funext x
    by_cases e : x = .next <;> simp [one,seq,join,e]
  rw [eq] at result
  exact result

theorem nested_safe {test : Store → Bool} {s : Store} {x : Flow Unit} {g : Prop}
    (run : Run (program layout full (nested test) (fun _ => false))
      (nested test) initial s x g) :
    g ∧ (x = .cut ∨ x = .ret () ∧ Settled layout (fun _ => false) s) := by
  refine safe (nested_checked test) ?_ initialized run
  intro y k reached
  simp [one] at reached
  obtain ⟨rfl,rfl⟩ := reached
  exact ⟨rfl,by decide⟩

end Makoto.S1.Drops.Cases
