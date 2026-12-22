import OpenCoreTrace
import OpenCoreLedger

namespace Makoto.S1.CoreVC.Native.OpenCore
open Bridge
open Machine (Config Label step Prefix Finishes Safe)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
/-- Observe the returned value and frame through S1 itself. -/
def Returns (p : Schema.Program) (i : Nat) (xs : List Int) (c : Config) (u : State) (v : Result) :=
  Machine.Total p c u ∧
    ∃ g, Makoto.S1.Run (translate p xs) (execute p i xs) c ⟨[],u⟩ (.ret v) g ∧ g ∧
      ∀ d x, Observed p i c d x → x ≠ .cut → d = ⟨[],u⟩ ∧ x = .ret v

def Main (p : Schema.Program) :=
  ∃ i f raw u, p.entry = some i ∧ p.fns[i]? = some f ∧ f.body = some raw ∧
    Begins p i [] (start f raw.dropLast []) ∧ Frame f u ∧
    Returns p i [] (start f raw.dropLast []) u none

def Every (p : Schema.Program) :=
  ∀ i f, 5 ≤ i → p.entry ≠ some i → p.fns[i]? = some f →
    ∃ b, body f = some b ∧ ∀ xs, Admitted f b xs →
      ∃ u x, Calls.Answer f b xs u x ∧ Returns p i xs (start f b.stmts xs) u (some x)

structure Verified (p : Schema.Program) : Prop where
  obligations : ∀ xs, AllGoals (translate p xs)
  correct : ∀ xs, Makoto.S1.Correct (translate p xs)
  strong : ∀ i xs c, Begins p i xs c → Strong p i xs c
  history : ∀ i xs c, Begins p i xs c → History p i xs c
  direct : ∀ i xs c, Begins p i xs c → Direct p i xs c
  entry : Main p
  procedures : Every p

variable {p : Schema.Program} {i : Nat} {xs : List Int} {c d : Config} {f : Schema.Func}
  {m : Mode} {k : Model} {prelude : List UInt8} {pkg : Published.Package}

theorem entry (cov : Coverage p) (ok : Makoto.S1.Correct (translate p [])) : Main p := by
  obtain ⟨i,f,raw,e,pos,read,pre⟩ := mainExists cov
  obtain ⟨u,v,g,total,run,truth,⟨_,rfl,post⟩,unique⟩ := (safety ok pre).outcome
  rw [result,if_pos e] at post run unique
  obtain ⟨_,_,_,seen,frame⟩ := post
  cases Option.some.inj (seen.symm.trans pos)
  exact ⟨i,f,raw,u,e,pos,read,pre,frame,total,g,run,truth,unique⟩

theorem procedure {b : Body} (ok : Makoto.S1.Correct (translate p xs))
    (idx : 5 ≤ i) (other : p.entry ≠ some i) (pos : p.fns[i]? = some f)
    (read : body f = some b) (adm : Admitted f b xs) :
    ∃ u x, Calls.Answer f b xs u x ∧ Returns p i xs (start f b.stmts xs) u (some x) := by
  obtain ⟨u,v,g,total,run,truth,⟨_,_,post⟩,unique⟩ :=
    (safety ok (.procedure idx other pos read adm)).outcome
  cases v with
  | none => exact absurd post.2.1 other
  | some x =>
    obtain ⟨_,_,_,_,atFn,code,_,answer⟩ := post
    cases Option.some.inj (atFn.symm.trans pos)
    cases Option.some.inj (code.symm.trans read)
    exact ⟨u,x,answer,total,g,run,truth,unique⟩

theorem verified (cov : Coverage p) : Verified p := by
  have goals := generated cov
  have ok := correct cov
  refine ⟨goals,ok,fun _ _ _ pre => safety (ok _) pre,fun _ _ _ pre => history cov pre,
    fun _ xs _ pre => (direct p xs).mp (goals xs) _ _ pre,entry cov (ok []),?_⟩
  intro i f idx other pos
  obtain ⟨b,read,_⟩ := cov.1 i f idx other pos
  exact ⟨b,read,fun xs adm => procedure (ok xs) idx other pos read adm⟩

/-- The result is independent of how the valid source goals were
obtained. The byte theorem below discharges this premise by replay. -/
theorem fromGoals {r : Calls.Rank} {n : Nat} {gs : List Goal}
    (regen : General.regenerate p r n = some gs) (valid : Valid gs) : Verified p :=
  verified (General.sound regen valid)

/-- Three executable checkers, an arbitrary package, no fixed body
or trace. The signed ledger and execution refer to the unique Core
decoded from the bytes being checked. -/
theorem bytes (ok : check m k prelude pkg = true) :
    (∃ p, Decoded pkg p) ∧ ∀ p, Decoded pkg p → Ledger m k prelude pkg p ∧ Verified p := by
  obtain ⟨p,source,record,coverage⟩ := ledger ok
  refine ⟨⟨p,source⟩,?_⟩
  intro q decoded
  cases source.unique decoded
  exact ⟨record,verified coverage⟩

theorem refuse (decoded : Decoded pkg p) (bad : ¬ Makoto.S1.Correct (translate p xs)) :
    check m k prelude pkg ≠ true :=
  fun ok => bad (((bytes ok).2 p decoded).2.correct xs)

theorem cannotStick {n : Nat} (decoded : Decoded pkg p) (pre : Begins p i xs c)
    (path : Prefix p c n d) (work : d.stack.isEmpty = false) (dead : step p d = none) :
    check m k prelude pkg ≠ true :=
  refuse decoded (stuck pre path work dead)

theorem cannotDiverge (decoded : Decoded pkg p) (pre : Begins p i xs c)
    (inf : ∀ n, ∃ d, Prefix p c n d) : check m k prelude pkg ≠ true :=
  refuse decoded (diverges pre inf)

#print axioms entry
#print axioms procedure
#print axioms verified
#print axioms fromGoals
#print axioms bytes
#print axioms refuse
#print axioms cannotStick
#print axioms cannotDiverge
end Makoto.S1.CoreVC.Native.OpenCore
