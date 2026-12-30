import HostMixedShutdownGuardsCredit

/-! Follow the very same advice up to the first shared site.
    A prefix cannot conceal an intervening mutex, fetch-add or
    worker exit. The raw rank supplies the search fuel. -/
namespace Makoto.S1.Raw.EchoBudget.Guards
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b : Budget} {a : Advice}
    {i n k h j : Nat} {t : Tokens} {s : Watch} {op : Op}
    {c : Config Window} {cs : List Advice}
open HostLive.StaticFlow.CellStep
open Mutex.Accept
open WorkerTurn (Mem)
open Raw.Full Raw.Full.Goal

variable {m u v : Mem} {d : Config Window} {r : Watch}
variable {out : Prefix} {w : Mutex.Start}

def ordinary (c : Config Window) :=
  c.live.fid != 7 || let pc := place machine c.live.stack
                     pc != 47 && pc != 52 && pc != 53

def before (p : Schema.Program) (b : Budget) : Config Window → List Advice → Bool
  | _,[] => true
  | c,a::cs => ordinary c && before p b (step machine p b a c).state cs

theorem seekOne (free : spent machine b c = false) (localStep : ordinary c = true)
    (hit : effectAt machine Continuous.eng p f m c.live.stack = .ok ⟨u,a,none⟩)
    (ran : (step machine p b a c).status = .running) :
    Continuous.find p f b (n+1) i c m =
      Continuous.find p f b n (i+1) (step machine p b a c).state u := by
  by_cases current : c.live.fid = 7
  · simp only [ordinary,current,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
      bne_iff_ne] at localStep
    obtain ⟨⟨no,no'⟩,no''⟩ := localStep
    simp [Continuous.find,free,current,guard,hit,ran]
  simp [Continuous.find,free,current,guard,hit,ran]

theorem seek (bound : Bound s t) (paid : Paid p b t (erase machine c))
    (hit : walk p f b n s c m = some out)
    (early : before p b c out.choices = true) (fuel turn : Nat) :
    Continuous.find p f b (n+fuel) turn c m =
      Continuous.find p f b fuel (turn+n) out.state out.data := by
  induction n generalizing t s c m out turn with
  | zero =>
    rw [walk] at hit
    split at hit <;> try contradiction
    cases hit
    simp
  | succ n ih =>
    rw [walk] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨_,_,hit⟩ := hit
    split at hit <;> try contradiction
    rename_i u a ran
    simp only [Option.bind_eq_some_iff] at hit
    obtain ⟨r,sample,hit⟩ := hit
    split at hit <;> try contradiction
    rename_i status
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨tail,after,rfl⟩ := hit
    obtain ⟨allowed,next⟩ := sampled bound ran sample
    have funded := (advance paid allowed).2 (by simp [status,continuing])
    simp only [before,Bool.and_eq_true] at early
    rw [Nat.succ_add,seekOne (notSpent paid) early.1 ran status,ih next funded after early.2]
    rw [show turn+1+n = turn+(n+1) by omega]

theorem Ready.search (ready : Ready p b s w) (slot : p.fns[7]? = some f)
    (hit : walk p f b n s w.ctrl w.data.host = some out)
    (early : before p b w.ctrl out.choices = true) :
    ∃ fuel, Continuous.locate p b w =
      Continuous.find p f b (fuel+1) n out.state out.data := by
  obtain ⟨t,bound,paid⟩ := ready
  have path := checkedPath bound hit
  have len : n ≤ rank b w.ctrl := by
    rw [← path.length]
    have h := Raw.bound machine p b w.ctrl out.choices (by rw [path.controls];rfl)
    omega
  obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le len
  refine ⟨extra,?_⟩
  simp only [Continuous.locate,slot,Option.bind_eq_bind,Option.bind_some,eq,Nat.add_assoc]
  simpa only [Nat.zero_add] using seek bound paid hit early (extra+1) 0

#print axioms seekOne
#print axioms seek
#print axioms Ready.search
end Makoto.S1.Raw.EchoBudget.Guards
