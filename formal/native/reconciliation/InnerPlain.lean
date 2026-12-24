import InnerJoinRows
namespace NiuePay.InnerPlain
open OperandCorpus OperandPlan OperandMachine OperandSites ExecutionWrites
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
noncomputable section

def closed : Expr → Bool
  | .num _ | .field _ => true
  | .slice _ _ _ x | .signed _ x => closed x
  | .join _ x y | .extend _ x y | .bin _ x y => closed x && closed y
  | .ite q a b => closed q && closed a && closed b
  | .oracle .. => false

theorem total (i : DefinedReplies.Input) (e : Expr) (ok : closed e = true) :
    DefinedReplies.defined i e := by
  induction e with
  | num | field => trivial
  | slice _ _ _ x ih | signed _ x ih => exact ih ok
  | join _ _ _ a b | extend _ _ _ a b | bin _ _ _ a b =>
    rw [closed,Bool.and_eq_true] at ok
    exact ⟨a ok.1,b ok.2⟩
  | ite _ _ _ q a b =>
    simp only [closed,Bool.and_eq_true] at ok
    rw [DefinedReplies.defined]
    exact ⟨q ok.1.1,by split; exact a ok.1.2; exact b ok.2⟩
  | oracle => contradiction

def localTrace (g : Bool) (t : Trace) :=
  (!t.gated || g) && t.events.all (fun w => closed w.active && closed w.value) &&
    match t.kind with | .bits w => closed w | _ => true

theorem traceReady (g : Bool) (r : Registers) (yes : (!g || EntryCondition.holds r.flags) = true)
    (t : Trace) (ok : localTrace g t = true) :
    (!t.gated || EntryCondition.holds r.flags) = true ∧
      DefinedReplies.supported (environment OperandEntry.sail false r) t := by
  simp only [localTrace,Bool.and_eq_true,List.all_eq_true] at ok
  refine ⟨?_,?_,?_⟩
  · have flag := ok.1.1
    cases g <;> cases h : t.gated <;> simp_all
  · intro w hw
    have ⟨p,q⟩ := ok.1.2 w hw
    exact ⟨total _ _ p,fun _ => total _ _ q⟩
  · have h := ok.2
    cases e : t.kind <;> simp only [e] at h ⊢ <;> first | trivial | exact total _ _ h

/-- Exclude two exceptional scalar shapes extensionally. Vary only
    the IT and vector inputs to obtain distinguishing observations. -/
def probe (b : Bool) : Scalar.Inputs :=
  ⟨0,fun _ n => ⟨0,Nat.zero_lt_succ n⟩,b,1,fun _ _ _ => if b then 1 else 0⟩

def mark : Scalar.Arg → Bool
  | .boolVal b => b
  | .word _ v => v == 0
  | _ => false

def simple (s : Scalar.Shape) : Bool :=
  match h : s.guard with
  | .any =>
    let run (b : Bool) := mark (s.run (probe b) (by rw [h]; trivial)).src
    run true == run false
  | _ => false

theorem noIT : simple Scalar.Corpus.shape22 = false := by decide +kernel
theorem noSIMD : simple Scalar.Corpus.shape109 = false := by decide +kernel

def atom (g : Bool) : Formula → Bool
  | .base .. | .dimension .. => true
  | .helper .. => false
  | .scalar s => simple s
  | .writes t => localTrace g t

def plain (g : Bool) (p : Program) : Bool :=
  p.1.all (fun s => localTrace g s.t) && p.2.all (atom g)

theorem free (s : Site) (r : Registers) (ok : plain s.gated s.program = true) :
    atCall s r := by
  intro yes
  simp only [plain,Bool.and_eq_true,List.all_eq_true] at ok
  have h (t : Trace) := traceReady s.gated r yes t
  have locals := fun p hp => h p.t (ok.1 p hp)
  have assigned := fun t ht => h t (ok.2 (.writes t) ht)
  have enter : admissible (context OperandEntry.sail false r) s.program := by
    refine ⟨fun p hp => (locals p hp).1,?_⟩
    intro f hf
    have pass := ok.2 f hf
    cases f with
    | base | dimension => trivial
    | writes t => exact (assigned t hf).1
    | helper => contradiction
    | scalar shape =>
      have flag : shape.guard = .any := by
        simp only [atom,simple] at pass
        split at pass
        · assumption
        · contradiction
      rw [ready,flag]; rfl
  refine ⟨enter,?_,?_,?_⟩
  · exact ⟨fun p hp => (locals p hp).2,fun t ht => (assigned t ht).2⟩
  · intro hs
    have no := ok.2 _ hs
    rw [atom,noSIMD] at no
    contradiction
  · intro hs
    have no := ok.2 _ hs
    rw [atom,noIT] at no
    contradiction

#print axioms total
#print axioms traceReady
#print axioms noIT
#print axioms noSIMD
#print axioms free
end
end NiuePay.InnerPlain
