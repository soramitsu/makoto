import HostProjectedCalleeView

/-! Follow arguments in order, removing moved or exclusively lent
    roots before considering the next operand. The fresh callee gets the
    surviving source identities together with its actual loan list. -/
namespace Makoto.S1.HostReserve.Projected.Callee
open Schema Raw Full HostLive HostBox Controls
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g root : Func} {s t u : Store} {i j k n fid depth r : Nat}
    {op : StmtKind} {o : Schema.Operand} {q : Schema.Place} {c : Config Window}
    {obs : Machine.Obs} {a : Request obs} {m z : HostBox.Memory obs} {d : HostBox.Change obs}
    {ids : List Nat} {hint : Option Nat} {args : List Full.Value} {oracle : Heap.Oracle}
    {v w : Full.Value} {env nextEnv : Lengths.Origin} {stack : Spine Window}

variable {inputs : List Arg} {arg : Arg} {mode : ParamMode} {looks : Calls.Loans}
    {targets : Calls.Targets} {slice : Bool} {elems : Nat → Bool} {params : List Param}
    {vs pad : List Full.Value}

def mask (env : Lengths.Origin) (xs : List Nat) : Lengths.Origin :=
  fun i => if i ∈ xs then none else env i

theorem masked {xs : List Nat} (valid : Post.Valid args s env)
    (ok : ∀ i, i ∉ xs → Calls.Same i s t) : Post.Valid args t (mask env xs) := by
  intro i j fact
  unfold mask at fact
  split at fact <;> try contradiction
  rw [(ok i ‹_›).2]
  exact valid i j fact

def outs (k : Nat) : Arg → Calls.Targets
  | .Mut q => [(k,some q)]
  | .Scratch _ => [(k,none)]
  | _ => []

def loans : Nat → List Arg → Calls.Targets
  | _,[] => []
  | k,x::xs => outs k x ++ loans (k+1) xs

def supplied (env : Lengths.Origin) : List Arg → Lengths.Origin
  | [] => Lengths.clear
  | x::xs => fun i =>
    match i with
    | 0 => (Lengths.refers x).bind env
    | l+1 => supplied (mask env (Calls.claimed x)) xs l

theorem passing (ok : Calls.pass p slice s k mode arg = some (v,looks,targets,t)) :
    targets = outs k arg ∧ ∀ j, Lengths.refers arg = some j → Slot s j v := by
  constructor
  · unfold Calls.pass at ok
    split at ok <;> try contradiction
    all_goals
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
      simp only [outs]
      grind
  intro j fact
  unfold Lengths.refers at fact
  split at fact <;> try contradiction
  all_goals cases mode <;> try contradiction
  all_goals
    simp only [Calls.pass,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
  · obtain ⟨_,_,read,rfl,_⟩ := ok
    exact congrArg (Option.map Goal.image) (Lengths.sourceSlot fact read)
  · cases fact
    obtain ⟨_,read,rfl,_⟩ := ok
    exact viewed read
  · cases fact
    obtain ⟨_,_,read,rfl,_⟩ := ok
    exact taken read

theorem lent (valid : Post.Valid args s env)
    (ok : Calls.lend p elems s k params inputs = some (vs,looks,targets,t)) :
    targets = loans k inputs ∧
    Post.Valid args ⟨vs ++ pad,[],[]⟩ (supplied env inputs) := by
  induction params generalizing inputs env k s vs looks targets with
  | nil =>
    cases inputs <;> try contradiction
    cases ok
    exact ⟨rfl,fun _ _ no => nomatch no⟩
  | cons param params ih =>
    cases inputs with
    | nil => contradiction
    | cons x xs =>
      simp only [Calls.lend,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,Prod.exists] at ok
      obtain ⟨v,_,_,_,arg,_,_,_,_,rest,rfl,rfl,rfl,rfl⟩ := ok
      obtain ⟨loansHead,slot⟩ := passing arg
      obtain ⟨other,later⟩ := ih (masked valid (Calls.passed arg).1) rest
      refine ⟨by rw [loansHead,other,loans],?_⟩
      intro l j fact
      cases l with
      | zero =>
        obtain ⟨u,atSlot,src⟩ := Option.bind_eq_some_iff.mp fact
        exact (slot u atSlot).symm.trans (valid u j src)
      | succ l => exact later l j fact

#print axioms masked
#print axioms passing
#print axioms lent
end Makoto.S1.HostReserve.Projected.Callee
