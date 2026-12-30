import HostMixedShutdownBudgetStack

/-! Track the five loop counters along actual raw control transitions.
    Only the body-taking guard consumes an iteration. Nothing in
    this predicate assumes success or forbids resource failure. -/
namespace Makoto.S1.Raw.EchoBudget
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Tokens.change (t : Tokens) (fid : Nat) : Op → Tokens
  | .loop l => {t with here := (limit fid l.site).getD 0 :: t.here}
  | .call .. => ⟨[],t.here :: t.callers⟩
  | .ret => ⟨t.callers.headD [],t.callers.tail⟩
  | .jump 0 true => {t with here := t.here.tail}
  | _ => t

def Tokens.drop (t : Tokens) (take : Bool) : Tokens :=
  if take then {t with here := (t.here.headD 0 - 1) :: t.here.tail}
  else {t with here := t.here.tail}

def Tokens.after (t : Tokens) (p : Program) (c : Config Block) (a : Advice) : Tokens :=
  match c.live.stack with
  | .block (x::_)::_ =>
    if locking x && !c.live.waited && a.moreTasks then t else
      t.change c.live.fid (plan p a x)
  | .loop _ .head _::_ => t.drop a.condition
  | _ => t

def Within (t : Tokens) (c : Config Block) (a : Advice) : Prop :=
  match c.live.stack with
  | .loop _ .head _::_ => a.condition = true → 0 < t.here.headD 0
  | _ => True

def Counts (p : Program) (b : Budget) :
    Tokens → Config Block → List Advice → Prop
  | _,_,[] => True
  | t,c,a::xs =>
    let e := step source p b a c
    Within t c a ∧ (continuing e.status = true → Counts p b (t.after p c a) e.state xs)

def Clear (status : Status) : Prop := status ≠ .abort .steps ∧ status ≠ .abort .depth

def Keeps (p : Program) (b : Budget) (t : Tokens) (e : Event Block) :=
  Clear e.status ∧ (continuing e.status = true → Paid p b t e.state)

variable {p : Program} {fid n m i j k d s work carry : Nat}
    {op : Op} {code tail : Block} {stmt : Stmt} {l : Loop}
    {a : Advice} {b : Budget} {c : Config Block} {f : Frame Block}
    {xs ys : Spine Block} {ns : List Nat} {more : List (List Nat)}

variable {t : Tokens}

theorem failure {why : Trap} (x : why ≠ .steps) (y : why ≠ .depth) :
    Keeps p b t (stop why c) := by
  simp [Keeps,Clear,stop,continuing,x,y]

theorem movingPaid {mark : Mark} (active : Stack p c.live.fid d xs t.here n)
    (prev : Saved p d c.saved t.callers m)
    (enough : c.ticks+n+m ≤ b.steps) (room : c.saved.length+d < b.depth) :
    Keeps p b t (moving mark c xs) :=
  ⟨⟨by simp [moving],by simp [moving]⟩,fun _ => ⟨_,_,_,active,prev,enough,room⟩⟩

#print axioms failure
#print axioms movingPaid
end Makoto.S1.Raw.EchoBudget
