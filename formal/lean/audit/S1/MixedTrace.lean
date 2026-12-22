import MixedAdapter
import Instructions

/-! A structured control site with mixed ownership. Use the post-move
caller at return. A failed bind or write-back faults at the call site.
Callee verification and well-founded descent use the ordinary S1 rules. -/
namespace Makoto.S1.Mixed
open Loans

abbrev State := Option Frame
abbrev Table := Program State Value

def Plan.enter (p : Plan) : State → State
  | none => none
  | some s => (prepare s p).map Prod.snd

def Plan.resume (p : Plan) : State → State → Value → State
  | some s,some out,v => finish p (caller s p) out v
  | _,_,_ => none

private def require (loc : Makoto.S1.Site) (test : State → Bool) : Op State where
  run s r := (if test s then .ok s else .error (loc.fault "invalid-frame") : Except Fault State) = r
  domain s := test s = true
  post s t := t = s
  valid := by intro s h; simp [h]

def Plan.code (p : Plan) (loc : Makoto.S1.Site) : Code State Value :=
  .seq (.act (require loc fun s => (p.enter s).isSome))
    (.seq (.call p.id p.enter p.resume) (.act (require loc Option.isSome)))

structure Preserved (p : Plan) (s t : Frame) : Prop where
  moved : ∀ i, p.moved i = true → t i = none
  frame : ∀ a : Dynamic.Address, p.dst ≠ some a.root → p.moved a.root = false →
    a.free (caller s p) p.loans → a.get t = a.get s

variable {s t entry out : Frame} {v : Value} {p : Plan} {prog : Table} {g : Prop}
  {loc : Makoto.S1.Site} {ctx : Nat × State} {Q : Frame → Prop}

theorem preserved (ok : Ready s p) (done : finish p (caller s p) out v = some t) :
    Preserved p s t := by
  obtain ⟨_,init,_⟩ := ok.prepare
  exact ⟨fun _ => finish_consumed ok done,fun _ => finish_frame init done⟩

theorem run_site (start : prepare s p = some (caller s p,entry))
    (child : Run prog (prog.lookup p.id).body (some entry) (some out) (.ret v) g)
    (done : finish p (caller s p) out v = some t) :
    Run prog (p.code loc) (some s) (some t) .next (True ∧ g ∧ True) := by
  have ready : p.enter (some s) = some entry := by simp [Plan.enter,start]
  rw [← ready] at child
  have call := Run.call (resume := p.resume) child
  have resume : p.resume (some s) (some out) v = some t := done
  rw [resume] at call
  refine .seq (.act ?_) (.seq call (.act rfl))
  change (if (p.enter (some s)).isSome then _ else _ : Except Fault State) = _
  rw [ready]; rfl

def Goals (prog : Table) (ctx : Nat × State) (p : Plan) (s : Frame) (Q : Frame → Prop) :=
  Ready s p ∧ ∀ e, Bound s p e →
    (prog.lookup p.id).pre (some e) ∧
    ((prog.lookup ctx.1).total = true →
      (prog.lookup p.id).total = true ∧ prog.order.less (p.id,some e) ctx) ∧
    ∀ u v, (prog.lookup p.id).post (some e) u v →
      ∃ f, u = some f ∧ returned p f = true ∧ Writes (caller s p) f p.loans ∧
        ∀ t, finish p (caller s p) f v = some t → Q t

theorem wp_site (goals : Goals prog ctx p s Q) :
    wp prog ctx (p.code loc) (fun u x =>
      ∃ t, u = some t ∧ x = .next ∧ Q t ∧ Preserved p s t) (some s) := by
  obtain ⟨ok,h⟩ := goals
  obtain ⟨e,init,bound⟩ := ok.prepare
  have ready : p.enter (some s) = some e := by simp [Plan.enter,init]
  obtain ⟨pre,less,rest⟩ := h e bound
  refine ⟨show (p.enter (some s)).isSome = true by rw [ready]; rfl,?_⟩
  rintro _ rfl
  change wp prog ctx (.seq (.call p.id p.enter p.resume) _) _ (some s)
  rw [wp,wp,ready]
  refine ⟨pre,less,?_⟩
  intro u v post
  obtain ⟨f,rfl,live,safe,res⟩ := rest u v post
  obtain ⟨t,done⟩ := (finish_iff (v := v)).mpr ⟨live,safe⟩
  have resumed : p.resume (some s) (some f) v = some t := done
  rw [resumed]
  refine ⟨rfl,?_⟩
  rintro _ rfl
  exact ⟨_,rfl,rfl,res _ done,preserved ok done⟩

theorem site_sound (all : AllGoals prog) (goals : Goals prog ctx p s Q)
    {u : State} {x : Flow Value} (run : Run prog (p.code loc) (some s) u x g) :
    g ∧ (x = .cut ∨ ∃ t, u = some t ∧ x = .next ∧ Q t ∧ Preserved p s t) := by
  have ok := run_safe all run ctx _ (wp_site goals)
  refine ⟨ok.1,?_⟩
  cases x <;> first | exact Or.inr ok.2 | exact Or.inl rfl | exact False.elim ok.2

namespace Controls

-- An interleaved static signature with a ghost gap, two exclusive loans,
-- a shared sibling, a copied byte and a moved Box. The active formals use
-- their declared local IDs rather than the positions of filtered loans.
private def span : Schema.Span := ⟨0,0,1⟩

private def localDecl (n : String) (t : Schema.Ty) (ghost : Bool := false) :
    Schema.LocalDecl := ⟨.Source n 0,t,ghost,false,span⟩

private def byteTy := Schema.Ty.Int .U8

private def target : Schema.Func :=
  ⟨⟨"main","receive"⟩,false,false,false,false,[],
    [⟨0,.Ref⟩,⟨1,.Value⟩,⟨2,.RefMut⟩,⟨3,.Ghost⟩,⟨4,.Value⟩,⟨5,.RefMut⟩],.Unit,
    [localDecl "a" byteTy,localDecl "b" (.Box byteTy),localDecl "c" byteTy,
     localDecl "g" .MathInt true,localDecl "d" byteTy,localDecl "e" (.Slice byteTy)],
    [],[],none,[],[],none,none,false,span⟩

private def formals : List Schema.Arg :=
  [.Shared ⟨0,[.Deref,.Field 0]⟩,.Value (.Move 1),.Mut ⟨0,[.Deref,.Field 1]⟩,
    .Value (.Copy 2),.Mut ⟨0,[.Deref,.Field 2,.Range 3 4]⟩]

private def a : Loan := ⟨0,⟨0,[.deref,.field 0]⟩,false,false⟩
private def b : Loan := ⟨2,⟨0,[.deref,.field 1]⟩,true,false⟩
private def c : Loan := ⟨5,⟨0,[.deref,.field 2,.range 3 4]⟩,true,true⟩

private def plan : Plan := ⟨5,none,[(1,.move 1),(4,.copy 2)],[a,b,c],[]⟩
private def byte (n : Nat) := Value.num .u8 n
private def root (x y : Nat) : Value :=
  .box (.record 0 [byte 7,byte x,.array [byte 3,byte y,byte 2]])

private def initial : Frame
  | 0 => some (root 0 1)
  | 1 => some (.box (byte 8))
  | 2 => some (byte 9)
  | 3 => some (.num .usize 1)
  | 4 => some (.num .usize 2)
  | _ => none

private def input := (plan.enter (some initial)).getD (fun _ => none)

private def receive : State → Except Fault State
  | none => .error ⟨5,0,"invalid-frame",1⟩
  | some e => do
    let t ← execute ⟨5,0⟩ e (.drop ⟨1,[]⟩)
    let u ← execute ⟨5,1⟩ t (.assign ⟨2,[]⟩ (.copy 4))
    let w ← execute ⟨5,2⟩ u (.bounds 6 (.const (.num .usize 0)) ⟨5,[]⟩)
    return some (← execute ⟨5,3⟩ w (.assign ⟨5,[.index 6]⟩ (.copy 0)))

private def output := ((receive (some input)).toOption.join).getD (fun _ => none)
private def finalFrame := (finish plan (caller initial plan) output .unit).getD (fun _ => none)

private def machineTable : Table :=
  ⟨fun _ => ⟨.seq (.act (.checked receive)) (.ret fun _ => .unit),
      fun _ => True,fun _ _ _ => True,false⟩,measureOrder fun _ => 0⟩

theorem mixed_site :
    decode target 5 formals none = some plan ∧
    prepare initial plan = some (caller initial plan,input) ∧
    input 0 = some (byte 7) ∧ input 1 = some (.box (byte 8)) ∧
    input 2 = some (byte 0) ∧ input 3 = none ∧ input 4 = some (byte 9) ∧
    input 5 = some (.array [byte 1]) ∧
    Run machineTable (plan.code ⟨6,1⟩) (some initial) (some finalFrame) .next
      (True ∧ (True ∧ True) ∧ True) ∧
    output 1 = none ∧ finalFrame 1 = none ∧ finalFrame 2 = initial 2 ∧
    finalFrame 0 = some (root 9 7) := by
  have child : Run machineTable (machineTable.lookup plan.id).body (some input) (some output) (.ret .unit)
      (True ∧ True) := .seq (.act rfl) .ret
  have same : caller initial plan = setSlot initial 1 none := by
    funext i
    by_cases atOne : i = 1 <;> simp [caller,Plan.moved,plan,moving,setSlot,atOne,Ne.symm]
  have start : prepare initial plan = some (caller initial plan,input) := by rw [same]; rfl
  exact ⟨rfl,start,rfl,rfl,rfl,rfl,rfl,rfl,run_site start child rfl,rfl,rfl,rfl,rfl⟩

theorem rejected :
    decode target 5 formals.tail none = none ∧
    decode target 5 (formals.set 0 (.Mut ⟨0,[.Deref,.Field 0]⟩)) none = none ∧
    decode target 5 (formals.set 4 (.Scratch 1)) none = none ∧
    prepare initial {plan with values := [(1,.copy 1)]} = none ∧
    prepare initial {plan with values := [(1,.move 1),(4,.move 1)]} = none ∧
    prepare initial {plan with values := [(1,.copy 1),(4,.move 1)]} = none ∧
    prepare initial {plan with values := [(1,.move 0)]} = none ∧
    prepare initial {plan with values := [(1,.move 3)]} = none ∧
    prepare initial {plan with values := [(1,.copy 0)]} = none ∧
    prepare initial {plan with values := [(0,.move 1)]} = none ∧
    prepare initial {plan with dst := some 1} = none ∧
    prepare initial {plan with loans := [a,{b with place := a.place}]} = none ∧
    prepare initial {plan with loans := [b,{c with place := ⟨0,[.deref]⟩}]} = none ∧
    prepare (setSlot initial 4 (some (.num .usize 0))) plan = none ∧
    finish plan (caller initial plan) (setSlot output 2 none) .unit = none ∧
    finish plan (caller initial plan) (setSlot output 2 (some .vacant)) .unit = none ∧
    finish plan (caller initial plan) (setSlot output 5 (some (.array []))) .unit = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls

end Makoto.S1.Mixed
