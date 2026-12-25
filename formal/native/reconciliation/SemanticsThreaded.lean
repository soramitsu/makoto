import SemanticsBehaviors
import SemanticsLink

/-! Refinement for a C heap that persists across steps. The earlier theorems
rebuild the heap from a mathematical state before every body and need an
exact readback from a fixed footprint. Here a relation connects the actual
heap to the state. It can use pointers in the heap, carry invariants and
leave private storage free.

Sail may resolve each accepted choice in any permitted way. The C phases are
relations, so allocation and other external effects may vary. Undefined
behavior and divergence are explicit outcomes of a phase. -/
namespace NiuePay.SemanticsThreaded
open TopControl SemanticsDecode InnerPaths InnerEntry InnerRealized InnerReturns
open InnerChain (decoder)
open Behaviors (Matched Run)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

variable {α β : Type}

/-! ### Unrestricted Sail -/

structure Source (α : Type) where
  machine : TopControl.World α → Terminal.Machine
  /-- Permitted answers to register, feature and constrained choices. -/
  views : String → Nat → String → List Nat → TopControl.World α → Environment α → Prop
  load : TopControl.World α → Input α
  store : TopControl.World α → Input α → TopControl.World α
  payload : String → String → String → Nat
  body : String → List Scalar.Arg → Input α → Answer α → Prop
  silent : String → List Scalar.Arg → Input α → Prop

def failure (s : Source α) (w : TopControl.World α) (t : Input α) : InnerPaths.Fault → Outcome α
  | .failed _ => .outside .contract
  | .error kind arg loc => .thrown (s.store w t) ⟨errorCode kind,s.payload kind arg loc⟩

def settled (s : Source α) (w : TopControl.World α) (t : Input α) : Decision → Outcome α
  | .exception f => failure s w t f
  | .out .quiet => .ok (s.store w t) 0 0
  | .out .undefined => .thrown (s.store w t) ⟨1,0⟩
  | .out .assertion | .out (.call _) => .outside .contract

def answered (s : Source α) (w : TopControl.World α) : Answer α → Outcome α
  | .ok t => .ok (s.store w t) 0 0
  | .thrown t f => failure s w t f

def isCall : Decision → Option Nat
  | .out (.call i) => some i
  | _ => none

/-- The operands of call `i` in decoder `j`, as the given side computes them. -/
def Operands (a : Environment α) (j : Fin 3909) (i : Nat) (side : Bool) (args : List Scalar.Arg) :=
  ∃ (bound : i < (decoder j).count)
    (ok : OperandSites.atCall (InnerJoin.lookup (decoder j) ⟨i,bound⟩) a.regs),
    OperandSites.evaluate (InnerJoin.lookup (decoder j) ⟨i,bound⟩) a.regs ok side = some (.invoke args)

def Source.exec (s : Source α) (isa : String) (pc word : Nat) (fn : String) (xs : List Nat)
    (w : TopControl.World α) (o : Outcome α) : Prop :=
  match Terminal.lookup fn with
  | some p => o = Terminal.enter false p Terminal.sm s.machine xs w
  | none =>
    if Fits isa word then
      ∃ j a t d, position fn = some j ∧ s.views isa pc fn xs w a ∧
        run (issued a isa word) j (s.load w) false = (t,d) ∧
        match isCall d with
        | none => o = settled s w t d
        | some i => ∃ args, Operands (issued a isa word) j i false args ∧
          ((∃ v, s.body (decoder j).target args t v ∧ o = answered s w v) ∨
            (s.silent (decoder j).target args t ∧ o = .outside .total))
    else o = .outside .contract

/-! ### Generated C on one evolving heap -/

/-- The end of one phase. `fails` includes undefined behavior, an exhausted
resource and anything else outside the phase's contract. -/
inductive Ends (γ : Type)
  | to (x : γ)
  | diverges
  | fails

structure Target (β : Type) where
  leaf : Terminal.Plan → List Nat → TopControl.World β → Outcome β → Prop
  early : String → Nat → Nat → String → List Nat → TopControl.World β → Ends (β × Decision) → Prop
  body : String → Nat → Nat → String → List Nat → TopControl.World β → Nat → β → Ends β → Prop
  drop : β → β → Prop
  flag : β → Bool
  settle : TopControl.World β → Decision → β → Outcome β → Prop
  close : TopControl.World β → β → Outcome β → Prop

def Tail (drop : β → β → Prop) : List InnerReturns.Op → β → β → Prop
  | [], h, k => k = h
  | .drop :: ops, h, k => ∃ m, drop h m ∧ Tail drop ops m k
  | _ :: ops, h, k => Tail drop ops h k

/-- The checked exit reads the flag. The unchecked exit does not, so a
pending exception there leaves the modeled path. -/
def Finish (c : Target β) (e : Exit) (h : β) : Ends β → Prop
  | .to k => match e.mode,c.flag h with
    | .inl ops,true => Tail c.drop ops h k
    | .inr _,true => False
    | _,false => Tail c.drop e.normal h k
  | .fails => ∃ i, e.mode = .inr i ∧ c.flag h = true
  | .diverges => False

def Target.after (c : Target β) (cw : TopControl.World β) (j : Fin 3909) (i : Nat) (o : Outcome β) :
    Ends β → Prop
  | .diverges => o = .outside .total
  | .fails => o = .outside .helper
  | .to post => match InnerExitIndex.exits[(decoder j).offset+i]? with
    | none => o = .outside .helper
    | some e => ∃ z, Finish c e post z ∧ match z with
      | .to k => c.close cw k o
      | .diverges => o = .outside .total
      | .fails => o = .outside .helper

def Target.exec (c : Target β) (isa : String) (pc word : Nat) (fn : String) (xs : List Nat)
    (cw : TopControl.World β) (o : Outcome β) : Prop :=
  match Terminal.lookup fn with
  | some p => c.leaf p xs cw o
  | none =>
    if Fits isa word then
      match position fn with
      | none => o = .outside .helper
      | some j => ∃ b, c.early isa pc word fn xs cw b ∧ match b with
        | .diverges => o = .outside .total
        | .fails => o = .outside .helper
        | .to (h,d) => match isCall d with
          | none => c.settle cw d h o
          | some i => ∃ r, c.body isa pc word fn xs cw i h r ∧ c.after cw j i o r
    else o = .outside .contract

/-! ### Decoder link -/

abbrev Exec (α : Type) :=
  String → Nat → Nat → String → List Nat → TopControl.World α → Outcome α → Prop

def connect (exec : Exec α) (other : Behaviors.Handler α) (side : Bool) : Behaviors.Handler α :=
  fun symbol args w o =>
    match instructionSet symbol with
    | none => other symbol args w o
    | some isa =>
      match args with
      | [pc,word] =>
        let choice := Dispatch.decode side isa word w.see
        match choice.2 with
        | .call fn xs => exec isa pc word fn xs {w with see := choice.1} o
        | .undefined _ => o = .thrown {w with see := choice.1} ⟨1,0⟩
        | .constrained _ => o = .thrown {w with see := choice.1} ⟨5,0⟩
      | _ => o = .outside .contract

/-! ### Obligations at reached calls -/

/-- A decoder position chosen by an actual dispatch row, at related worlds. -/
structure At (R : β → α → Prop) (isa : String) (pc word : Nat) (fn : String) (xs : List Nat)
    (cw : TopControl.World β) (w : TopControl.World α) : Prop where
  row : ∃ before, Dispatch.decode false isa word before = (w.see,.call fn xs)
  worlds : Relation.State R cw w

structure Duties (R : β → α → Prop)
    (Holds : TopControl.World α → Environment α → β → Input α → Prop)
    (Encoded : TopControl.World α → β → Answer α → Prop)
    (c : Target β) (s : Source α)
    (externalC : Behaviors.Handler β) (externalS : Behaviors.Handler α) : Prop where
  external : ∀ symbol args, instructionSet symbol = none →
    ∀ cw w, Relation.State R cw w → ∀ o, externalC symbol args cw o →
      Matched R o (externalS symbol args w)
  leaf : ∀ {isa pc word fn xs cw w p o}, At R isa pc word fn xs cw w → Terminal.lookup fn = some p →
    c.leaf p xs cw o → Relation.Result R o (Terminal.enter true p Terminal.cm s.machine xs w)
  early : ∀ {isa pc word fn xs cw w j b}, At R isa pc word fn xs cw w → Fits isa word →
    position fn = some j → c.early isa pc word fn xs cw b →
    ∃ a h t d, s.views isa pc fn xs w a ∧ run (issued a isa word) j (s.load w) true = (t,d) ∧
      b = .to (h,d) ∧ Holds w a h t
  settle : ∀ {isa pc word fn xs cw w j a h t d o}, At R isa pc word fn xs cw w →
    position fn = some j → run (issued a isa word) j (s.load w) true = (t,d) → isCall d = none →
    Holds w a h t → c.settle cw d h o → Relation.Result R o (settled s w t d)
  body : ∀ {isa pc word fn xs cw w j a h t i args r}, At R isa pc word fn xs cw w →
    position fn = some j → run (issued a isa word) j (s.load w) true = (t,.out (.call i)) →
    Holds w a h t → Operands (issued a isa word) j i true args →
    c.body isa pc word fn xs cw i h r →
    match r with
    | .to post => (∃ v, s.body (decoder j).target args t v ∧ Encoded w post v) ∧
        ∀ e k, InnerExitIndex.exits[(decoder j).offset+i]? = some e → e.mode = .inr k →
          c.flag post = false
    | .diverges => s.silent (decoder j).target args t
    | .fails => False
  drop : ∀ {w h k v}, Encoded w h v → c.drop h k → Encoded w k v
  close : ∀ {cw w h v o}, Relation.State R cw w → Encoded w h v → c.close cw h o →
    Relation.Result R o (answered s w v)

section
variable {R : β → α → Prop} {Holds : TopControl.World α → Environment α → β → Input α → Prop}
  {Encoded : TopControl.World α → β → Answer α → Prop} {c : Target β} {s : Source α}
  {externalC : Behaviors.Handler β} {externalS : Behaviors.Handler α}

theorem tails (step : ∀ {w h k v}, Encoded w h v → c.drop h k → Encoded w k v) (ops : List InnerReturns.Op)
    {w : TopControl.World α} {h k : β} {v : Answer α} (start : Encoded w h v)
    (run : Tail c.drop ops h k) : Encoded w k v := by
  induction ops generalizing h with
  | nil => cases run; exact start
  | cons op ops ih =>
    cases op with
    | drop => obtain ⟨m,one,rest⟩ := run; exact ih (step start one) rest
    | _ => exact ih start run

/-- A trace through the checked call graph discharges the flag condition of
an unchecked exit. -/
theorem unchecked {name : String} {k : Nat} {b : Bool} (key : InnerExitIndex.names[k]? = some name)
    (trace : ∀ entry ∈ SemanticsLink.roots, entry.name = name → SemanticsLink.Returned entry b) :
    b = false := by
  obtain ⟨r,mem,_,named⟩ := SemanticsLink.root key
  obtain ⟨_,_,_,proof⟩ := trace r mem named
  exact SemanticsLink.noPending (List.mem_append.mpr (.inl mem)) proof

theorem terminal (machine : TopControl.World α → Terminal.Machine) (p : Terminal.Plan)
    (args : List Nat) (w : TopControl.World α) :
    Terminal.enter true p Terminal.cm machine args w =
    Terminal.enter false p Terminal.sm machine args w := by
  unfold Terminal.enter
  rw [Terminal.predicates]
  cases Terminal.answers Terminal.sm (machine w) (w.reg .cond) (w.reg .it) with
  | none => rfl
  | some a =>
    simp only [if_true,Bool.false_eq_true,if_false]
    rw [Leaves.decoder _ _ _ _ p.last]

/-- Every selected row names a terminal or a known decoder. -/
theorem positioned {isa fn : String} {word : Nat} {before after : Int} {xs : List Nat}
    (hit : Dispatch.decode false isa word before = (after,.call fn xs)) (unlisted : fn ∉ leaves) :
    position fn ≠ none := by
  unfold Dispatch.decode at hit
  cases route : Dispatch.select false isa word with
  | none => simp [route] at hit
  | some g =>
    simp only [route,Bool.false_eq_true,if_false] at hit
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,link⟩ := groups _ _ _ _ _ _ hit
    rcases link with leaf | ⟨j,name,_⟩
    · exact absurd leaf unlisted
    · have found : ∃ i, Chosen fn i := ⟨j,name⟩
      simp only [position,dif_pos found]
      intro bad
      cases bad

/-- Everything after a body returns: exit selection, cleanup and collection. -/
theorem suffix (d : Duties R Holds Encoded c s externalC externalS)
    {cw : TopControl.World β} {w : TopControl.World α} (worlds : Relation.State R cw w)
    {j : Fin 3909} {i : Nat} {post : β} {v : Answer α} {o : Outcome β} {e : Exit}
    (found : InnerExitIndex.exits[(decoder j).offset+i]? = some e)
    (encoded : Encoded w post v) (clear : ∀ k, e.mode = .inr k → c.flag post = false)
    (ran : c.after cw j i o (.to post)) : Relation.Result R o (answered s w v) := by
  simp only [Target.after,found] at ran
  obtain ⟨z,fin,rest⟩ := ran
  cases z with
  | diverges => exact fin.elim
  | fails =>
    obtain ⟨k,mode,set⟩ := fin
    rw [clear k mode] at set
    cases set
  | to k =>
    have kept : Encoded w k v := by
      simp only [Finish] at fin
      split at fin
      · exact tails (Encoded := Encoded) d.drop _ encoded fin
      · exact fin.elim
      · exact tails (Encoded := Encoded) d.drop _ encoded fin
    exact d.close worlds kept rest

theorem executions (d : Duties R Holds Encoded c s externalC externalS)
    {isa : String} {pc word : Nat} {fn : String} {xs : List Nat}
    {cw : TopControl.World β} {w : TopControl.World α} (at_ : At R isa pc word fn xs cw w)
    (o : Outcome β) (ran : c.exec isa pc word fn xs cw o) :
    Matched R o (s.exec isa pc word fn xs w) := by
  unfold Target.exec at ran
  unfold Source.exec
  cases leaf : Terminal.lookup fn with
  | some p =>
    simp only [leaf] at ran ⊢
    exact ⟨_,rfl,terminal s.machine p xs w ▸ d.leaf at_ leaf ran⟩
  | none =>
    simp only [leaf] at ran ⊢
    by_cases fits : Fits isa word
    case neg =>
      simp only [if_neg fits] at ran ⊢
      cases ran
      exact ⟨_,rfl,.outside _⟩
    simp only [if_pos fits] at ran ⊢
    obtain ⟨before,hit⟩ := at_.row
    have unlisted : fn ∉ leaves := fun mem => by
      have found := List.all_eq_true.mp leaves_known fn mem
      simp [leaf] at found
    cases pos : position fn with
    | none => exact absurd pos (positioned hit unlisted)
    | some j =>
      simp only [pos] at ran
      obtain ⟨b,phase,rest⟩ := ran
      obtain ⟨a,h,t,q,view,ran,rfl,holds⟩ := d.early at_ fits pos phase
      have entry : fetch (issued a isa word) j := by
        obtain ⟨_,j',known,_,entry⟩ := selectPosition groups a hit unlisted fits
        rw [pos] at known
        cases known
        exact entry
      have ranS : run (issued a isa word) j (s.load w) false = (t,q) := (same _ _ _).symm.trans ran
      simp only at rest
      cases call : isCall q with
      | none =>
        simp only [call] at rest
        exact ⟨_,⟨j,a,t,q,rfl,view,ranS,by simp only [call]⟩,d.settle at_ pos ran call holds rest⟩
      | some i =>
        have shape : q = .out (.call i) := by
          unfold isCall at call
          split at call
          · cases call; rfl
          · cases call
        subst shape
        simp only [isCall] at rest
        obtain ⟨r,bodyRan,rest⟩ := rest
        obtain ⟨_,bound,label,guard,args,_,values⟩ := InnerInvocation.arguments _ j _ t i ran entry
        have opsC : Operands (issued a isa word) j i true args := ⟨bound,guard,values true⟩
        have opsS : Operands (issued a isa word) j i false args := ⟨bound,guard,values false⟩
        have duty := d.body at_ pos ran holds opsC bodyRan
        cases r with
        | fails => exact duty.elim
        | diverges =>
          cases rest
          exact ⟨_,⟨j,a,t,_,rfl,view,ranS,args,opsS,.inr ⟨duty,rfl⟩⟩,.outside _⟩
        | to post =>
          obtain ⟨⟨v,permitted,encoded⟩,clear⟩ := duty
          obtain ⟨e,found,_,_⟩ := InnerExitIndex.lookup _ _ label
          exact ⟨_,⟨j,a,t,_,rfl,view,ranS,args,opsS,.inl ⟨v,permitted,rfl⟩⟩,
            suffix d at_.worlds found encoded
              (fun k mode => clear e k found mode) rest⟩

theorem link (d : Duties R Holds Encoded c s externalC externalS) :
    Behaviors.Handles R (connect c.exec externalC true) (connect s.exec externalS false) := by
  intro symbol args cw w related o ran
  unfold connect at ran ⊢
  cases name : instructionSet symbol with
  | none =>
    simp only [name] at ran ⊢
    exact d.external _ _ name _ _ related o ran
  | some isa =>
    simp only [name] at ran ⊢
    match args with
    | [] | [_] | _::_::_::_ => cases ran; exact ⟨_,rfl,.outside _⟩
    | [pc,word] =>
      simp only [related.see,Dispatch.decode_eq] at ran ⊢
      cases hit : Dispatch.decode false isa word w.see with
      | mk after event =>
        have committed : Relation.State R {cw with see := after} {w with see := after} :=
          ⟨related.regs,rfl,related.aux⟩
        simp only [hit] at ran ⊢
        cases event with
        | undefined | constrained => cases ran; exact ⟨_,rfl,.thrown committed _⟩
        | call fn xs => exact executions d ⟨⟨w.see,hit⟩,committed⟩ o ran

/-- Every outcome of the patched C wrappers, decoder, bodies and cleanup from
a represented heap is an outcome that unrestricted Sail permits. -/
theorem refinement (d : Duties R Holds Encoded c s externalC externalS) (depth : Nat) (proc : Proc)
    (args : List Nat) {cw : TopControl.World β} {w : TopControl.World α}
    (related : Relation.State R cw w) (o : Outcome β)
    (ran : Run patched (connect c.exec externalC true) depth proc args cw o) :
    Matched R o (Run sail (connect s.exec externalS false) depth proc args w) :=
  Behaviors.programs (link d) sail depth proc args related o
    ((Behaviors.patched_unrestricted _ depth proc args cw o).mp ran)

abbrev stepC (c : Target β) (externalC : Behaviors.Handler β) (depth : Nat) : Behaviors.Step β :=
  Run patched (connect c.exec externalC true) depth .step []
abbrev stepS (s : Source α) (externalS : Behaviors.Handler α) (depth : Nat) : Behaviors.Step α :=
  Run sail (connect s.exec externalS false) depth .step []

/-- The heap is carried through any number of steps. -/
theorem prefixes (d : Duties R Holds Encoded c s externalC externalS) (depth n : Nat)
    {cw : TopControl.World β} {w : TopControl.World α} (related : Relation.State R cw w)
    {os : List (Outcome β)} (ran : Behaviors.Steps (stepC c externalC depth) n cw os) :
    ∃ qs, Behaviors.Steps (stepS s externalS depth) n w qs ∧ Relation.Trace R os qs :=
  Behaviors.history (fun _ _ rel o one => refinement d depth .step [] rel o one) ran related

/-- An infinite C execution has a permitted infinite Sail execution with
related states at every step. -/
theorem infinite (d : Duties R Holds Encoded c s externalC externalS) (depth : Nat)
    {cw : Nat → TopControl.World β} {out : Nat → Nat × Nat} {w : TopControl.World α}
    (related : Relation.State R (cw 0) w) (ran : Behaviors.Forever (stepC c externalC depth) cw out) :
    ∃ ws : Nat → TopControl.World α, ws 0 = w ∧ Behaviors.Forever (stepS s externalS depth) ws out ∧
      ∀ n, Relation.State R (cw n) (ws n) :=
  Behaviors.forever (fun _ _ rel o one => refinement d depth .step [] rel o one) ran related

/-! ### The C relation is not empty -/

structure Total (c : Target β) (externalC : Behaviors.Handler β) : Prop where
  external : ∀ f args w, ∃ o, externalC f args w o
  leaf : ∀ p xs w, ∃ o, c.leaf p xs w o
  early : ∀ isa pc word fn xs w, ∃ b, c.early isa pc word fn xs w b
  body : ∀ isa pc word fn xs w i h, ∃ r, c.body isa pc word fn xs w i h r
  drop : ∀ h, ∃ k, c.drop h k
  settle : ∀ w d h, ∃ o, c.settle w d h o
  close : ∀ w h, ∃ o, c.close w h o

theorem tail_total (drop : ∀ h, ∃ k, c.drop h k) (ops : List InnerReturns.Op) (h : β) :
    ∃ k, Tail c.drop ops h k := by
  induction ops generalizing h with
  | nil => exact ⟨h,rfl⟩
  | cons op ops ih =>
    cases op with
    | drop => obtain ⟨m,hm⟩ := drop h; obtain ⟨k,hk⟩ := ih m; exact ⟨k,m,hm,hk⟩
    | _ => exact ih h

theorem finish_total (drop : ∀ h, ∃ k, c.drop h k) (e : Exit) (h : β) : ∃ z, Finish c e h z := by
  cases flag : c.flag h with
  | false =>
    obtain ⟨k,hk⟩ := tail_total drop e.normal h
    refine ⟨.to k,?_⟩
    simp only [Finish,flag]
    cases e.mode <;> exact hk
  | true =>
    cases mode : e.mode with
    | inl ops =>
      obtain ⟨k,hk⟩ := tail_total drop ops h
      exact ⟨.to k,by simp only [Finish,flag,mode]; exact hk⟩
    | inr i => exact ⟨.fails,i,mode,flag⟩

theorem exec_total (total : Total c externalC) (isa : String) (pc word : Nat) (fn : String)
    (xs : List Nat) (w : TopControl.World β) : ∃ o, c.exec isa pc word fn xs w o := by
  unfold Target.exec
  split
  · exact total.leaf _ _ _
  split
  · split
    · exact ⟨_,rfl⟩
    · obtain ⟨b,hb⟩ := total.early isa pc word fn xs w
      cases b with
      | diverges | fails => exact ⟨_,_,hb,rfl⟩
      | to x =>
        obtain ⟨h,d⟩ := x
        cases call : isCall d with
        | none =>
          obtain ⟨o,ho⟩ := total.settle w d h
          exact ⟨o,_,hb,by simp only [call]; exact ho⟩
        | some i =>
          obtain ⟨r,hr⟩ := total.body isa pc word fn xs w i h
          rename_i j _
          have rest : ∃ o, c.after w j i o r := by
            cases r with
            | diverges | fails => exact ⟨_,rfl⟩
            | to post =>
              unfold Target.after
              simp only
              split
              · exact ⟨_,rfl⟩
              · rename_i e _
                obtain ⟨z,hz⟩ := finish_total total.drop e post
                cases z with
                | to k => obtain ⟨o,ho⟩ := total.close w k; exact ⟨o,_,hz,ho⟩
                | diverges | fails => exact ⟨_,_,hz,rfl⟩
          obtain ⟨o,ho⟩ := rest
          exact ⟨o,_,hb,by simp only [call]; exact ⟨r,hr,ho⟩⟩
  · exact ⟨_,rfl⟩

/-- With total phases, every world has an outcome for each bound. Together
with `prefixes`, the refinement is never satisfied by an empty relation. -/
theorem progress (total : Total c externalC) (depth n : Nat) (w : TopControl.World β) :
    ∃ os, Behaviors.Steps (stepC c externalC depth) n w os := by
  apply Behaviors.steps_total
  intro w
  apply Behaviors.run_total
  intro symbol args v
  unfold connect
  split
  · exact total.external _ _ _
  · split
    · simp only
      split
      · exact exec_total total _ _ _ _ _ _
      · exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
end

#print axioms tails
#print axioms unchecked
#print axioms terminal
#print axioms suffix
#print axioms executions
#print axioms link
#print axioms refinement
#print axioms prefixes
#print axioms infinite
#print axioms finish_total
#print axioms exec_total
#print axioms progress
end
end NiuePay.SemanticsThreaded
