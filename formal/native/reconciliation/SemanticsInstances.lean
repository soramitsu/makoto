import SemanticsThreaded

/-! Two checks on the threaded statement. First, its Sail side agrees with
the existing deterministic semantics when each choice has one answer. Second,
its premises hold for a model with any mathematical state space, including
states that no fixed register footprint can encode. -/
namespace NiuePay.SemanticsInstances
open TopControl SemanticsDecode InnerPaths InnerEntry InnerRealized InnerReturns SemanticsThreaded
open InnerChain (decoder)
open Behaviors (Run)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

variable {α β : Type}

/-! ### Agreement with the deterministic Sail semantics -/

def single (m : Model α β) : Source α where
  machine := m.machine
  views isa pc fn xs w a := a = m.read isa pc fn xs w
  load := m.load
  store := m.store
  payload := m.payload
  body n args t v := v = m.cpu.sail n args t
  silent _ _ _ := False

theorem delivered (m : Model α β) (w : TopControl.World α) (n : String) (args : List Scalar.Arg)
    (t : Input α) (v : Answer α) : deliver m w (.invoked n args t v) = answered (single m) w v := by
  cases v with
  | ok => rfl
  | thrown t f => cases f <;> rfl

theorem stopped (m : Model α β) (w : TopControl.World α) (t : Input α) (d : Decision) :
    deliver m w (.early t d) = settled (single m) w t d := by
  cases d with
  | exception f => cases f <;> rfl
  | out e => cases e <;> rfl

theorem unique {a : Environment α} {j : Fin 3909} {i : Nat} {side : Bool} {xs ys : List Scalar.Arg}
    (one : Operands a j i side xs) (two : Operands a j i side ys) : xs = ys := by
  obtain ⟨_,_,one⟩ := one
  obtain ⟨_,_,two⟩ := two
  have eq := one.symm.trans two
  cases eq
  rfl

theorem exec_single (m : Model α β) {isa fn : String} {pc word : Nat} {before after : Int}
    {xs : List Nat} (hit : Dispatch.decode false isa word before = (after,.call fn xs))
    (w : TopControl.World α) (o : Outcome α) :
    (single m).exec isa pc word fn xs w o ↔
      o = (body m false isa pc word fn xs w).getD (.outside .contract) := by
  unfold Source.exec SemanticsDecode.body
  cases leaf : Terminal.lookup fn with
  | some p => exact Iff.rfl
  | none =>
    simp only
    by_cases fits : Fits isa word
    case neg => simp only [if_neg fits]; exact Iff.rfl
    simp only [if_pos fits]
    have unlisted : fn ∉ leaves := fun mem => by
      have found := List.all_eq_true.mp leaves_known fn mem
      simp [leaf] at found
    let a := m.read isa pc fn xs w
    obtain ⟨_,j,pos,_,entry⟩ := selectPosition groups a hit unlisted fits
    obtain ⟨t,d,ran⟩ : ∃ t d, run (issued a isa word) j (m.load w) false = (t,d) := ⟨_,_,rfl⟩
    have shape : (∃ j' a' t' d', position fn = some j' ∧ (single m).views isa pc fn xs w a' ∧
        run (issued a' isa word) j' ((single m).load w) false = (t',d') ∧
        match isCall d' with
        | none => o = settled (single m) w t' d'
        | some i => ∃ args, Operands (issued a' isa word) j' i false args ∧
          ((∃ v, (single m).body (decoder j').target args t' v ∧ o = answered (single m) w v) ∨
            ((single m).silent (decoder j').target args t' ∧ o = .outside .total))) ↔
        match isCall d with
        | none => o = settled (single m) w t d
        | some i => ∃ args, Operands (issued a isa word) j i false args ∧
          o = answered (single m) w (m.cpu.sail (decoder j).target args t) := by
      constructor
      · rintro ⟨j',a',t',d',pos',rfl,ran',rest⟩
        cases pos.symm.trans pos'
        cases ran.symm.trans ran'
        cases call : isCall d with
        | none => simpa only [call] using rest
        | some i =>
          simp only [call] at rest ⊢
          obtain ⟨args,ops,⟨v,rfl,eq⟩ | ⟨bad,_⟩⟩ := rest
          · exact ⟨args,ops,eq⟩
          · exact bad.elim
      · intro rest
        refine ⟨j,a,t,d,pos,rfl,ran,?_⟩
        cases call : isCall d with
        | none => simpa only [call] using rest
        | some i =>
          simp only [call] at rest ⊢
          obtain ⟨args,ops,eq⟩ := rest
          exact ⟨args,ops,.inl ⟨_,rfl,eq⟩⟩
    refine Iff.trans shape ?_
    simp only [pos]
    change _ ↔ o = ((complete m.cpu (issued a isa word) j (m.load w) false).bind
      (fun out => some (deliver m w out))).getD (.outside .contract)
    unfold complete
    simp only [ran]
    cases call : isCall d with
    | none =>
      cases d with
      | exception f =>
        simp only [Option.bind_some,Option.getD_some]
        rw [stopped]
      | out e =>
        cases e with
        | call i => simp [isCall] at call
        | _ =>
          simp only [Option.bind_some,Option.getD_some]
          rw [stopped]
    | some i =>
      have shape : d = .out (.call i) := by
        unfold isCall at call
        split at call
        · cases call; rfl
        · cases call
      subst shape
      have ranC := (same _ _ _).trans ran
      obtain ⟨_,bound,label,guard,args,_,values⟩ := InnerInvocation.arguments _ j _ t i ranC entry
      obtain ⟨e,found,_,_⟩ := InnerExitIndex.lookup _ _ label
      have ops : Operands (issued a isa word) j i false args := ⟨bound,guard,values false⟩
      simp only [send,dif_pos bound,dif_pos guard,values false,found,answer,Bool.false_eq_true,
        if_false,Option.bind_some,Option.getD_some,delivered]
      constructor
      · rintro ⟨xs,other,rfl⟩
        rw [unique other ops]
      · exact fun eq => ⟨args,ops,eq⟩

/-- The previous Sail runs are exactly the runs of the relational source. -/
theorem agreement (m : Model α β) (other : TopControl.Handler α) (depth : Nat) (proc : Proc)
    (args : List Nat) (w : TopControl.World α) (o : Outcome α) :
    Run sail (connect (single m).exec (fun f xs v r => r = other f xs v) false) depth proc args w o ↔
      o = run sail (handlers m other false) depth proc args w := by
  apply Behaviors.run_graph
  intro symbol xs v r
  unfold connect handlers TopControl.link
  cases instructionSet symbol with
  | none => exact Iff.rfl
  | some isa =>
    match xs with
    | [] | [_] | _::_::_::_ => exact Iff.rfl
    | [pc,word] =>
      simp only
      cases hit : Dispatch.decode false isa word v.see with
      | mk after event =>
        cases event with
        | undefined | constrained => exact Iff.rfl
        | call fn ys => exact exec_single m hit _ r

/-! ### An instance over any state space -/

/-- A second machine with its own state type, private storage that every
cleanup changes and separate slots for the state inside a body. -/
structure Mirror (α : Type) where
  aux : α
  env : Option (Environment α)
  inner : Option (Input α)
  answer : Option (Answer α)
  scratch : Nat

def down (w : TopControl.World (Mirror α)) : TopControl.World α := ⟨w.reg,w.see,w.aux.aux⟩
def up (n : Nat) (w : TopControl.World α) : TopControl.World (Mirror α) :=
  ⟨w.reg,w.see,⟨w.aux,none,none,none,n⟩⟩

def raise (n : Nat) : Outcome α → Outcome (Mirror α)
  | .ok w a b => .ok (up n w) a b
  | .thrown w e => .thrown (up n w) e
  | .stop w => .stop (up n w)
  | .outside why => .outside why

def Same (h : Mirror α) (x : α) : Prop := h.aux = x

theorem raised (n : Nat) (o : Outcome α) : Relation.Result Same (raise n o) o := by
  cases o <;> constructor <;> exact ⟨rfl,rfl,rfl⟩

theorem lowered {cw : TopControl.World (Mirror α)} {w : TopControl.World α}
    (rel : Relation.State Same cw w) : down cw = w := by
  obtain ⟨r,s,a⟩ := rel
  cases w
  simp only [down] at *
  cases r; cases s; cases a
  rfl

open Classical in
def mirror (m : Model α β) : Target (Mirror α) where
  leaf p xs cw o := o = raise (cw.aux.scratch+1) (Terminal.enter true p Terminal.cm m.machine xs (down cw))
  early isa pc word fn xs cw b := match position fn with
    | none => b = .fails
    | some j =>
      let a := m.read isa pc fn xs (down cw)
      let r := run (issued a isa word) j (m.load (down cw)) true
      b = .to ({cw.aux with env := some a, inner := some r.1, scratch := cw.aux.scratch+1},r.2)
  body isa _ word fn _ _ i h r := match position fn,h.env,h.inner with
    | some j,some a,some t =>
      if ops : ∃ args, Operands (issued a isa word) j i true args then
        r = .to {h with answer := some (m.cpu.sail (decoder j).target (Classical.choose ops) t),
                        scratch := h.scratch+1}
      else r = .fails
    | _,_,_ => r = .fails
  drop h k := k = {h with scratch := h.scratch+1}
  flag h := match h.answer with
    | some (.thrown _ _) => true
    | _ => false
  settle cw d h o := match h.inner with
    | some t => o = raise h.scratch (settled (single m) (down cw) t d)
    | none => o = .outside .helper
  close cw h o := match h.answer with
    | some v => o = raise h.scratch (answered (single m) (down cw) v)
    | none => o = .outside .helper

/-- Bodies that return normally keep the pending flag clear. -/
def Quiet (m : Model α β) := ∀ n args t, ∃ u, m.cpu.sail n args t = .ok u

theorem mirror_total (m : Model α β) (other : TopControl.Handler α) :
    Total (mirror m) (fun f xs cw o => o = raise cw.aux.scratch (other f xs (down cw))) where
  external _ _ _ := ⟨_,rfl⟩
  leaf _ _ _ := ⟨_,rfl⟩
  early _ _ _ _ _ _ := by simp only [mirror]; split <;> exact ⟨_,rfl⟩
  body _ _ _ _ _ _ _ _ := by
    simp only [mirror]
    split
    · split <;> exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  drop _ := ⟨_,rfl⟩
  settle _ _ _ := by simp only [mirror]; split <;> exact ⟨_,rfl⟩
  close _ _ := by simp only [mirror]; split <;> exact ⟨_,rfl⟩

theorem mirror_duties (m : Model α β) (quiet : Quiet m) (other : TopControl.Handler α) :
    Duties Same (fun _ a h t => h.env = some a ∧ h.inner = some t)
      (fun _ h v => h.answer = some v) (mirror m) (single m)
      (fun f xs cw o => o = raise cw.aux.scratch (other f xs (down cw)))
      (fun f xs w o => o = other f xs w) where
  external := by
    intro _ _ _ cw w rel o ran
    cases ran
    exact ⟨_,rfl,lowered rel ▸ raised _ _⟩
  leaf := by
    intro _ _ _ _ _ cw w p o at_ _ ran
    cases ran
    exact lowered at_.worlds ▸ raised _ _
  early := by
    intro isa pc word fn xs cw w j b at_ _ pos ran
    simp only [mirror,pos] at ran
    subst ran
    rw [lowered at_.worlds]
    exact ⟨_,_,_,_,rfl,rfl,rfl,rfl,rfl⟩
  settle := by
    intro _ _ _ _ _ cw w _ _ h t d o at_ _ _ _ holds ran
    simp only [mirror,holds.2] at ran
    subst ran
    exact lowered at_.worlds ▸ raised _ _
  body := by
    intro isa pc word fn xs cw w j a h t i args r _ pos _ holds ops ran
    simp only [mirror,pos,holds.1,holds.2] at ran
    rw [dif_pos ⟨args,ops⟩] at ran
    subst ran
    simp only
    rw [unique (Classical.choose_spec (⟨args,ops⟩ : ∃ args, Operands _ j i true args)) ops]
    refine ⟨⟨_,rfl,rfl⟩,fun _ _ _ _ => ?_⟩
    obtain ⟨u,eq⟩ := quiet (decoder j).target args t
    simp only [mirror,eq]
  drop := by
    intro _ h k v kept ran
    cases ran
    exact kept
  close := by
    intro cw w h v o rel kept ran
    simp only [mirror,kept] at ran
    subst ran
    exact lowered rel ▸ raised _ _

/-- The threaded theorem applied to the instance. No bound on the state
space appears, and every run has an outcome. -/
theorem instance_runs (m : Model α β) (quiet : Quiet m) (other : TopControl.Handler α)
    (depth n : Nat) (w : TopControl.World α) (k : Nat) :
    (∃ os, Behaviors.Steps (stepC (mirror m)
      (fun f xs cw o => o = raise cw.aux.scratch (other f xs (down cw))) depth) n (up k w) os) ∧
    ∀ os, Behaviors.Steps (stepC (mirror m)
      (fun f xs cw o => o = raise cw.aux.scratch (other f xs (down cw))) depth) n (up k w) os →
      ∃ qs, Behaviors.Steps (stepS (single m) (fun f xs w o => o = other f xs w) depth) n w qs ∧
        Relation.Trace Same os qs := by
  have start : Relation.State Same (up k w) w := {regs := rfl, see := rfl, aux := (rfl : w.aux = w.aux)}
  exact ⟨progress (mirror_total m other) depth n _,
    fun _ ran => prefixes (mirror_duties m quiet other) depth n start ran⟩

#print axioms exec_single
#print axioms agreement
#print axioms mirror_total
#print axioms mirror_duties
#print axioms instance_runs
end
end NiuePay.SemanticsInstances
