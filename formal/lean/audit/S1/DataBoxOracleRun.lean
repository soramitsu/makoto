import DataBoxOracleStep

/-! A checked prefix of fallible Box calls, followed by an arbitrary body
    accepted by the one-frame static checker. The suffix can branch, loop,
    destructure the result, unbox a payload or return it. -/
namespace Makoto.S1.Raw.Full.BoxOracle
open Schema Static
set_option autoImplicit false
set_option maxHeartbeats 3000000

def tailOK (p : Program) (f : Func) (code : Block) (st : St) : Bool :=
  match Static.block p f code st with
  | some ⟨none,[]⟩ => true
  | _ => false

def scan (p : Program) (f : Func) : Block → St → Bool
  | [],_ => false
  | x::xs,st =>
    match select x.kind with
    | some (l,i,o) => (check p f st l i o).any fun z => scan p f xs z
    | none => tailOK p f (x::xs) st

def Ready (p : Program) (f : Func) (c : Config Window) (s : State) : Prop :=
  Static.Inv p f c s.store ∨ c.saved = [] ∧ ∃ w st, c.live.stack = [.block w] ∧
    Models p f st s.store ∧ scan p f (machine.rest w) st = true ∧ (machine.rest w).length ≤ s.stock.length

def Next (p : Program) (f : Func) (b : Budget) (c : Config Window) (d : Change) : Prop :=
  typed p f d.data.store = true ∧
  (((step machine p b d.advice c).status = .running ∧ d.result = none ∧
      Ready p f (step machine p b d.advice c).state d.data) ∨
    ((step machine p b d.advice c).status = .returned ∧
      ∃ v, d.result = some v ∧ finish p f d.data.store v = true))

variable {p : Program} {f : Func} {c : Config Window} {b : Budget} {s : State}
variable {oracle : Oracle} {k : StmtKind} {stack : Spine Window}

theorem delegated (ok : Full.perform f s.store k ≠ .error .invalid) :
    perform oracle p f s k = liftX s (Full.perform f s.store k) := by
  unfold perform
  split
  · rename_i l i o picked
    rw [listed picked] at ok
    exact False.elim (ok rfl)
  · rfl

theorem liftedAt (oracle : Oracle) (ok : effectAt machine Full.engine p f s.store stack ≠ .error .invalid) :
    effectAt machine (engine oracle) p f s stack = liftX s (effectAt machine Full.engine p f s.store stack) := by
  cases stack with
  | nil => rfl
  | cons top rest =>
    cases top with
    | block w =>
      cases h : machine.fetch w with
      | none => simp only [effectAt,h]; rfl
      | some pair =>
        obtain ⟨x,w⟩ := pair
        simp only [effectAt,h] at ok ⊢
        exact delegated ok
    | loop l book n => cases book <;> rfl

theorem suffix (closed : Closed p f) (inv : Static.Inv p f c s.store)
    (room : spent machine b c = false) (oracle : Oracle) :
    Safe (effectAt machine (engine oracle) p f s c.live.stack) (Next p f b c) := by
  have next := Static.advance closed inv room
  have ordinary : effectAt machine Full.engine p f s.store c.live.stack ≠ .error .invalid := by
    intro bad
    rw [bad] at next
    have := Static.named.mp next; simp at this
  rw [liftedAt oracle ordinary]
  cases e : effectAt machine Full.engine p f s.store c.live.stack with
  | error why => rw [e] at next; exact next
  | ok d =>
    rw [e] at next
    obtain ⟨shape,⟨go,none,rest⟩ | done⟩ := next
    · exact ⟨shape,.inl ⟨go,none,.inl rest⟩⟩
    · exact ⟨shape,.inr done⟩

/-- The static invariant advances for every oracle. The only errors it can
    expose within budget are the named language faults of the old suffix. -/
theorem advance (closed : Closed p f) (inv : Ready p f c s) (room : spent machine b c = false)
    (distinct : ((engine oracle).books s).Nodup) :
    Safe (effectAt machine (engine oracle) p f s c.live.stack) (Next p f b c) := by
  rcases inv with tail | ⟨alone,w,st,top,models,holds,enoughNames⟩
  · exact suffix closed tail room oracle
  cases rest : machine.rest w with
  | nil => rw [rest] at holds; contradiction
  | cons x xs =>
    rw [rest] at holds enoughNames
    simp only [scan] at holds
    split at holds
    · rename_i l i o picked
      obtain ⟨z,ok,more⟩ := (Option.any_eq_true ..).mp holds
      have here := machine.current w
      rw [rest] at here
      obtain ⟨⟨y,next⟩,found,pair⟩ := Option.map_eq_some_iff.mp here
      change (y,machine.rest next) = (x,xs) at pair
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      obtain ⟨kind,site,span⟩ := y
      have kind' : kind = _ := listed picked
      subst kind
      have within : c.ticks < b.steps := by simpa [spent,top,found] using room
      cases stock : s.stock with
      | nil => simp [stock] at enoughNames
      | cons a as =>
        obtain ⟨u,ran,go,at',safe,post,answer⟩ := progresses closed models stock ok top found within distinct
        rw [ran]
        have size : (machine.rest next).length ≤ u.stock.length := by
          have := enough answer
          simp only [List.length_cons] at enoughNames
          omega
        refine ⟨safe.1,.inl ⟨go,rfl,?_⟩⟩
        change Ready p f (step machine p b {} c).state u
        rw [at']
        exact .inr ⟨alone,next,z,rfl,post,more,size⟩
    · refine suffix closed ⟨alone,st,models,?_⟩ room oracle
      rw [top]
      show Flows p f (machine.rest w) st _
      rw [rest]
      unfold tailOK at holds
      split at holds <;> try contradiction
      rename_i block
      exact ⟨_,block,by simp,by simp⟩

/-- A checked run cannot get stuck or report an invalid Core operation.
    On success Full.correct also accounts for all ownership at every cut. -/
theorem safety (closed : Closed p f) (inv : Ready p f c s)
    (distinct : ((engine oracle).books s).Nodup) (b : Budget) (fuel : Nat) :
    match drive machine (engine oracle) p f b fuel c s with
    | .success out => Correct machine (engine oracle) p f b c s out
    | .rejected why _ _ => why = .limit ∨ Named why := by
  cases eq : drive machine (engine oracle) p f b fuel c s with
  | success out => exact Full.correct (lawful oracle) distinct eq
  | rejected why i ticks =>
    change why = .limit ∨ Named why
    induction fuel generalizing c s with
    | zero => cases eq; exact .inl rfl
    | succ fuel ih =>
      rw [drive] at eq
      cases room : spent machine b c with
      | true => rw [room] at eq; cases eq; exact .inl rfl
      | false =>
        have next := advance closed inv room distinct
        simp only [room,Bool.false_eq_true,if_false] at eq
        cases e : effectAt machine (engine oracle) p f s c.live.stack with
        | error err =>
          rw [e] at next eq
          cases eq
          exact .inr next
        | ok d =>
          rw [e] at next eq
          obtain ⟨shape,h⟩ := next
          have typed' : (engine oracle).shape p f d.data = true := shape
          simp only [typed',if_true] at eq
          rcases h with ⟨go,none,rest⟩ | ⟨done,v,returned,end'⟩
          · have preserved := checkedStep (keeps (lawful oracle) e) distinct typed' none
            rw [go,none] at eq
            cases cut : drive machine (engine oracle) p f b fuel (step machine p b d.advice c).state d.data with
            | success out => rw [cut] at eq; contradiction
            | rejected _ _ _ =>
              rw [cut] at eq; cases eq
              exact ih rest preserved.2.2.1 cut
          · have finish' : (engine oracle).finish p f d.data v = true := end'
            simp [done,returned,finish'] at eq

#print axioms advance
#print axioms safety
end Makoto.S1.Raw.Full.BoxOracle
