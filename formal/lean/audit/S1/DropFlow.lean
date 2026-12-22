import DropActions
import Soundness

/-! Control proof for affine subtrees. Execution uses S1.Run. The
static summary keeps a separate mask for each reachable continuation.
Only normal completion passes a mask to a following statement. -/
namespace Makoto.S1.Drops

deriving instance DecidableEq for Flow

abbrev Body := Code Store Unit
abbrev Exits := Flow Unit → Option Holes

def one (x : Flow Unit) (h : Holes) : Exits := fun y => if y = x then some h else none

def join : Option Holes → Option Holes → Option Holes
  | none,b => b
  | a,none => a
  | some a,some b => some (merge a b)

def branch (a b : Exits) : Exits := fun x => join (a x) (b x)
def seq (a b : Exits) : Exits := fun x =>
  if x = .next then b x else join (a x) (b x)

def At (layout : Layout) (state : Option Holes) (s : Store) :=
  ∃ h, state = some h ∧ Models layout h s

def Summary (layout : Layout) (out : Exits) : Post Store Unit := fun s x => At layout (out x) s

-- Checks is a rule about the actual S1 verification conditions.
-- The continuation need only hold for the summarized destinations.
def Checks (layout : Layout) (start : Holes) (code : Body) (out : Exits) : Prop :=
  ∀ (prog : Program Store Unit) (caller : Nat × Store), (prog.lookup caller.1).total = false →
    ∀ (Q : Post Store Unit), (∀ s x, Summary layout out s x → Q s x) →
      ∀ s, Models layout start s → wp prog caller code Q s

variable {layout : Layout} {s : Store} {h k : Holes} {a b : Option Holes}
    {r u : Exits} {c d : Body} {p : Path} {action : Action} {n : Nat}

theorem joined (h : At layout a s ∨ At layout b s) : At layout (join a b) s := by
  rcases h with ⟨x,rfl,input⟩ | ⟨y,rfl,input⟩
  · cases b with
    | none => exact ⟨_,rfl,input⟩
    | some _ => exact ⟨_,rfl,merged (.inl input)⟩
  · cases a with
    | none => exact ⟨_,rfl,input⟩
    | some _ => exact ⟨_,rfl,merged (.inr input)⟩

theorem single {x : Flow Unit} : Summary layout (one x h) s x ↔ Models layout h s := by
  simp [Summary,At,one]

theorem atom (ok : allowed h p action = true) :
    Checks layout h (.act (.checked (step layout p action))) (one .next (after h p action)) := by
  intro prog caller _ Q next s input
  have result := performed input ok
  refine ⟨⟨_,result⟩,?_⟩
  intro t done
  cases Except.ok.inj (result.symm.trans done)
  exact next _ _ (single.mpr (changed input ok))

theorem exit : Checks layout h (.ret fun _ => ()) (one (.ret ()) h) := by
  intro prog caller _ Q next s input
  exact next _ _ (single.mpr input)

theorem skip : Checks layout h .skip (one .next h) := by
  intro prog caller _ Q next s input
  exact next _ _ (single.mpr input)

theorem brk : Checks layout h (.brk n) (one (.brk n) h) := by
  intro prog caller _ Q next s input
  exact next _ _ (single.mpr input)

theorem cont : Checks layout h (.cont n) (one (.cont n) h) := by
  intro prog caller _ Q next s input
  exact next _ _ (single.mpr input)

theorem Checks.collapse (body : Checks layout k c r) (typed : Subtree layout p n)
    (ok : Drops.collapse h p n = some k) : Checks layout h c r := by
  intro prog caller partialFn Q next s input
  exact body prog caller partialFn Q next s (collapsed typed ok input)

theorem Checks.branch (test : Store → Bool)
    (left : Checks layout h c r) (right : Checks layout h d u) :
    Checks layout h (.branch test c d) (Drops.branch r u) := by
  intro prog caller partialFn Q next s input
  exact ⟨fun _ => left prog caller partialFn Q (fun t x ok => next t x (joined (.inl ok))) s input,
    fun _ => right prog caller partialFn Q (fun t x ok => next t x (joined (.inr ok))) s input⟩

theorem Checks.seq (left : Checks layout h c r) (edge : r .next = some k)
    (right : Checks layout k d u) :
    Checks layout h (.seq c d) (Drops.seq r u) := by
  intro prog caller partialFn Q next s input
  rw [wp]
  apply left prog caller partialFn _ _ s input
  intro t x done
  by_cases eq : x = .next
  · subst x
    obtain ⟨m,found,valid⟩ := done
    cases edge.symm.trans found
    refine right prog caller partialFn Q ?_ t valid
    intro v y ok
    apply next
    unfold Summary Drops.seq
    split
    · exact ok
    · exact joined (.inr ok)
  · have accept : Q t x := by
      apply next
      unfold Summary Drops.seq
      rw [if_neg eq]
      exact joined (.inl done)
    cases x <;> first | exact accept | contradiction

-- The invariant can be obtained by iteration. Soundness requires the
-- final back-edge check, independent of how the candidate was found.
def rounds (inv : Holes) (out : Exits) : Exits :=
  fun x => if back x then some inv else out (unwind x)

theorem Checks.loop (body : Checks layout h c r)
    (edges : ∀ s x, Summary layout r s x → Summary layout (rounds h u) s x) :
    Checks layout h (.loop (Models layout h) (measureOrder fun _ => 0) c) u := by
  intro prog caller partialFn Q next s input
  refine ⟨input,?_⟩
  intro t inv
  apply body prog caller partialFn _ _ t inv
  intro v x ok
  have out := edges v x ok
  unfold Summary rounds at out
  unfold loopPost
  split
  · rename_i repeatEdge
    rw [if_pos repeatEdge] at out
    obtain ⟨_,eq,valid⟩ := out
    cases eq
    exact ⟨valid,fun total => by rw [partialFn] at total; contradiction⟩
  · rename_i stop
    rw [if_neg stop] at out
    exact next _ _ out

def program (layout : Layout) (start : Holes) (body : Body) (own : Path → Bool) :
    Program Store Unit where
  lookup _ := ⟨body,Models layout start,fun _ t _ => Settled layout own t,false⟩
  order := measureOrder fun _ => 0

def Complete (layout : Layout) (own : Path → Bool) (r : Exits) :=
  ∀ x k, r x = some k → x = .ret () ∧ returned layout own k = true

theorem Checks.goals {own : Path → Bool} (body : Checks layout h c r)
    (done : Complete layout own r) : AllGoals (program layout h c own) := by
  intro id s pre
  apply body _ (id,s) rfl _ _ s pre
  rintro t x ⟨k,found,input⟩
  obtain ⟨rfl,ok⟩ := done x k found
  exact accounted input ok

theorem safe {own : Path → Bool} {t : Store} {x : Flow Unit} {g : Prop}
    (body : Checks layout h c r) (done : Complete layout own r)
    (input : Models layout h s) (run : Run (program layout h c own) c s t x g) :
    g ∧ (x = .cut ∨ x = .ret () ∧ Settled layout own t) := by
  obtain ⟨valid,stop | ⟨_,ret,post⟩⟩ := (sound (body.goals done)).safe 0 s input t x g run
  · exact ⟨valid,.inl stop⟩
  · exact ⟨valid,.inr ⟨ret,post⟩⟩

end Makoto.S1.Drops
