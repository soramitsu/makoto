import DataCallGuardFacts
import DataCallGuardVerify

/-! Compose branch observations, ordinary writes and returning calls.
    The list is derived in execution order. Only facts about live usize
    slots are offered to the regular call-obligation generator. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Facts
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {p : Program} {s t : State} {d e : Change} {i j k h n : Nat}
    {dst : Option Nat} {xs : List Arg} {gs : List Spec} {a : StmtKind}
    {m : Store} {b : Budget} {f g : Func} {c z : Config Window}
    {pairs : List (Nat × Nat)} {yes no : Block} {positive : Bool}

inductive History (p : Program) : Store → List (Nat × Nat) → Prop where
  | empty (m : Store) : History p m []
  | ordinary {s : State} {pairs : List (Nat × Nat)} {a : StmtKind} {d : Change}
      (prior : History p s.live.store pairs) (inside : localAction a)
      (ran : perform p s a = .ok d) :
      History p d.data.live.store (prune (touched a) pairs)
  | observed {s : State} {pairs : List (Nat × Nat)} {i j h : Nat} {positive : Bool}
      {d e : Change} {yes no : Block} (prior : History p s.live.store pairs) (left : i ≠ h) (right : j ≠ h)
      (test : perform p s (compare h i j positive) = .ok d)
      (ran : perform p d.data (.If (.Copy h) yes no) = .ok e) :
      History p e.data.live.store (learn pairs i j h positive e.advice.condition)
  | immediate {s : State} {pairs : List (Nat × Nat)} {k : Nat} {g : Func} {d : Change}
      {dst : Option Nat} {xs : List Arg} {gs : List Spec} (prior : History p s.live.store pairs)
      (direct : p.fns[k]? = some g) (empty : g.body = none)
      (ran : perform p s (.Call dst (.Fn k) xs gs) = .ok d) :
      History p d.data.live.store (prune (dst.toList ++ xs.flatMap claimed) pairs)
  | returnTo {s t : State} {pairs : List (Nat × Nat)} {k n : Nat} {f : Func} {d : Change}
      {dst : Option Nat} {xs : List Arg} {gs : List Spec} {b : Budget} {c z : Config Window}
      (prior : History p s.live.store pairs)
      (ok : call p s dst k xs gs = .ok d)
      (path : Live machine engine p f b n c d.data z t) (back : t.saved.length = s.saved.length)
      (first : ∀ r y a, r < n → Live machine engine p f b r c d.data y a →
        a.saved.length ≠ s.saved.length) :
      History p t.live.store (prune (dst.toList ++ xs.flatMap claimed) pairs)

theorem validHistory (h : History p m pairs) : Valid m pairs := by
  induction h with
  | empty => intro q mem; contradiction
  | ordinary _ inside ran ih => exact localStep ih inside ran
  | observed _ left right test ran ih => exact refreshed ih left right test ran
  | immediate _ direct empty ran ih => exact immediateCall ih direct empty ran
  | returnTo _ ok path back first ih => exact restored ih ok path back first

def wordSlot (f : Func) (i : Nat) : Bool :=
  (f.locals[i]?).any fun d => match d.ty with
    | .Int .Usize => true
    | _ => false

def select (f : Func) (pairs : List (Nat × Nat)) :=
  pairs.filter fun q => wordSlot f q.1 && wordSlot f q.2

theorem typed (ok : wordSlot f i = true) : Word f i := by
  obtain ⟨d,atD,test⟩ := (Option.any_eq_true ..).mp ok
  refine ⟨d,atD,?_⟩
  split at test
  · assumption
  · contradiction

theorem supplied [Meaning] {st : Static.St}
    (model : Static.Models p f st m) (hist : History p m pairs) (args : List Arg) :
    ∀ x ∈ typeFacts p f ++ facts (select f pairs), x.holds p (valuation f m args) := by
  rw [List.forall_mem_append]
  refine ⟨knownFacts model args,justified model ?_ ?_ args⟩
  · intro q hit
    obtain ⟨_,both⟩ := List.mem_filter.mp hit
    exact ⟨typed (Bool.and_eq_true_iff.mp both).1,typed (Bool.and_eq_true_iff.mp both).2⟩
  · exact fun q hit => validHistory hist q (List.mem_filter.mp hit).1

theorem atCall [Meaning] {x : Stmt} {out : List Site} {M : Nat → Nat}
    (inv : Inv Mixed.rule p M c s) (hist : History p s.live.store pairs)
    (site : x.kind = .Call dst (.Fn k) xs gs)
    (caller : p.fns[s.live.fid]? = some f) (callee : p.fns[k]? = some g)
    (need : duties xs ≠ [] ∨ ∃ op, opOf g = some op ∧ demands op = true)
    (decl : Scan.declarations p)
    (made : emit p s.live.fid (facts (select f pairs)) x = some out)
    (pass : ∀ r ∈ out, ∀ q ∈ Scan.questions r, proves q = true) :
    ∃ r ∈ out, r.caller = s.live.fid ∧ r.site = x.site ∧ r.target = k ∧ r.args = xs ∧
      Checked r p ∧ Describes r p f g s.live.store := by
  have rows := yielded decl made
  obtain ⟨r,hit,home,atSite,target,args,equal⟩ :=
    rows.covers out (fun _ h => h) _ _ _ _ _ _ site caller callee need
  have ok := rows.checked r hit fun q h => sound (pass r hit q h)
  refine ⟨r,hit,home,atSite,target,args,ok,describes inv caller ok home ?_⟩
  obtain ⟨_,⟨_,_,stands,_,model,_⟩,_⟩ := inv.both
  cases Option.some.inj (stands.fn.symm.trans caller)
  rw [equal]
  exact supplied model hist _

#print axioms validHistory
#print axioms typed
#print axioms supplied
#print axioms atCall
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView.Guard.Facts
