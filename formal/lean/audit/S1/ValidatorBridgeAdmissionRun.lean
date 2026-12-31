import ValidatorBridgeAdmissionChain
import ValidatorBridgeAdmissionMove

/-! The same Core function returns each linked input unchanged through
    twenty successors. At twenty-one successors even an arbitrarily large
    task budget cannot make the argument pass the runtime type check. -/
namespace Makoto.S1.ValidatorBridge.Flow.Joins.Admission.Examples
open Schema Raw Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def span : Span := ⟨0,0,0⟩
def slot : LocalDecl := ⟨.Source "head" 0,.Struct 0,false,false,span⟩
def forward : Func := {recursiveFn with locals := [slot],ret := .Struct 0,body := some (Move.code 0 span)}
def forwardPkg : Schema.Program := {Entry.Cases.pkg forward with types := [.Struct node]}

theorem line : Move.Function forward slot 0 span := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem chainOwners (n : Nat) : (chain n).owners = (List.range n).reverse := by
  induction n with
  | zero => simp [chain,Value.owners,Kind.owns]
  | succ n ih => simp [chain,Value.owners,Kind.owns,ih,List.range_succ]

theorem admitted (n : Nat) (small : n ≤ 20) : Move.Arg forwardPkg slot (chain n) := by
  have checks (h : Bool) : fits forwardPkg h 64 (.Struct 0) (chain n) = true :=
    (chainDepth rfl n 64 h).trans (decide_eq_true (by omega))
  exact ⟨checks true,checks false,by rw [chainOwners]; exact (List.reverse_perm _).nodup_iff.mpr List.nodup_range⟩

theorem runs (n steps depth fuel : Nat) (small : n ≤ 20) :
    enter forwardPkg 5 [chain n] ⟨steps+1,depth+1⟩ (fuel+1) = .success (Move.answer 5 0 span (chain n)) :=
  Move.ran rfl line (admitted n small) steps depth fuel

theorem tooDeep (n steps depth fuel : Nat) (large : 21 ≤ n) :
    enter forwardPkg 5 [chain n] ⟨steps,depth+1⟩ fuel = .rejected .invalid 0 0 := by
  have index : forwardPkg.fns[5]? = some forward := rfl
  have found : beginAt machine forwardPkg 5 = some ⟨start machine 5 (Move.code 0 span),[],0⟩ := rfl
  have fails : fits forwardPkg true 64 slot.ty (chain n) = false :=
    (chainDepth rfl n 64 true).trans (decide_eq_false (by omega))
  have live := Static.hasLive (wellFormed (p := forwardPkg) rfl n)
  have refused : init forwardPkg forward [chain n] = none := by
    simp [init,line.params,line.locals,slotKinds,line.plain,live,typed,fails,guard]
  simp only [enter,Nat.succ_ne_zero,if_false,index,found,refused]

theorem notStatic : Static.function forwardPkg forward = false := by
  cases h : Static.function forwardPkg forward with
  | false => rfl
  | true =>
    have top : Static.bounded forwardPkg 64 (.Struct 0) = true := (Static.closedOf h).ret
    have cycle : Path forwardPkg (.Struct 0) (.Struct 0) :=
      .next (.field (a := nextField) (d := node) rfl (.head _)) (.next (.option _) (.one (.box _)))
    rw [cyclic cycle 64] at top
    contradiction

#print axioms line
#print axioms chainOwners
#print axioms admitted
#print axioms runs
#print axioms tooDeep
#print axioms notStatic
end Makoto.S1.ValidatorBridge.Flow.Joins.Admission.Examples
