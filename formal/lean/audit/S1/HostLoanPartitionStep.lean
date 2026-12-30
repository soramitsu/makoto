import HostLoanOffset

/-! Propagate the input of each successfully executed check. Both range
    operands are read before either destination is updated. Unknown writes
    and moves discard the map. A length read forgets just its destination. -/
namespace Makoto.S1.Raw.Full.Calls.Partition
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def carry (src : Sources) : StmtKind → Option Sources
  | .Let i (.Len _) => some (update src i none)
  | .Let i (.Use o) => if reads o then some (update src i (source src o)) else none
  | .Let i (.Binary op a b) =>
    if reads a && reads b then some (update src i (offset src op a b)) else none
  | .BoundsCheck i o _ => if reads o then some (update src i (source src o)) else none
  | .RangeCheck _ lo hi i j =>
    if reads lo && reads hi then some (update (update src i (source src lo)) j (source src hi))
    else none
  | _ => none

variable {p : Program} {s : State} {d : Change} {v : Values} {src dst : Sources}
  {x : Stmt} {f : Func} {m : Store} {r : Full.Change} {q : Place}
  {lo hi : Operand} {i j : Nat}

theorem bounds (tracked : Tracks src v m) (safe : reads lo = true)
    (ok : Full.perform f m (.BoundsCheck i lo q) = .ok r) :
    r.advice = {} ∧ Tracks (update src i (source src lo)) v r.data := by
  simp only [Full.perform,bindOk,mustOk,reqOk] at ok
  obtain ⟨_,_,_,get,done⟩ := ok
  split at done <;> try contradiction
  simp only [bindOk,mustOk,pureOk,reqOk] at done
  obtain ⟨_,_,_,_,u,set,rfl⟩ := done
  obtain ⟨rfl,known⟩ := read tracked safe get
  exact ⟨rfl,write (t := u) tracked known set⟩

theorem range (tracked : Tracks src v m) (left : reads lo = true) (right : reads hi = true)
    (ok : Full.perform f m (.RangeCheck q lo hi i j) = .ok r) :
    r.advice = {} ∧ Tracks (update (update src i (source src lo)) j (source src hi)) v r.data := by
  simp only [Full.perform,measure,bindOk,mustOk,reqOk] at ok
  obtain ⟨_,_,_,first,done⟩ := ok
  split at done <;> try contradiction
  simp only [bindOk,mustOk] at done
  obtain ⟨_,second,done⟩ := done
  split at done <;> try contradiction
  simp only [bindOk,mustOk,pureOk,reqOk] at done
  obtain ⟨_,_,_,_,_,one,u,two,rfl⟩ := done
  obtain ⟨rfl,a⟩ := read tracked left first
  obtain ⟨rfl,b⟩ := read tracked right second
  exact ⟨rfl,write (t := u) (write tracked a one) b two⟩

theorem carried (tracked : Tracks src v s.live.store) (next : carry src x.kind = some dst)
    (ok : perform p s x.kind = .ok d) :
    plan p d.advice x = .next ∧ Tracks dst v d.data.live.store := by
  obtain ⟨kind,site,sp⟩ := x
  simp only at next ok
  cases kind <;> try contradiction
  case Let k rv =>
    cases rv <;> try contradiction
    case Len =>
      cases next
      simp only [perform,inside,Full.perform,compute,bindOk,mustOk,reqOk,pureOk,
        Prod.exists,Prod.mk.injEq] at ok
      obtain ⟨_,_,_,_,_,⟨_,_,⟨_,_,rfl,rfl⟩,_,put,rfl⟩,rfl⟩ := ok
      exact ⟨rfl,write tracked (fun _ h => nomatch h) put⟩
    case Use o =>
      simp only [carry] at next
      split at next <;> try contradiction
      cases next
      simp only [perform,inside,Full.perform,compute,bindOk,mustOk,reqOk,pureOk,Prod.exists] at ok
      obtain ⟨_,_,_,_,_,⟨_,_,get,_,put,rfl⟩,rfl⟩ := ok
      obtain ⟨rfl,a⟩ := read tracked (by assumption) get
      exact ⟨rfl,write tracked a put⟩
    case Binary op a b =>
      simp only [carry] at next
      split at next <;> try contradiction
      rename_i safe
      cases next
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp safe
      simp only [perform,inside,Full.perform,compute,bindOk,mustOk,reqOk,pureOk,
        Prod.exists,Prod.mk.injEq] at ok
      obtain ⟨_,_,_,_,_,⟨_,_,⟨_,_,aRead,_,_,bRead,_,derived,rfl,rfl⟩,_,put,rfl⟩,rfl⟩ := ok
      obtain ⟨rfl,base⟩ := read tracked left aRead
      obtain ⟨rfl,constant⟩ := read tracked right bRead
      exact ⟨rfl,write tracked (shifted base constant derived) put⟩
  case BoundsCheck =>
    simp only [carry] at next
    split at next <;> try contradiction
    cases next
    simp only [perform,inside,bindOk,mustOk,reqOk,pureOk] at ok
    obtain ⟨_,_,_,_,_,done,rfl⟩ := ok
    obtain ⟨advice,kept⟩ := bounds tracked (by assumption) done
    exact ⟨by simp [plan,advice,atom],kept⟩
  case RangeCheck =>
    simp only [carry] at next
    split at next <;> try contradiction
    rename_i good
    cases next
    simp only [perform,inside,bindOk,mustOk,reqOk,pureOk] at ok
    obtain ⟨_,_,_,_,_,done,rfl⟩ := ok
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨advice,kept⟩ := range tracked left right done
    exact ⟨by simp [plan,advice,atom],kept⟩

#print axioms bounds
#print axioms range
#print axioms carried
end Makoto.S1.Raw.Full.Calls.Partition
