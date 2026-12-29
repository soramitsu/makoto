import DataCallCheck
import HostRangeReady

/-! Check console calls that observe an event and leave the frame unchanged.
    For print_bytes the argument is a live shared U8 root or a range whose
    endpoints have already been checked at this root. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

def readyConsoleOutput (p : Schema.Program) (f : Func) (st : Static.St) : Calls.Output → Bool
  | .bytes q => decide (.Io ∈ f.effects) &&
    RangeReady.argument p f st (.Shared q) (.Ref,.Slice (.Int .U8))
  | out => Calls.readyOutput f st out

/-- Console output uses exactly the same checker in the general call
    semantics, including every byte-root and checked range case. -/
theorem readyConsoleAgreement (p : Schema.Program) (f : Func) (st : Static.St) (out : Calls.Output) :
    readyConsoleOutput p f st out = Calls.readyOutput f st out := by
  cases out with
  | literal | scalar => rfl
  | bytes q =>
    obtain ⟨j,proj⟩ := q
    cases proj with
    | nil =>
      simp only [readyConsoleOutput,RangeReady.argument,ScalarReady.argument,Bool.or_false]
      rfl
    | cons z tail =>
      cases z <;> try rfl
      cases tail <;> rfl

#print axioms readyConsoleAgreement

def console (p : Schema.Program) (f : Func) (st : Static.St)
    (dst : Option Nat) (i : Nat) (args : List Arg) (ghosts : List Spec) : Bool :=
  (Calls.printSite p dst i args ghosts).any (readyConsoleOutput p f st)

theorem consoleReady {p : Schema.Program} {f : Func} {st : Static.St} {dst : Option Nat}
    {i : Nat} {args : List Arg} {ghosts : List Spec} (ok : console p f st dst i args ghosts = true) :
    ∃ out, Calls.printSite p dst i args ghosts = some out ∧ readyConsoleOutput p f st out = true :=
  (Option.any_eq_true ..).mp ok

#print axioms consoleReady

/-- The projected byte event reads precisely the checked shared view,
    including the two active range tickets for a ranged operand. -/
theorem consoleBytes {p : Schema.Program} {f : Func} {st : Static.St} {s : Store}
    {q : Schema.Place} (model : Static.Models p f st s) (typed : Full.typed p f s = true)
    (ok : readyConsoleOutput p f st (.bytes q) = true) :
    .Io ∈ f.effects ∧ ∃ bs : Host.Bytes,
      readArg p f s (.Shared q) = some (.shared bs) ∧ RangeSource f s q bs ∧
      Full.view s q true = some (HostLive.encode bs) ∧
      Calls.Output.event s (.bytes q) = some (.inl (bs.map Fin.val)) := by
  simp only [readyConsoleOutput,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨x,read,param,_⟩ := RangeReady.argumentReady model typed ok.2
  cases x with
  | scalar | buffer => simp [Actual.param] at param
  | shared bs =>
    rcases readShared read with ⟨_,eq,shown,source⟩ | ⟨_,bad,_⟩
    · cases eq
      refine ⟨ok.1,bs,read,source,shown,Calls.Output.bytesOfView ?_ ?_ ?_⟩
      · simpa [Constant.value,HostLive.encode,List.map_map,Function.comp_def] using shown
      · intro b member
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
        exact v.isLt
      · rw [List.length_map]
        rcases source with ⟨_,base⟩ | ⟨_,_,i,j,xs,_,base,_,_,_,_,_,limit,_,len⟩
        · exact base.2.1
        · rw [len]
          exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt limit base.2.1)
    · contradiction

#print axioms consoleBytes
end Makoto.S1.HostLive.StaticFlow
