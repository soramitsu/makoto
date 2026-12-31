import HostTypedGroupAudit
import HostTypedLexProof

/-! Two declarations of unequal arity. The first forwards the tuple
    in reversed parameter order, or resets the second argument on a
    direct recursive call. The second reduces the other coordinate
    on the edge back to the first. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
open Schema LexRank.Fixture
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open HostLive.StaticFlow.Dynamic.Declared.Split.Plan
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

def z := Fixture.number (.Local 2)
def forward := Fixture.number (.Call 1 [y,x,lit "0"])

def first : SpecFn :=
  {spec "1" with body := Fixture.number (.If (gt x)
    (Fixture.number (.If (gt y) forward (call (sub x "1") x))) y)}

def second : SpecFn :=
  {spec "1" with
    name := ⟨"main","back"⟩
    params := [0,1,2]
    locals := (spec "1").locals ++ [⟨.Source "z" 0,.MathInt,false,false,sp⟩]
    recursive := false
    decreases := []
    body := Fixture.number (.If (gt x) (call y (sub x "1")) z)}

def table (goal : String) : Schema.Program :=
  {fixture goal with specFns := [first,second]}

def policy : Scheme := [⟨0,[0,1],1⟩,⟨0,[1,0],0⟩]
def raw (goal : String) := Calls.Series.Demo.bytes (table goal)

def rows (n : Int) : Packet :=
  ⟨[(0,[answer n])],[[⟨reset,false⟩],[]],[],[]⟩

theorem exactRows (n : Int) :
    published (rows n) = [.obligation reset,.obligation (answer n)] := rfl

theorem ordered (goal : String) : Groups.check (table goal) policy = true := by
  cbv

theorem existsModel (goal : String) : Follows (table goal) (Groups.model (table goal) policy) :=
  (Groups.interpreted (ordered goal)).1

theorem outside (goal : String) (n : Nat) : LexRank.check (table goal) n = false := by
  cases h : LexRank.check (table goal) n with
  | false => rfl
  | true =>
    have visit := List.all_eq_true.mp h (first,0)
      (List.mem_zipIdx_iff_getElem?.mpr (by rfl))
    change LexRank.inspect 0 first n (fun _ => false) first.body = true at visit
    cases n with
    | zero => contradiction
    | succ k =>
      cases k with
      | zero => simp [first,Fixture.number,LexRank.inspect] at visit
      | succ l =>
        cases l with
        | zero => simp [first,Fixture.number,LexRank.inspect] at visit
        | succ m =>
          simp only [first,Fixture.number,forward,LexRank.inspect,Bool.and_eq_true] at visit
          have bad := visit.1.2.1.2.2
          contradiction

#print axioms exactRows
#print axioms ordered
#print axioms existsModel
#print axioms outside
end Makoto.S1.Raw.Full.Goal.Ranked.LexRank.Groups.Demo
