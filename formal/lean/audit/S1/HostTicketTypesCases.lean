import HostTicketTypes

/-! An immutable temporary is sufficient for the runtime to write a ticket.
    The static rule also requires the destination type, for both ends of a
    range. The programs here differ only in those declared types. -/
namespace Makoto.S1.HostLive.TicketCases
open Schema Raw Full
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def decl (a b : IntTy) : Func :=
  ⟨⟨"checks","read"⟩,false,false,false,false,[],[⟨0,.Value⟩],.Unit,
   [⟨.Source "buf" 0,.Array (.Int .U8) 1,false,false,⟨0,0,0⟩⟩,
    ⟨.Temp 0,.Int a,false,false,⟨0,0,0⟩⟩,⟨.Temp 1,.Int b,false,false,⟨0,0,0⟩⟩],
   [],[],none,[],[],some [],none,false,⟨0,0,0⟩⟩

private def program (a b : IntTy) : Schema.Program :=
  ⟨"checks",[],[],[],[],[],[decl a b],[],some 0⟩

private def stat (a b : IntTy) : StmtKind → Option Static.St :=
  Static.atomic (program a b) (decl a b) (Static.begin (decl a b))

private def index : StmtKind := .BoundsCheck 1 (.Const (.Int "0" .Usize)) ⟨0,[]⟩
private def range : StmtKind :=
  .RangeCheck ⟨0,[]⟩ (.Const (.Int "0" .Usize)) (.Const (.Int "1" .Usize)) 1 2

private def bytes : Full.Value := .node .array [number 3 .U8]
private def before : Store := ⟨[bytes,Full.empty,Full.empty],[],[]⟩
private def afterIndex : Store := ⟨[bytes,number 0 .Usize,Full.empty],[],[⟨0,[],1,1,0⟩]⟩
private def afterRange : Store :=
  ⟨[bytes,number 0 .Usize,number 1 .Usize],[],[⟨0,[],1,1,0⟩,⟨0,[],2,1,1⟩]⟩

theorem start (a b : IntTy) :
    Full.init (program a b) (decl a b) [bytes] = some before ∧ TicketTypes (decl a b) before := by
  exact ⟨by cbv,TicketTypes.empty rfl⟩

theorem indexWrites (a b : IntTy) : Full.perform (decl a b) before index = .ok {data := afterIndex} := by
  cbv

theorem indexChecked : (stat .Usize .Usize index).isSome = true ∧
    TicketTypes (decl .Usize .Usize) afterIndex := by
  exact ⟨by cbv,by simp [TicketTypes,decl,afterIndex]⟩

theorem indexRejected : stat .I64 .Usize index = none ∧
    ¬TicketTypes (decl .I64 .Usize) afterIndex := by
  exact ⟨by cbv,by simp [TicketTypes,decl,afterIndex]⟩

theorem rangeWrites (a b : IntTy) : Full.perform (decl a b) before range = .ok {data := afterRange} := by
  cbv

theorem rangeChecked : (stat .Usize .Usize range).isSome = true ∧
    TicketTypes (decl .Usize .Usize) afterRange := by
  exact ⟨by cbv,by simp [TicketTypes,decl,afterRange]⟩

theorem lowRejected : stat .I64 .Usize range = none ∧
    ¬TicketTypes (decl .I64 .Usize) afterRange := by
  exact ⟨by cbv,by simp [TicketTypes,decl,afterRange]⟩

theorem highRejected : stat .Usize .I64 range = none ∧
    ¬TicketTypes (decl .Usize .I64) afterRange := by
  exact ⟨by cbv,by simp [TicketTypes,decl,afterRange]⟩

theorem overwritten :
    afterRange.replace 2 (number 0 .Usize) =
      some ⟨[bytes,number 0 .Usize,number 0 .Usize],[],[⟨0,[],1,1,0⟩]⟩ := by
  cbv

#print axioms indexRejected
#print axioms lowRejected
#print axioms highRejected
end Makoto.S1.HostLive.TicketCases
