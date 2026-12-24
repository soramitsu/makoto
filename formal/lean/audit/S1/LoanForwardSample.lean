import LoanForwardEvidence

namespace Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample
open NativeProof CoreJson Windows Sequence Forward
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def a : Change := ⟨[0,0],10,101⟩
def b : Change := ⟨[1,0],4,197⟩
def c : Change := ⟨[0,0],2,79⟩

def scripts : Scripts
  | 5 => [a]
  | 6 => [b]
  | 7 => [a,c,b]
  | 8 => [a,c,b,a]
  | 9 => [a,c,b,a,a,c,b,b]
  | _ => []

def table (x y z : Ticket) : Oracle
  | 5,0 => some x
  | 6,0 => some y
  | 7,1 => some z
  | _,_ => none

def tickets := table ticket1 ticket2 ticket3

def sig (i : Nat) := ((g.env id).lookup i).getD ⟨[],[],[],[],[],none⟩
def initial (i : Nat) := ((p.fns[i]?).map scope).getD ⟨"",fun _ => none,fun _ => 0⟩

def edit1 (t : Ticket) : Edit := ⟨0,1,⟨0,[.field 0,.field 0]⟩,1,10,101,t⟩
def edit2 (t : Ticket) : Edit := ⟨0,1,⟨0,[.field 1,.field 0]⟩,1,4,197,t⟩
def edit3 (t : Ticket) : Edit := ⟨1,2,⟨0,[.field 0,.field 0]⟩,1,2,79,t⟩

def later := (initial 7).returned (plan 5)

theorem gate1 :
    (fun t => (edit1 t).pass g.types (sig 5) (initial 5) (inputs (sig 5))) =
    (fun t => true && (t.check "main::left#s0.bounds.1" "x0_d" layout1 limit1).isSome) := by
  core_refl
theorem gate2 :
    (fun t => (edit2 t).pass g.types (sig 6) (initial 6) (inputs (sig 6))) =
    (fun t => true && (t.check "main::right#s0.bounds.1" "x0_d" layout2 limit2).isSome) := by
  core_refl
theorem gate3 :
    (fun t => (edit3 t).pass g.types (sig 7) later (inputs (sig 7))) =
    (fun t => true && (t.check "main::swap#s1.bounds.1" "x1_d" layout3 limit3).isSome) := by
  core_refl

theorem left :
    (fun x y z => item p g id (table x y z) scripts 5) =
    (fun x _ _ => decide ((region g.types (sig 5) (initial 5) (inputs (sig 5)) [edit1 x]).map
       Segment.actions = some [a])) := by
  core_refl

theorem right :
    (fun x y z => item p g id (table x y z) scripts 6) =
    (fun _ y _ => decide ((region g.types (sig 6) (initial 6) (inputs (sig 6)) [edit2 y]).map
       Segment.actions = some [b])) := by
  core_refl

def suffix (x y z : Ticket) := collect (g.env id) 7 (sig 7) (table x y z 7) scripts later
  (inputs (sig 7)) (.call (instructions [edit3 z]) 3 (plan 6) (.done []))

theorem swap :
    (fun x y z => item p g id (table x y z) scripts 7) =
    (fun x y z => decide (((suffix x y z).bind fun after => some ([a] ++ after)) = some [a,c,b])) := by
  core_refl

theorem parsed :
    (fun x y z => localPart (g.env id).types (sig 7) (table x y z 7) later
      (inputs (sig 7)) (instructions [edit3 z])) =
    (fun _ _ z => region g.types (sig 7) later (inputs (sig 7)) [edit3 z]) := by
  core_refl

theorem leaf1 : item p g id tickets scripts 5 = true := by
  unfold tickets
  rw [congrFun (congrFun (congrFun left ticket1) ticket2) ticket3,region,
      congrFun gate1 ticket1,grant1]
  rfl

theorem leaf2 : item p g id tickets scripts 6 = true := by
  unfold tickets
  rw [congrFun (congrFun (congrFun right ticket1) ticket2) ticket3,region,
      congrFun gate2 ticket2,grant2]
  rfl

theorem middle : item p g id tickets scripts 7 = true := by
  unfold tickets
  rw [congrFun (congrFun (congrFun swap ticket1) ticket2) ticket3,suffix,collect,
      congrFun (congrFun (congrFun parsed ticket1) ticket2) ticket3,
      region,congrFun gate3 ticket3,grant3]
  core_refl

theorem accepted : Forward.verify p g id tickets scripts = true := by
  change [0,1,2,3,4,5,6,7,8,9,10].all (item p g id tickets scripts) = true
  simp only [List.all_cons,List.all_nil,leaf1,leaf2,middle]
  core_refl

theorem receivedGuarantee : ∀ q, CoreBytes.Projected raw Schema.decode q →
    Sequence.graph q = some g ∧ Forward.verify q g id tickets scripts = true ∧
      Summary.Guarantee (post (g.env id) scripts) (g.env id) :=
  Forward.release projected received accepted

end Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample
