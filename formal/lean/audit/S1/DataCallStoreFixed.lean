import DataCallStoreFacts
import DataCallGenericPublished
import DataCertSteps

/-! A call on a three-byte array. The bounds use only the array's
    declared length. The negative program substitutes the length itself
    for the last valid index. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

open Exchange (byte dst span)
open Generic.Published (builtin record)
namespace FixedSwap

def ty : Ty := .Array byte 3
def args (bad : Bool) : List Arg :=
  [.Mut dst,.Value (.Const (.Int "0" .Usize)),
    .Value (.Const (.Int (if bad then "3" else "2") .Usize))]
def body (bad : Bool) : Block :=
  [⟨.Call none (.Fn 0) (args bad) [],0,span⟩,⟨.Return none,1,span⟩]

def caller (bad : Bool) : Func :=
  ⟨⟨"sample","swap_ends"⟩,true,false,false,false,[],[⟨0,.RefMut⟩],.Unit,
    [⟨.Source "xs" 0,ty,false,false,span⟩],[],[],none,[],[],some (body bad),none,false,span⟩

def program (bad : Bool) : Program :=
  ⟨"sample",["main.mkt"],[],[],[],[],[builtin,caller bad],[],none⟩

def size : Term := .len (.var (.free 0 ty))
def fact : Term := .bin .eq size (.int 3)
def bound (i : Int) : Term := .bin .lt (.int i) size
def site (bad : Bool) : Site :=
  { caller := 1, site := 0, target := 0, args := args bad,
    sym := symbols (program bad) (caller bad) [fact], rows := [],
    vector := vector (caller bad), required := [bound 0,bound (if bad then 3 else 2)] }

def values (xs : List UInt8) : List Value := [Generic.array xs]

theorem accepted (bad : Bool) : accepts places (program bad) = true := by
  cases bad <;> cbv

theorem admissible {xs : List UInt8} (len : xs.length = 3) (bad : Bool) :
    Static.Admissible (program bad) (caller bad) (values xs) := by
  refine ⟨rfl,?_,?_,?_⟩
  · rintro (_|i) v d h k
    · cases h; cases k
      simp [Generic.array,ty,byte,fits,len,List.all_eq_true,Generic.octet,number,Generic.byteOk]
    · simp [values] at h
  · simp [values,Generic.liveSlice]
  · simp [values,Generic.noOwners]

theorem generated (bad : Bool) :
    rows (program bad) (caller bad) builtin (site bad).sym (site bad).vector .SliceSwap
      (site bad).args = some (site bad).required := by
  have left : passes (program bad) (caller bad) (site bad).sym builtin 1 .Value
      (.Value (.Const (.Int "0" .Usize))) = some (.int 0) := by
    change "0".toInt?.map Term.int = _
    rw [show "0".toInt? = some 0 by cbv]
    rfl
  have right : passes (program bad) (caller bad) (site bad).sym builtin 2 .Value
      (.Value (.Const (.Int (if bad then "3" else "2") .Usize))) =
      some (.int (if bad then 3 else 2)) := by
    change (if bad then "3" else "2").toInt?.map Term.int = _
    cases bad <;> cbv
  have formals : builtin.params = [⟨0,.RefMut⟩,⟨1,.Value⟩,⟨2,.Value⟩] := rfl
  change rows _ _ _ _ _ _ (args bad) = _
  simp only [rows,formals,args,Goal.passed,Option.bind_eq_bind]
  rw [left,right]
  cases bad <;> rfl

variable [Meaning]

theorem checked : Checked (site false) (program false) := by
  constructor
  · refine ⟨⟨caller false,rfl,rfl,fun _ _ _ _ mem => nomatch mem⟩,
      caller false,builtin,rfl,rfl,?_⟩
    intro op tag _
    change some HeapOp.SliceSwap = some op at tag
    cases tag
    refine ⟨⟨_,_,_,record,rfl,rfl⟩,generated false,?_⟩
    intro r mem ρ _ facts
    change r.holds (program false) ρ
    have correct : size.val (program false) ρ = .int 3 := facts fact (List.mem_singleton_self _)
    change r ∈ [bound 0,bound 2] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;>
      simp only [bound,Term.holdsLt,Term.valInt,correct,Image.numInt] <;> decide
  · intro f fn
    cases fn; exact ⟨rfl,rfl⟩

def exampleAt (n : Nat) : Valuation
  | .free 0 _ => .node .list (List.replicate n (.int 0))
  | _ => .int 0

omit [Meaning] in
theorem fitsAt (n : Nat) (bad : Bool) :
    ∀ v ∈ (site bad).sym.binders, Fit (program bad) false v.ty (exampleAt n v.name) := by
  intro v mem
  change v ∈ [⟨0,ty,.version 0 0⟩,sizeVar (caller bad),capVar (caller bad)] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · refine .list (by simp) ?_
    intro item inside
    rw [List.eq_of_mem_replicate inside]
    exact .int (by simp)
  · exact .int (by simp)
  · exact .int (by simp)

theorem invalid : ¬ Checked (site true) (program true) := by
  intro pass
  obtain ⟨_,f,g,here,fn,ok⟩ := pass.valid
  cases here; cases fn
  have falseAt := (ok .SliceSwap rfl rfl).2.2 (bound 3) (by exact List.mem_cons.mpr (.inr
    (List.mem_singleton_self _))) (exampleAt 3) (fitsAt 3 true)
  have fail := falseAt (by
    intro h mem
    rw [show h = fact from List.mem_singleton.mp mem]
    rfl)
  exact (Int.lt_irrefl 3) fail

theorem emptyFacts :
    ¬ Checked {site false with sym := symbols (program false) (caller false) []} (program false) := by
  intro pass
  obtain ⟨_,f,g,here,fn,ok⟩ := pass.valid
  cases here; cases fn
  have fail := (ok .SliceSwap rfl rfl).2.2 (bound 0) (List.mem_cons_self ..)
    (exampleAt 0) (fitsAt 0 false) (fun _ h => nomatch h)
  exact (Int.lt_irrefl 0) fail

def wire (bad : Bool) : List UInt8 :=
  match Windows.CoreBytes.encode 256 (Schema.encode (program bad)) with
  | some (n,x) => Cert.Steps.unpack n x
  | none => []

omit [Meaning] in
theorem decoded (bad : Bool) : decodeAt 256 (wire bad) = some (program bad) := by
  cases bad <;> evaluate

#print axioms generated
#print axioms accepted
#print axioms admissible
#print axioms checked
#print axioms invalid
#print axioms emptyFacts
#print axioms decoded
end FixedSwap
end Makoto.S1.Raw.Full.Calls.Separation.Local.Pre.StoreView
