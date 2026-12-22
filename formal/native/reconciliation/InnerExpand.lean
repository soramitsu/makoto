import RequestRows
import InnerGuardedRows

/-! Evaluate the actual request arguments with the qualified SIMD tables.
The local result is retained for operand evaluation. No architectural
register changes on return, reserved encoding or failed assertion. -/
namespace NiuePay.InnerExpand
open InnerPaths InnerRequests ExecutionOperands OperandMachine
open ExecutionHelpers (Result Pattern)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
noncomputable section

def code : Pieces → ExecutionWrites.Expr
  | .field f => .field f
  | .literal _ n _ => .num n
  | .join a b => .join b.width (code a) (code b)

theorem eval_code (f : ExecutionWrites.Frame) (p : Pieces) (ok : p.width ≤ 32) :
    ExecutionWrites.eval f false (code p) = ((p.read f.word).toNat : Int) := by
  induction p with
  | field f => rfl
  | literal w n h =>
    change (n : Int) = (BitVec.ofNat w n).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  | join a b ha hb =>
    have lim : a.width+b.width ≤ 32 := ok
    have hi : (a.read f.word).toNat < 2^(64-b.width) :=
      Nat.lt_of_lt_of_le (a.read f.word).isLt (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [code,ExecutionWrites.eval,ha (by omega),hb (by omega),
      ExecutionWrites.append,Bool.false_eq_true,↓reduceIte,Int.toNat_natCast,
      Pieces.read,BitVec.toNat_append,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (b.read f.word).isLt]
    rw [← BitVec.toNat_append]
    rfl

structure Shape where
  op : Pieces
  mode : Pieces
  data : Pieces
  first : op.width = 1
  second : mode.width = 4
  third : data.width = 8

def terms (x : Shape) := [code x.op,code x.mode,code x.data]

def values (x : Shape) (word : Nat) : List Int :=
  [(x.op.read word).toNat,(x.mode.read word).toNat,(x.data.read word).toNat]

def supplied (x : Shape) (word : Nat) (r : Registers) :=
  vector false r (BitVec.ofNat 1 (x.op.read word).toNat)
    (BitVec.ofNat 4 (x.mode.read word).toNat) (BitVec.ofNat 8 (x.data.read word).toNat)

variable {σ : Type}

theorem arguments (m : Machine σ) (s : Store σ) (site : Site) (x : Shape) (c : Bool)
    (h : site.arguments = terms x) :
    (request m s site c).arguments = values x m.lengths.word := by
  have o := x.first
  have n := x.second
  have i := x.third
  cases c <;> simp only [request,h,terms,List.map_cons,List.map_nil,ExecutionWrites.expression,
     eval_code _ x.op (by omega),eval_code _ x.mode (by omega),eval_code _ x.data (by omega)] <;> rfl

def answer (c : Bool) (r : Registers) : List Int → Result
  | [o,m,x] =>
    if 0 ≤ o ∧ o < 2 ∧ 0 ≤ m ∧ m < 16 ∧ 0 ≤ x ∧ x < 256 then
      vector c r (BitVec.ofNat 1 o.toNat) (BitVec.ofNat 4 m.toNat) (BitVec.ofNat 8 x.toNat)
    else .missing
  | _ => .missing

theorem answers (r : Registers) (args : List Int) :
    answer true r args = answer false r args := by
  simp only [answer,vector_eq]

theorem actual (m : Machine σ) (s : Store σ) (site : Site) (x : Shape) (c : Bool)
    (h : site.arguments = terms x) (r : Registers) :
    answer c r (request m s site c).arguments = supplied x m.lengths.word r := by
  have hu := (x.op.read m.lengths.word).isLt
  have hv := (x.mode.read m.lengths.word).isLt
  have hw := (x.data.read m.lengths.word).isLt
  rw [show 2^x.op.width = 2 by rw [x.first]] at hu
  rw [show 2^x.mode.width = 16 by rw [x.second]] at hv
  rw [show 2^x.data.width = 256 by rw [x.third]] at hw
  rw [arguments _ _ _ _ _ h,values,answer,if_pos (by omega)]
  cases c <;> simp only [Int.toNat_natCast,supplied,vector_eq]

inductive Status where
  | normal | reserved | assertion | missing
  deriving DecidableEq

def status : Result → Status
  | .supplied (.word 64 _) => .normal
  | .reserved => .reserved
  | .assertion => .assertion
  | _ => .missing

def outcome (a supported : Bool) (i : Nat) :=
  if i = 31 then
    if a then Status.reserved else if supported then Status.normal else Status.assertion
  else Status.normal

def ok (a support : Bool) (i : Fin 32) : Bool :=
  match (ExecutionHelpers.fromSail.simd a support)[i.val]? with
  | none => false
  | some none => decide (outcome a support i = .assertion)
  | some (some []) => decide (outcome a support i = .reserved)
  | some (some bs) => decide (bs.length = 64 ∧ outcome a support i = .normal)

theorem bank : ∀ a h, ∀ i : Fin 32, ok a h i = true := by decide +kernel

def Classified (why : Status) (result : Result) : Prop :=
  match why with
  | .normal => ∃ v : BitVec 64, result = .supplied (.word 64 v.toNat)
  | .reserved => result = .reserved
  | .assertion => result = .assertion
  | .missing => False

theorem classify (a support : Bool) (i : Fin 32) (x : Nat) :
    Classified (outcome a support i)
      (ExecutionHelpers.expand false x (ExecutionHelpers.fromSail.simd a support) i) := by
  have h := bank a support i
  unfold ok at h
  unfold ExecutionHelpers.expand
  cases e : (ExecutionHelpers.fromSail.simd a support)[i.val]? with
  | none => simp [e] at h
  | some item =>
    cases item with
    | none =>
      simp [e] at h
      rw [h]
      rfl
    | some bs =>
      cases bs with
      | nil =>
        simp [e] at h
        rw [h]
        rfl
      | cons b bs =>
        simp only [e,decide_eq_true_eq] at h
        rw [h.2]
        have fits := ExecutionHelpers.fits_wire x (b::bs)
        rw [h.1] at fits
        refine ⟨⟨_,fits⟩,?_⟩
        change Result.supplied (.word (b::bs).length (ExecutionHelpers.assemble false x (b::bs))) = _
        rw [h.1]
        rfl

theorem result (r : Registers) (o : BitVec 1) (m : BitVec 4) (x : BitVec 8) (c : Bool) :
    Classified (outcome r.aarch32 (ExecutionHelpers.supports false r.features)
      (o.toNat*16+m.toNat)) (vector c r o m x) := by
  have u := o.isLt
  have v := m.isLt
  have h : o.toNat*16+m.toNat < 32 := by omega
  cases c
  · exact classify r.aarch32 _ ⟨_,h⟩ x.toNat
  · rw [vector_eq]
    exact classify r.aarch32 _ ⟨_,h⟩ x.toNat

#print axioms eval_code
#print axioms arguments
#print axioms answers
#print axioms actual
#print axioms bank
#print axioms classify
#print axioms result

def name := "AdvSIMDExpandImm"
def reserved := Fault.error "ReservedEncoding" "" "src/prelude.sail:292.30-292.61"
def assertion := Fault.failed "src/v8_base.sail:4032.22-4032.23"
def malformed := Fault.failed "malformed expansion request"

def sailReply (s : Store σ) : Result → Response σ
  | .supplied (.word 64 _) => .ok s
  | .reserved => .thrown s reserved
  | .assertion => .thrown s assertion
  | _ => .thrown s malformed

def cReply (s : Store σ) : Result → Pending σ
  | .supplied (.word 64 _) => ⟨s,none⟩
  | .reserved => ⟨s,some reserved⟩
  | .assertion => ⟨s,some assertion⟩
  | _ => ⟨s,some malformed⟩

theorem replies (s : Store σ) (v : Result) : cReply s v = encode (sailReply s v) := by
  cases v <;> try rfl
  rename_i arg
  cases arg <;> try rfl
  rename_i w x
  by_cases h : w = 64 <;> simp [sailReply,cReply,h,encode]

theorem hasValue (r : Registers) (o : BitVec 1) (m : BitVec 4) (x : BitVec 8)
    (s t : Store σ) (h : sailReply s (vector false r o m x) = .ok t) :
    ∃ v : BitVec 64, vector false r o m x = .supplied (.word 64 v.toNat) := by
  have q := result r o m x false
  unfold Classified at q
  split at q
  · exact q
  · rw [q] at h; contradiction
  · rw [q] at h; contradiction
  · contradiction

theorem preserves (v : Result) (s t : Store σ) (ok : sailReply s v = .ok t) :
    t = s := by
  unfold sailReply at ok
  split at ok <;> first | contradiction | exact (Response.ok.inj ok).symm

def install (r : Registers) (h : Handlers σ) : Handlers σ where
  sail q s := if q.name = name then sailReply s (answer false r q.arguments) else h.sail q s
  emitted q s := if q.name = name then cReply s (answer true r q.arguments) else h.emitted q s

def Remaining (h : Handlers σ) : Prop :=
  ∀ q s, q.name ≠ "CheckMOPSEnabled" → q.name ≠ name → h.emitted q s = encode (h.sail q s)

theorem agrees (r : Registers) (h : Handlers σ) (other : Remaining h) :
    Agrees (install r h) := by
  intro q s ne
  by_cases yes : q.name = name
  · simp [install,yes,answers,replies]
  · simp [install,yes,other q s ne yes]

def machine (m : Machine σ) (r : Registers) (h : Handlers σ) (decoder : String) :=
  scope m InnerRequests.sites decoder (install r h)

theorem at_request (m : Machine σ) (r : Registers) (h : Handlers σ)
    (s : Store σ) (site : Site) (x : Shape) (called : site.name = name)
    (args : site.arguments = terms x) (mem : site ∈ InnerRequests.sites) :
    let v := supplied x m.lengths.word r
    let a := machine m r h site.decoder
    a.sail name site.ordinal s = sailReply s v ∧
    a.emitted name site.ordinal s = cReply s v := by
  have got := matched site mem
  rw [called] at got
  simp only [machine,scope,got,install,request,called,↓reduceIte]
  exact ⟨congrArg (sailReply s) (actual m s site x false args r),
         congrArg (cReply s) (actual m s site x true args r)⟩

theorem continuing (m : Machine σ) (r : Registers) (h : Handlers σ)
    (s t : Store σ) (decoder : String) (i : Nat)
    (ok : (machine m r h decoder).sail name i s = .ok t) : t = s := by
  unfold machine scope at ok
  simp only at ok
  cases found : find InnerRequests.sites decoder name i with
  | none => rw [found] at ok; contradiction
  | some site =>
    have got := List.find?_some found
    simp only [Bool.and_eq_true,beq_iff_eq] at got
    simp only [found,install,request,got.1.2,↓reduceIte] at ok
    exact preserves _ _ _ ok

def rule (x : Shape) : ExecutionHelpers.Rule :=
  .simd (.assembled x.op (by rw [x.first]; decide))
        (.assembled x.mode (by rw [x.second]; decide))
        (.assembled x.data (by rw [x.third]; decide))

def inputs (r : Registers) : ExecutionHelpers.State :=
  ⟨r.word.toNat,r.carry,r.aarch32,r.fp,r.features⟩

theorem bound (p : Pieces) (w : Nat) (n : Nat) (hw : p.width = n) :
    (BitVec.ofNat n (p.read w).toNat).toNat = (p.read w).toNat := by
  subst n
  simp

theorem operand (r : Registers) (x : Shape) :
    supplied x r.word.toNat r =
      ExecutionHelpers.run false ExecutionHelpers.fromSail (inputs r)
        ExecutionHelpers.emittedChoice (rule x) := by
  simp only [supplied,vector,ExecutionHelpers.run,rule,ExecutionHelpers.input,
    inputs,Bool.false_eq_true,↓reduceIte,bound _ _ _ x.first,bound _ _ _ x.second,bound _ _ _ x.third]

theorem replicate_guard (m : Machine σ) (r : Registers) (h : Handlers σ)
    (decoder : String) (x : Shape) (word : m.lengths.word = r.word.toNat)
    (site : Site) (mem : site ∈ InnerRequests.sites) (id : site.decoder = decoder)
    (kind : site.name = name) (idx : site.ordinal = 1) (args : site.arguments = terms x)
    (correct : ∀ e : Scalar.Inputs, e.word = r.word.toNat →
      supplied x r.word.toNat r = vector false r (OperandEntry.op e)
        (OperandEntry.mode e) (OperandEntry.imm e)) :
    InnerGuarded.Environment (machine m r h decoder) r .simd := by
  refine ⟨word,?_⟩
  intro s t ok e eq
  have read := (at_request m r h s site x kind args mem).1
  rw [id,idx,word,correct e eq] at read
  unfold name at read
  rw [read] at ok
  exact hasValue _ _ _ _ _ _ ok

#print axioms replies
#print axioms hasValue
#print axioms preserves
#print axioms agrees
#print axioms at_request
#print axioms continuing
#print axioms operand
#print axioms replicate_guard
end
end NiuePay.InnerExpand
