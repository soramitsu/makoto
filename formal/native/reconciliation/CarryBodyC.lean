import CarryBodyCells

/-! Symbolic execution of the concrete generated C subset, one full
trimmed line per step. Both arms of the scalar conditional assign the
same local. The only other branches are forward jumps. A pending jump
must resolve before the function exits. A reached match failure, an
unsupported action or a read of an uninitialized value fails closed. -/
namespace NiuePay.CarryBody.C
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

structure Calls where
  isZero : Expr → Option Expr := fun _ => none
  subrange : Expr → Expr → Expr → Option Expr := fun _ _ _ => none

private def machine (s : State) : String → Option Expr
  | "INT64_C(0)" => some (.machine 0)
  | "INT64_C(1)" => some (.machine 1)
  | n => s.read n .machine

private def constant : String → Option Expr
  | "UINT64_C(0b0)" => some (.fixed 0)
  | "UINT64_C(0b1)" => some (.fixed 1)
  | _ => none

private def scalars (s : State) : Row → Option State
  | ["sail_unsigned(&",d,", ",a,");"] => do
      s.write d .big (.uint (← s.read a .bits))
  | ["sail_signed(&",d,", ",a,");"] => do
      s.write d .big (.sint (← s.read a .bits))
  | ["length_lbits(&",d,", ",a,");"] => do
      s.write d .big (.len (← s.read a .bits))
  | ["zeros(&",d,", ",a,");"] => do
      s.write d .bits (.zeros (← s.read a .big))
  | ["COPY(sail_int)(&",d,", ",a,");"] => do
      s.write d .big (← s.read a .big)
  | ["add_int(&",d,", ",a,", ",b,");"] => do
      s.write d .big (.add (← s.read a .big) (← s.read b .big))
  | ["sub_int(&",d,", ",a,", ",b,");"] => do
      s.write d .big (.sub (← s.read a .big) (← s.read b .big))
  | ["CONVERT_OF(lbits, fbits)(&",d,", ",a,", UINT64_C(1) , true);"] => do
      s.write d .bits (.convert (← s.read a .fixed) 1)
  | ["CONVERT_OF(sail_int, mach_int)(&",d,", ",a,");"] => do
      s.write d .big (.widen (← machine s a))
  | [d," = CONVERT_OF(mach_int, sail_int)(",a,");"] => do
      s.write d .machine (.narrow (← s.read a .big))
  | _ => none

private def operations (f : Calls) (s : State) : Row → Option State
  | ["get_slice_int((*(&",d,")), ",w,", ",i,", ",lo,");"] => do
      s.write d .bits (.getSlice (← s.read w .big) (← s.read i .big) (← s.read lo .big))
  | ["zinteger_subrange(&",d,", ",i,", ",hi,", ",lo,");"] => do
      let v ← f.subrange (← s.read i .big) (← s.read hi .big) (← s.read lo .big)
      s.write d .bits v
  | [d," = zIsZero(",a,");"] => do
      s.write d .flag (← f.isZero (← s.read a .bits))
  | [d," = bitvector_access(",a,", ",b,");"] => do
      s.write d .bit (.access (← s.read a .bits) (← s.read b .big))
  | [d," = ",a,";"] => do
      s.write d .fixed (← constant a)
  | [d," = update_fbits(",a,", ","INT64_C(0)",", ",b,");"] => do
      s.write d .fixed (.update0 (← s.read a .fixed) (← s.read b .bit))
  | [d," = eq_int(",a,", ",b,");"] => do
      s.write d .flag (.eq (← s.read a .big) (← s.read b .big))
  | [d," = eq_bits(",a,", ",b,");"] => do
      s.write d .flag (.eq (← s.read a .bits) (← s.read b .bits))
  | ["if (",p,") {  ",d," = ",t,";  } else {  ",e," = ",b,";  }"] => do
      guard (d == e)
      s.write d .fixed (.choose (← s.read p .flag) (← constant t) (← constant b))
  | [d," = (",a," << 1) | ",b,";"] => do
      s.write d .fixed (.shlOr (← s.read a .fixed) (← s.read b .fixed) 1)
  | row => scalars s row

private def localStep (f : Calls) (s : State) : Row → Option State
  | ["int64_t ",d,";"] => s.declare d {kind := .machine}
  | ["uint64_t ",d,";"] => s.declare d {kind := .fixed}
  | ["bool ",d,";"] => s.declare d {kind := .flag}
  | ["fbits ",d,";"] => s.declare d {kind := .bit}
  | ["struct ztuple_z8z5bvzCz0z5bv4z9 ",d,";"] =>
      s.declare d {kind := .tuple, live := false}
  | ["RECREATE(sail_int)(&",d,");"] => s.openCell d .big
  | ["RECREATE(lbits)(&",d,");"] => s.openCell d .bits
  | ["CREATE(ztuple_z8z5bvzCz0z5bv4z9)(&",d,");"] => s.openCell d .tuple
  | ["KILL(ztuple_z8z5bvzCz0z5bv4z9)(&",d,");"] => s.closeTuple d
  | ["COPY(lbits)(&((&",d,")->ztup0), ",a,");"] => do
      s.write d .tuple (← s.read a .bits)
  | [d,".ztup1 = ",a,";"] => do
      let t ← s.get d .tuple
      guard t.live
      let b ← s.read a .fixed
      return s.put d {t with second := some b}
  | ["COPY(ztuple_z8z5bvzCz0z5bv4z9)((*(&",d,")), ",a,");"] => s.copyTuple d a
  | row => operations f s row

def step (f : Calls) (s : State) (r : Row) : Option State := do
  match r with
  | ["{"] => return {s with depth := s.depth + 1}
  | ["}"] => s.leave
  | [name,": ;"] =>
    return if s.jump == some name then {s with jump := none} else s
  | _ =>
    if s.jump.isSome || s.returned.isSome then return s
    match r with
    | ["__label__ ",_,", ",_,";"]
    | ["__label__ ",_,", ",_,", ",_,";"]
    | ["__label__ ",_,", ",_,", ",_,", ",_,", ",_,";"]
    | ["/* Case with num_cases: 1 */"] => return s
    | ["goto ",label,";"] => return {s with jump := some label}
    | ["return ",name,";"] =>
      let value ← s.read name .flag
      return {s with returned := some value}
    | _ => localStep f s r

def run (proc : Proc) (f : Calls) (params : Env) : Option State := do
  let s ← initial proc params
  let final ← proc.body.tail.foldlM (step f) s
  guard final.complete
  return final

def isZero (p : Proc) (input : Expr) : Option Expr := do
  let ["bool zIsZero(lbits ",arg,")"] ← p.body.head? | none
  let s ← run p {} [(arg,{kind := .bits, first := some input})]
  s.returned

def subrange (p : Proc) (input hi lo : Expr) : Option Expr := do
  let ["void zinteger_subrange(lbits *",out,", sail_int ",i,", sail_int ",h,", sail_int ",l,")"]
    ← p.body.head? | none
  let s ← run p {} [(out,{kind := .bits}),(i,{kind := .big, first := some input}),
    (h,{kind := .big, first := some hi}),(l,{kind := .big, first := some lo})]
  guard s.returned.isNone
  s.read out .bits

def read (p zero slice : Proc) : Option Result := do
  let ["void zAddWithCarry(struct ztuple_z8z5bvzCz0z5bv4z9 *",out,", lbits ",a,
      ", lbits ",b,", uint64_t ",ci,")"] ← p.body.head? | none
  let calls : Calls := ⟨isZero zero,subrange slice⟩
  let s ← run p calls [(out,{kind := .tuple}),(a,{kind := .bits, first := some .x}),
    (b,{kind := .bits, first := some .y}),(ci,{kind := .fixed, first := some .fixedCarry})]
  guard s.returned.isNone
  let t ← s.get out .tuple
  return (← t.first,← t.second)

end NiuePay.CarryBody.C
