import DataStaticRun

/-! Stream the Cartesian product of the parameter domains. Unknown
    domains fail the check. In particular an unsupported parameter
    cannot make the universal test vacuous. -/
namespace Makoto.S1.HostReserve.VC.Bounded
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def domain : Ty → Option (List Full.Value)
  | .Unit => some [Full.unit]
  | .Bool => some [bit false,bit true]
  | .Int .U8 => some ((List.range 256).map fun (i : Nat) => number i .U8)
  | .Int .I8 => some ((List.range 256).map fun (i : Nat) => number ((i : Int)-128) .I8)
  | _ => none

def each (f : Func) : Nat → Nat → (List Full.Value → Bool) → Bool
  | _,0,test => test []
  | j,n+1,test => (f.locals[j]?).any fun d => (domain d.ty).any fun vs =>
    vs.all fun v => each f (j+1) n fun rest => test (v::rest)

variable {p : Schema.Program} {f : Func} {v : Full.Value} {ty : Ty}
  {args vs : List Full.Value} {n j : Nat} {test : List Full.Value → Bool}

theorem member (has : Static.Has p false ty v) (ok : domain ty = some vs) : v ∈ vs := by
  unfold domain at ok
  split at ok <;> try contradiction
  · cases ok
    cases has with
    | gap bad => contradiction
    | unit => exact .head _
  · cases ok
    obtain ⟨b,rfl⟩ := Static.isBit has
    cases b <;> simp
  · cases ok
    obtain ⟨i,rfl,valid⟩ := Static.isNumber has
    simp [Data.inRange,Data.bits,Data.signed] at valid
    exact List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr (by omega),by
      rw [Int.toNat_of_nonneg valid.1]⟩
  · cases ok
    obtain ⟨i,rfl,valid⟩ := Static.isNumber has
    simp [Data.inRange,Data.bits,Data.signed] at valid
    exact List.mem_map.mpr ⟨(i+128).toNat,List.mem_range.mpr (by omega),by
      rw [show ((i+128).toNat : Int)-128 = i by omega]⟩

theorem covered (size : args.length = n)
    (typed : ∀ (i : Nat) v (d : LocalDecl), args[i]? = some v → f.locals[j+i]? = some d →
      fits p false 64 d.ty v = true)
    (ok : each f j n test = true) : test args = true := by
  induction n generalizing args j test with
  | zero =>
    rw [List.length_eq_zero_iff.mp size]
    exact ok
  | succ n ih =>
    cases args with
    | nil => contradiction
    | cons v rest =>
      rw [List.length_cons,Nat.succ.injEq] at size
      simp only [each,Option.any_eq_true] at ok
      obtain ⟨d,atD,vs,dom,all⟩ := ok
      have has := Static.fitsHas (typed 0 v d rfl atD)
      apply ih (j := j+1) (args := rest) (test := fun xs => test (v::xs)) size _
        (List.all_eq_true.mp all v (member has dom))
      intro i w decl atW atDecl
      exact typed (i+1) w decl atW (by rwa [Nat.add_right_comm] at atDecl)

theorem exhaustive (good : Static.Admissible p f args)
    (ok : each f 0 f.params.length test = true) : test args = true :=
  covered (p := p) good.count (fun i v d h l => good.typed i v d h (by simpa using l)) ok

#print axioms member
#print axioms covered
#print axioms exhaustive

end Makoto.S1.HostReserve.VC.Bounded
