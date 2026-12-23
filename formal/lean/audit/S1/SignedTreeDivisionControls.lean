import SignedTreeRelease

/-! Ukehi requires the same two domain tests for division and remainder.
Check truncation on all four sign pairs, and follow the selected quotient
and remainder through the casts and mixed loan effects of both releases. -/
namespace Makoto.S1.SignedTree.Division

set_option maxHeartbeats 5400000
set_option maxRecDepth 22000

theorem domain_fault_iff (site : Site) (x y : Int) :
    (binary site .div .i64 x y = .error (site.fault "div_zero") ∧
     binary site .rem .i64 x y = .error (site.fault "div_zero")) ↔ ¬ Divisor x y := by
  have test : y = 0 ∨ (Ty.i64.signed = true ∧ x = Ty.i64.min ∧ y = -1) ↔ ¬ Divisor x y := by
    change y = 0 ∨ (true = true ∧ x = -9223372036854775808 ∧ y = -1) ↔ ¬ Divisor x y
    simp only [Divisor, true_and]
    omega
  by_cases bad : ¬ Divisor x y
  · simp only [binary,if_pos (test.mpr bad),and_self,iff_true_intro bad]
  have good := mt test.mp bad
  simp only [binary,if_neg good,reduceCtorEq,and_self,iff_false_intro bad]

section
open SignedSlice (put)
variable {q : Shape} {s : Frame} {ns : Nat → Nat} {c : Nat → Int}
  {m i : Nat} {o : Op} {xs : List Op}

private theorem copied {k : Nat} {x : Int} (slot : s k = some (.num .i64 x)) :
    operand s (.copy k) = some (.num .i64 x,s) := by
  simp [operand,readSlot,slot,Value.num,Value.allowed,guard]

private def assignResult (s : Frame) (dst : Nat) (result : Except Fault Scalar) : Except Fault Frame :=
  do
    let (v,t) ← (do
      let z ← result
      pure (Value.scalar z,s))
    pure (setSlot t dst (some v))

private theorem overflow (s : Frame) (site dst : Nat) {v : Int} (out : ¬ SignedScale.Word v) :
    assignResult s dst (checked ⟨6,site⟩ .i64 v) = .error ⟨6,site,"overflow",1⟩ := by
  rw [checked,if_neg (show ¬ Ty.i64.Fits v from out)]
  rfl

theorem single_fault (site dst : Nat) (ord : o.Good q.loops.length m)
    (ctrs : Counters q s ns) (live : Live q s m c) (typed : Typed m c)
    (bad : ¬ (o.Domain c ∧ SignedScale.Word (o.value ns c))) :
    execute ⟨6,site⟩ s (.bind dst (o.rhs q)) = .error ⟨6,site,o.kind,1⟩ := by
  cases o with
  | count j =>
    have out : ¬ Ty.i64.Fits (ns j) := fun fit => bad ⟨trivial,fit⟩
    simp only [Op.rhs,execute,Makoto.S1.eval,Forest.copied (ctrs j ord),need,Bind.bind,
      Except.bind,Value.num,checked,if_neg out]
    rfl
  | add x y | sub x y | mul x y =>
    have out := fun fit => bad ⟨trivial,fit⟩
    simp only [Op.rhs,execute,Makoto.S1.eval,copied (live x ord.1),copied (live y ord.2),
      need,Bind.bind,Except.bind]
    exact overflow s site dst out
  | div x y =>
    have err := ((domain_fault_iff ⟨6,site⟩ (c x) (c y)).mpr fun d =>
      bad ⟨d,quotient_word (typed x ord.1) d⟩).1
    simp only [Op.rhs,execute,Makoto.S1.eval,copied (live x ord.1),copied (live y ord.2),
      need,Bind.bind,Except.bind]
    change assignResult s dst (binary ⟨6,site⟩ .div .i64 (c x) (c y)) = _
    rw [err]
    rfl
  | rem x y =>
    have err := ((domain_fault_iff ⟨6,site⟩ (c x) (c y)).mpr fun d =>
      bad ⟨d,remainder_word (typed y ord.2) d⟩).2
    simp only [Op.rhs,execute,Makoto.S1.eval,copied (live x ord.1),copied (live y ord.2),
      need,Bind.bind,Except.bind]
    change assignResult s dst (binary ⟨6,site⟩ .rem .i64 (c x) (c y)) = _
    rw [err]
    rfl

theorem compute_iff (ord : Ordered q.loops.length (q.factors.length+i) xs)
    (ctrs : Counters q s ns) (live : Live q s (q.factors.length+i) c)
    (typed : Typed (q.factors.length+i) c) :
    (∃ t, q.compute s i xs = some t) ↔ Checked ns c (q.factors.length+i) xs := by
  refine ⟨?_,fun ok => (compute_ok ord ctrs live ok).imp fun _ h => h.1⟩
  induction xs generalizing i s c with
  | nil => exact fun _ => True.intro
  | cons o xs ih =>
    rw [Ordered] at ord
    rintro ⟨t,done⟩
    rw [Shape.compute] at done
    by_cases ok : o.Domain c ∧ SignedScale.Word (o.value ns c)
    · obtain ⟨u,step,delta,after⟩ := compute_ok (i := i) (xs := [o])
        ⟨ord.1,True.intro⟩ ctrs live ⟨ok,True.intro⟩
      have ctx : Counters q u ns := fun j lt =>
        (delta.off _ (Nat.zero_le _) (.inl (by unfold Shape.start; omega))).trans (ctrs j lt)
      simp only [Shape.compute,single _ _ ord.1 ctrs live ok,Except.toOption,Option.bind_eq_bind,
        Option.bind,Option.some.injEq] at step done
      subst u
      exact ⟨ok,ih ord.2 ctx after (typed.next ok.2) ⟨t,done⟩⟩
    simp only [single_fault _ _ ord.1 ctrs live typed ok,Except.toOption,Option.bind_eq_bind,
      Option.bind] at done
    contradiction

private theorem indices_returned {t : Frame} (bound : q.Bounded)
    (live : Live q s (q.factors.length+q.ops.length) c)
    (done : q.indices s i = some t) (upper : i ≤ 6) :
    Live q t (q.factors.length+q.ops.length) c ∧
      ∀ j < i, Projection.Word 64 (c (q.ends.slot j)) := by
  induction i generalizing t with
  | zero =>
    simp only [Shape.indices,Option.some.injEq] at done
    exact ⟨done ▸ live,fun _ lt => by omega⟩
  | succ i ih =>
    rw [Shape.indices] at done
    obtain ⟨u,pre,last⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨known,prev⟩ := ih pre (by omega)
    have source := known _ (bound.2.2.2.2.2.2.2 i (List.mem_range.mpr (by omega)))
    have fit : Projection.Word 64 (c (q.ends.slot i)) := by
      by_cases out : Ty.usize.Fits (c (q.ends.slot i))
      · exact out
      simp only [execute,Makoto.S1.eval,copied source,need,Bind.bind,Except.bind,Value.num,
        checked,if_neg out,Except.toOption] at last
      contradiction
    have cast := SignedSlice.cast_ok (5*q.loops.length+q.ops.length+i) (q.first+i) source fit.1
      (by unfold Projection.Word at fit; omega)
    rw [cast] at last
    cases last
    constructor
    · intro r lt
      have early : q.slot r < q.first := slot_before lt
      exact (slot_frame _ _ (by omega)).trans (known r lt)
    intro j lt
    by_cases eq : j = i
    · exact eq.symm ▸ fit
    exact prev j (by omega)

theorem prepare_iff (bound : q.Bounded) (inp : q.Input c) (args : Args q s c)
    (ctrs : Counters q s ns) :
    (∃ t, q.prepare s = some t) ↔ Checked ns c q.factors.length q.ops ∧ q.Casts (q.results ns c) := by
  have live : Live q s q.factors.length c := by
    intro j lt
    rw [Shape.slot,if_pos lt]
    exact args j lt
  have ord := bound.2.2.2.2.2.2.1
  constructor
  · rintro ⟨t,run⟩
    obtain ⟨u,done,last⟩ := Option.bind_eq_some_iff.mp run
    have ok := (compute_iff (i := 0) ord ctrs live (fun i lt => (inp i lt).1)).mp ⟨u,done⟩
    obtain ⟨v,first,_,after⟩ := compute_ok (i := 0) ord ctrs live ok
    cases Option.some.inj (first.symm.trans done)
    have casts := (indices_returned bound after last (Nat.le_refl _)).2
    exact ⟨ok,fun j mem => casts j (List.mem_range.mp mem)⟩
  rintro ⟨ok,casts⟩
  obtain ⟨u,done,_,after⟩ := compute_ok (i := 0) ord ctrs live ok
  obtain ⟨t,last,_⟩ := indices_ok bound after casts 6 (Nat.le_refl _)
  exact ⟨t,by simp [Shape.prepare,done,last]⟩

end

private def operands (x y : Int) : Frame
  | 6 => some (.num .i64 x)
  | 7 => some (.num .i64 y)
  | _ => none

private def step (op : Binary) (x y : Int) : Except Fault (Option Value) := do
  let t ← execute ⟨6,13⟩ (operands x y) (.bind 8 (.binary op (.copy 6) (.copy 7)))
  return t 8

private def pair (x y : Int) := (step .div x y,step .rem x y)
private def answer (a b : Int) : Except Fault (Option Value) × Except Fault (Option Value) :=
  (.ok (some (.num .i64 a)),.ok (some (.num .i64 b)))

theorem truncation :
    pair 7 3 = answer 2 1 ∧ pair 7 (-3) = answer (-2) 1 ∧
    pair (-7) 3 = answer (-2) (-1) ∧ pair (-7) (-3) = answer 2 (-1) ∧
    pair (-9223372036854775808) 1 = answer (-9223372036854775808) 0 ∧
    pair 9223372036854775807 (-9223372036854775808) = answer 0 9223372036854775807 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem faults :
    let fail := Except.error (α := Option Value) (Site.fault ⟨6,13⟩ "div_zero")
    pair 7 0 = (fail,fail) ∧ pair (-9223372036854775808) (-1) = (fail,fail) :=
  ⟨rfl,rfl⟩

private def pos : Shape :=
  ⟨11,13,15,2,2,[false,true],[⟨-7,-5⟩,⟨2,2⟩,⟨6,6⟩,⟨10,10⟩],
    [.count 0,.count 1,.add 4 1,.div 0 6,.rem 0 6,.add 7 2,.add 8 2],⟨9,3,10,3,5,3⟩⟩

private def neg : Shape :=
  { pos with
    ops := [.count 0,.count 1,.sub 4 1,.div 0 6,.rem 0 6,.add 8 2]
    ends := ⟨7,3,9,3,5,3⟩ }

private def args : Nat → Int
  | 0 => -7
  | 1 => 2
  | 2 => 6
  | _ => 10

private def nums (xs : List Int) := xs.map (Value.num .u8)
private def arrays : Forest.Roots
  | 0 => nums [0,1,2,3,4,5,6,7,8,9,10]
  | 1 => nums [20,21,22,23,24,25,26,27,28,29,30,31,32]
  | _ => nums [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54]

private def observe (q : Shape) (oracle : Heap.Oracle) (c := args) :
    Option (List Value × Nat) := do
  let (t,next) ← run q oracle 3 (initialFrame q arrays 2 99 2 c) 0
  guard ((t q.dst).isNone && (t (q.dst+1)).isNone)
  return ([← t 0,← t 1,← t 2],next)

private def changed (xs : List Int) :=
  some ([Value.array (nums xs),Value.array (arrays 1),
    Value.array (nums [99,99,42,43,44,45,46,47,48,49,50,51,52,53,54])],4)

theorem contents :
    observe pos (fun _ => true) = changed [0,1,2,25,25,5,6,7,8,9,10] ∧
    observe neg (fun _ => true) = changed [0,1,2,25,4,5,6,26,8,9,10] ∧
    observe pos (fun _ => false) (fun k => if k = 1 then 0 else args k) = none ∧
    observe neg (fun _ => false) (fun k => if k = 0 then -9223372036854775808 else args k) = none :=
  ⟨rfl,rfl,rfl,rfl⟩

end Makoto.S1.SignedTree.Division
