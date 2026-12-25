import DataGoalFlow
import DataFullSwitch

/-! A `Switch`. The tests of its arms are true exactly for the arm that the
    run picks, and the payload of the scrutinee enters the locals of that arm. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {ℓ : Nat → Nat}

variable {p : Program} {f : Func} {Q : Store → Value → Prop} (L : Logic p f Q) (entry : List (Option Term)) (ini : Nat → Image)
variable {ρ ρ' ρ0 ρ1 : Valuation} {σ τ : Sym} {s t u : Store} {N n m c k site : Nat} {a : Term} {v : Value} {d : Image} {ty : Ty}
variable {vers vers' : List Nat} {span : Span} {o : Operand} {as : List SwitchArm} {ps qs : List Pattern} {q r : Pattern}

/-! Tests. -/

/-- The label of a value, as `Pattern.key` gives it for a pattern. -/
def keyOf : Value → Option Int
  | .node (.number n _) _ => some n
  | .node (.bit b) _ => some (if b then 1 else 0)
  | v => (tagOf v).map Int.ofNat

theorem acceptsKey (yes : Full.accepts q v = true) (plain : q ≠ .Wildcard) : Pattern.key q = keyOf v := by
  unfold Full.accepts at yes
  split at yes <;> first | contradiction | simp_all [Pattern.key,keyOf,tagOf] | skip
  cases v with
  | node ka xs => cases ka <;> simp_all [tagOf]

theorem acceptsTag {ty : Ty} (typed : Static.Has p false ty v) :
    (∀ t, ty = .Option t → (∀ b, Full.accepts (.Some b) v = true ↔ tagOf v = some 1) ∧ (Full.accepts .None v = true ↔ tagOf v = some 0)) ∧
    ∀ i, ty = .Enum i → ∀ k, Full.accepts (.Variant k) v = true ↔ tagOf v = some k := by
  refine ⟨?_,?_⟩
  · rintro t rfl
    cases typed with
    | gap ok => contradiction
    | none => simp [Full.accepts,tagOf]
    | some => simp [Full.accepts,tagOf]
  · rintro i rfl k
    cases typed with
    | gap ok => contradiction
    | variant => simp [Full.accepts,tagOf]

theorem tested' {t : Term} (known : variantTest p ty a k = some t) (seen : Sees d v) (typed : Static.Has p false ty v) :
    d.index = tagOf v := by
  unfold variantTest at known
  split at known <;> try contradiction
  · cases typed with
    | gap ok => contradiction
    | variant => obtain ⟨_,rfl,_⟩ := seesNode rfl seen; rfl
  · cases typed with
    | gap ok => contradiction
    | none | some => obtain ⟨_,rfl,_⟩ := seesNode rfl seen; rfl

/-- The test of a pattern that is not a wildcard. -/
theorem testRight {before : List Term} {t : Term} (known : armTest p ty a before q = some t) (plain : q ≠ .Wildcard)
    (fit : Fit p true ty (a.val p ρ)) (seen : Sees (a.val p ρ) v) (typed : Static.Has p false ty v) :
    t.holds p ρ ↔ Full.accepts q v = true := by
  cases q with
  | Wildcard => contradiction
  | Some b =>
    simp only [armTest] at known
    split at known <;> try contradiction
    rw [variantRight known fit,tested' known seen typed,((acceptsTag typed).1 _ rfl).1]
  | None =>
    simp only [armTest] at known
    split at known <;> try contradiction
    rw [variantRight known fit,tested' known seen typed,((acceptsTag typed).1 _ rfl).2]
  | Variant k =>
    simp only [armTest] at known
    split at known <;> try contradiction
    rw [variantRight known fit,tested' known seen typed,(acceptsTag typed).2 _ rfl]
  | Bind k ls =>
    rw [variantRight known fit,tested' known seen typed]
    simp [Full.accepts]
  | Int w =>
    simp only [armTest] at known
    split at known <;> try contradiction
    obtain ⟨n,eq,rfl⟩ := Option.map_eq_some_iff.mp known
    cases typed with
    | gap ok => contradiction
    | number => rw [Term.holdsEq,seesNumber seen,Term.valInt]; simp only [Full.accepts,eq,decide_eq_true_eq,Option.some.injEq,Image.node.injEq,Label.int.injEq,and_true]; exact ⟨Eq.symm,Eq.symm⟩
  | Bool b =>
    simp only [armTest] at known
    split at known <;> try contradiction
    cases known
    cases typed with
    | gap ok => contradiction
    | bit => rename_i c; rw [Term.holdsEq,seesBit seen]; cases b <;> cases c <;> simp [Full.accepts,yesVal,noVal]

/-- No later test holds after a test that does. -/
theorem others {ts before : List Term} {t : Term} (known : armTests p ty a before ps = some ts) (inside : t ∈ before)
    (yes : t.holds p ρ) (key : ∀ r ∈ ps, Pattern.key r ≠ keyOf v)
    (fit : Fit p true ty (a.val p ρ)) (seen : Sees (a.val p ρ) v) (typed : Static.Has p false ty v) :
    ∀ x ∈ ts, ¬x.holds p ρ := by
  induction ps generalizing ts before with
  | nil => cases known; simp
  | cons q qs ih =>
    simp only [armTests,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at known
    obtain ⟨x,first,xs,rest,rfl⟩ := known
    intro y member
    rcases List.mem_cons.mp member with rfl | member
    · intro holds
      by_cases wild : q = .Wildcard
      · subst wild
        cases first
        exact allHolds.mp holds (.not t) (List.mem_map_of_mem inside) yes
      · exact key q (.head _) (acceptsKey ((testRight first wild fit seen typed).mp holds) wild)
    · exact ih rest (List.mem_append_left _ inside) (fun r at' => key r (.tail _ at')) y member

/-- The tests are true for the picked arm only. -/
theorem picks {ts before : List Term} {i : Nat} (known : armTests p ty a before ps = some ts) (order : orderly ps = true)
    (none : ∀ t ∈ before, ¬t.holds p ρ) (at' : ps[i]? = some q) (yes : Full.accepts q v = true)
    (first : ∀ (e : Nat) r, e < i → ps[e]? = some r → Full.accepts r v = false)
    (fit : Fit p true ty (a.val p ρ)) (seen : Sees (a.val p ρ) v) (typed : Static.Has p false ty v) :
    (∀ t, ts[i]? = some t → t.holds p ρ) ∧ ∀ (j : Nat) t, ts[j]? = some t → t.holds p ρ → j = i := by
  induction ps generalizing ts before i with
  | nil => simp at at'
  | cons r qs ih =>
    simp only [armTests,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at known
    obtain ⟨x,one,xs,rest,rfl⟩ := known
    by_cases wild : r = .Wildcard
    · subst wild
      simp only [orderly,List.isEmpty_iff] at order
      subst order
      cases rest; cases one
      have zero : i = 0 := by cases i <;> simp_all
      subst zero
      refine ⟨fun t eq => ?_,fun j t eq _ => by cases j <;> simp_all⟩
      cases eq
      exact allHolds.mpr fun y member => by
        obtain ⟨z,inside,rfl⟩ := List.mem_map.mp member
        exact none z inside
    · have right := testRight one wild fit seen typed
      have order : (∀ y ∈ qs, Pattern.key y ≠ Pattern.key r) ∧ orderly qs = true := by
        cases r <;> simp_all [orderly]
      cases i with
      | zero =>
        cases at'
        refine ⟨fun t eq => by cases eq; exact right.mpr yes,fun j t eq holds => ?_⟩
        cases j with
        | zero => rfl
        | succ j =>
          have key := acceptsKey yes wild
          exact (others rest (List.mem_append_right _ (.head _)) (right.mpr yes) (fun y at' => key ▸ order.1 y at') fit seen typed
            t (List.mem_of_getElem? (by simpa using eq)) holds).elim
      | succ i =>
        have no : ¬x.holds p ρ := by rw [right,first 0 r (by omega) rfl]; simp
        obtain ⟨here,only⟩ := ih rest order.2 (fun t member => by
            rcases List.mem_append.mp member with member | member
            · exact none t member
            · cases List.mem_singleton.mp member; exact no)
          (by simpa using at') fun e r' lt at' => first (e+1) r' (by omega) (by simpa using at')
        refine ⟨fun t eq => here t (by simpa using eq),fun j t eq holds => ?_⟩
        cases j with
        | zero => cases eq; exact (no holds).elim
        | succ j => rw [only j t (by simpa using eq) holds]

/-! Payloads. -/

theorem versionFit {l : Nat} {out : Sym × List Nat} {law : Term → Term} {c : LocalDecl} (ok : version p f n vers σ l law = some out) (decl : f.locals[l]? = some c)
    (typed : Static.Has p true c.ty v) (live : v.live = true) (seen : Sees d v) (new : stored c.ty = true) : Fit p true c.ty d := by
  simp only [version,decl,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,eq,_,_,ws,known,_⟩ := ok
  cases eq
  exact fitting known typed live seen (noSlice new)

/-- The components of a value of one variant enter their locals. -/
theorem binds {bs : List (Option Nat × Ty)} {xs : List Value} {i : Nat} (ok : bindParts p f ty a k bs i n vers σ = some (τ,m,vers'))
    (len : xs.length = bs.length)
    (all : ∀ (j : Nat) b x, bs[j]? = some b → xs[j]? = some x → Static.Has p true b.2 x ∧
      Sees ((Term.payload ty k (i+j) a).val p ρ) x)
    (one : ∀ t, ty = .Option t → bs ≠ [] → bs.length = 1 ∧ a.val p ρ = .node .some [(Term.payload ty k i a).val p ρ])
    (fine : Typed p ρ) (facts : ∀ h ∈ σ.facts, h.holds p ρ) (sim : Sim p f ρ σ.cur s) (long : Long p f ℓ ρ σ.cur)
    (put : bindAll s ((bs.map (·.1)).zip xs) = some u) :
    ∃ ρ', Agree n ρ ρ' ∧ Typed p ρ' ∧ (∀ h ∈ τ.facts, h.holds p ρ') ∧ Sim p f ρ' τ.cur u ∧ Long p f ℓ ρ' τ.cur := by
  induction bs generalizing σ s i n vers xs m vers' ρ with
  | nil =>
    cases ok
    simp only [List.map_nil,List.zip_nil_left,bindAll,Option.some.injEq] at put
    subst put
    exact ⟨ρ,.refl,fine,facts,sim,long⟩
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨l,s'⟩ := b
      have rest : ∀ ρ1, Agree n ρ ρ1 → a.low n = true → (∀ (j : Nat) b y, bs[j]? = some b → xs[j]? = some y →
          Static.Has p true b.2 y ∧ Sees ((Term.payload ty k (i+1+j) a).val p ρ1) y) ∧
          (∀ t, ty = .Option t → bs ≠ [] → bs.length = 1 ∧ a.val p ρ1 = .node .some [(Term.payload ty k (i+1) a).val p ρ1]) := by
        intro ρ1 same low
        refine ⟨fun j b y at1 at2 => ?_,fun t eq more => ?_⟩
        · have := all (j+1) b y (by simpa using at1) (by simpa using at2)
          rw [Term.valPayload,← Term.sameVal low same,← Term.valPayload,show i+1+j = i+(j+1) from by omega]
          exact this
        · exact (more (List.length_eq_zero_iff.mp (by simpa using (one t eq (by simp)).1))).elim
      cases l with
      | none =>
        simp only [List.map_cons,List.zip_cons_cons,bindAll] at put
        simp only [bindParts] at ok
        refine ih ok (by simpa using len) (fun j b y at1 at2 => ?_) (fun t eq more => ?_) fine facts sim long put
        · have := all (j+1) b y (by simpa using at1) (by simpa using at2)
          rwa [show i+1+j = i+(j+1) from by omega]
        · exact (more (List.length_eq_zero_iff.mp (by simpa using (one t eq (by simp)).1))).elim
      | some l =>
        simp only [List.map_cons,List.zip_cons_cons,bindAll,Option.bind_eq_bind,Option.bind_eq_some_iff] at put
        obtain ⟨s1,store,put⟩ := put
        simp only [bindParts,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Bool.and_eq_true,Option.pure_def,
          Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨_,⟨⟨⟨old,low⟩,any⟩,plain⟩,⟨τ1,vers1⟩,made,⟨τ2,m2,vers2⟩,more,rfl,_,rfl⟩ := ok
        obtain ⟨c,decl,same⟩ : ∃ c, f.locals[l]? = some c ∧ c.ty = s' := by
          cases here : f.locals[l]? with
          | none => rw [here] at any; contradiction
          | some c => rw [here] at any; exact ⟨c,rfl,by simpa using any⟩
        subst same
        obtain ⟨live,store⟩ := assignSlot store
        obtain ⟨typed,seen⟩ := all 0 _ _ rfl rfl
        have fit := versionFit made decl typed live seen plain
        obtain ⟨ρ1,agree,_,fine,facts,sim,cur⟩ := versions made old fine facts sim decl fit seen store fun ρ' same val => by
          split
          · obtain ⟨_,eq⟩ := one _ rfl (by simp)
            rw [Term.holdsEq,← Term.sameVal low same,eq]
            show _ = Image.node .some [ρ' (.free n c.ty)]
            rw [val]; rfl
          · rw [Term.holdsEq,Term.valVar,val,Term.valPayload,Term.valPayload,Term.sameVal low same]; rfl
        have long : Long p f ℓ ρ1 τ1.cur := by
          rw [cur]
          refine (long.keep (fun _ _ at' => Sym.lowAt old at') agree).set fun c' ty decl' eq => ?_
          rw [decl] at decl'; cases decl'
          rw [eq] at plain; cases plain
        obtain ⟨all,one⟩ := rest ρ1 agree low
        obtain ⟨ρ2,agree',rest⟩ := ih more (by simpa using len) all one fine facts sim long put
        exact ⟨ρ2,agree.trans (agree'.less (by omega)),rest⟩

/-- The state of the arm holds after its pattern took the scrutinee apart. -/
theorem arrival {vs : List Part} (ok : enterArm p f ty a n vers σ q = some (τ,m,vers'))
    (fine : Typed p ρ) (facts : ∀ h ∈ σ.facts, h.holds p ρ) (sim : Sim p f ρ σ.cur s) (long : Long p f ℓ ρ σ.cur)
    (seen : Sees (a.val p ρ) v) (typed : Static.Has p false ty v) (yes : Full.accepts q v = true)
    (split : parts q v = some vs) (put : bindAll s vs = some u) :
    ∃ ρ', Agree n ρ ρ' ∧ Typed p ρ' ∧ (∀ h ∈ τ.facts, h.holds p ρ') ∧ Sim p f ρ' τ.cur u ∧ Long p f ℓ ρ' τ.cur := by
  cases q with
  | Some b =>
    simp only [enterArm] at ok
    split at ok <;> try contradiction
    cases typed with
    | gap ok => contradiction
    | none => simp [Full.accepts] at yes
    | @some t x inner =>
      cases split
      obtain ⟨ds,eq,len,all⟩ := seesNode rfl seen
      obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
      refine binds (xs := [x]) ok rfl (fun j b y at1 at2 => ?_) (fun t eq' _ => ⟨rfl,?_⟩) fine facts sim long put
      · cases j <;> simp at at1 at2
        subst at1 at2
        refine ⟨Static.widen inner,?_⟩
        rw [Term.valPayload,eq]
        exact all 0 _ _ rfl rfl
      · rw [Term.valPayload,eq]; rfl
  | Bind k ls =>
    simp only [enterArm,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
    obtain ⟨ts,known,_,arity,ok⟩ := ok
    simp only [Full.accepts,decide_eq_true_eq] at yes
    unfold partTypes at known
    split at known <;> try contradiction
    · cases typed with
      | gap ok => contradiction
      | none =>
        cases yes
        cases known
        cases List.length_eq_zero_iff.mp arity
        simp only [parts,List.length_nil,if_true,Option.some.injEq] at split
        subst split
        exact binds (xs := []) ok rfl (by simp) (by simp) fine facts sim long put
      | @some t x inner =>
        cases yes
        cases known
        obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp arity
        cases split
        obtain ⟨ds,eq,len,all⟩ := seesNode rfl seen
        obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
        refine binds (xs := [x]) ok rfl (fun j b y at1 at2 => ?_) (fun t eq' _ => ⟨rfl,?_⟩) fine facts sim long put
        · cases j <;> simp at at1 at2
          subst at1 at2
          refine ⟨Static.widen inner,?_⟩
          rw [Term.valPayload,eq]
          exact all 0 _ _ rfl rfl
        · rw [Term.valPayload,eq]; rfl
    · split at known <;> try contradiction
      rename_i found
      split at known <;> try contradiction
      cases known
      cases typed with
      | gap ok => contradiction
      | @variant i e d' xs found' low' len' all' =>
        cases yes
        rw [found] at found'; cases found'
        simp only [parts] at split
        split at split <;> try contradiction
        cases split
        obtain ⟨ds,eq,len,all⟩ := seesNode rfl seen
        refine binds (xs := xs) ok (by simp [arity,len',Fields]) (fun j b y at1 at2 => ?_) (fun t eq' _ => by cases eq') fine facts sim long
          (by rw [List.map_fst_zip (by omega)]; exact put)
        rw [List.getElem?_zip_eq_some] at at1
        refine ⟨Static.widen (all' j y b.2 at2 at1.2),?_⟩
        have lt : j < ds.length := by
          have := List.getElem?_eq_some_iff.mp at2
          rw [len]; exact this.1
        rw [Term.valPayload,eq]
        simp only [chosen,if_true,Nat.zero_add,List.getElem?_eq_getElem lt,Option.getD_some]
        exact all j _ _ (List.getElem?_eq_getElem lt) at2
  | _ =>
    cases ok
    refine ⟨ρ,.refl,fine,facts,?_⟩
    cases split
    cases put
    exact ⟨sim,long⟩

theorem armsTest {ts : List Term} {y : Fork} (ok : arms p f entry ty a σ as ts n vers = some y) :
    ∀ b ∈ y.arms, ∃ j : Nat, ts[j]? = some b.test := by
  induction as generalizing ts n vers y with
  | nil => cases ok; simp
  | cons z as ih =>
    obtain ⟨pat,body⟩ := z
    cases ts with
    | nil => simp [arms] at ok
    | cons t ts =>
      simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨_,_,x,_,y',rest,rfl⟩ := ok
      intro b member
      rcases List.mem_append.mp member with member | member
      · simp only [List.mem_map] at member
        obtain ⟨_,_,rfl⟩ := member
        exact ⟨0,rfl⟩
      · obtain ⟨j,at'⟩ := ih rest b member
        exact ⟨j+1,by simpa using at'⟩

/-- What arm `i` of a `Switch` adds to the outcome of all arms. -/
theorem armsAt {arm : SwitchArm} {ts : List Term} {y : Fork} {i : Nat} (ok : arms p f entry ty a σ as ts n vers = some y)
    (at' : as[i]? = some arm) : ∃ t c vers1 τ m vers2 x, ts[i]? = some t ∧ n ≤ c ∧
      enterArm p f ty a c vers1 (σ.assume t) arm.pattern = some (τ,m,vers2) ∧ block p f entry arm.body (c+m) vers2 τ = some x ∧
      (∀ g ∈ x.goals, g ∈ y.goals) ∧ (∀ e ∈ x.exits, e ∈ y.exits) ∧
      (∀ τ', x.next = some τ' → Arm.mk t (σ.facts.length+1) τ' ∈ y.arms) ∧
      ∀ b ∈ y.arms, (∃ τ', x.next = some τ' ∧ b = Arm.mk t (σ.facts.length+1) τ') ∨ ∃ (j : Nat) (t' : Term), j ≠ i ∧ ts[j]? = some t' ∧
        b.test = t' := by
  induction as generalizing ts n vers y i with
  | nil => simp at at'
  | cons z as ih =>
    obtain ⟨pat,body⟩ := z
    cases ts with
    | nil => simp [arms] at ok
    | cons t ts =>
      simp only [arms,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨⟨τ,m,vers2⟩,start,x,run,y',rest,rfl⟩ := ok
      have here : ∀ b ∈ x.next.toList.map (Arm.mk t (σ.facts.length+1)), ∃ τ', x.next = some τ' ∧ b = Arm.mk t (σ.facts.length+1) τ' := by
        intro b member
        simp only [List.mem_map,Option.mem_toList] at member
        obtain ⟨τ',eq,rfl⟩ := member
        exact ⟨τ',eq,rfl⟩
      cases i with
      | zero =>
        cases at'
        refine ⟨t,n,vers,τ,m,vers2,x,rfl,Nat.le_refl _,start,run,fun g h => List.mem_append_left _ h,
          fun g h => List.mem_append_left _ h,fun τ' eq => List.mem_append_left _ (by simp [eq]),fun b member => ?_⟩
        rcases List.mem_append.mp member with member | member
        · exact .inl (here b member)
        · obtain ⟨j,at'⟩ := armsTest entry rest b member
          exact .inr ⟨j+1,_,by omega,at',rfl⟩
      | succ i =>
        obtain ⟨t',c,v1,τ1,m1,v2,x1,at1,le,start1,run1,goals,exits,ends,only⟩ := ih rest (by simpa using at')
        refine ⟨t',c,v1,τ1,m1,v2,x1,by simpa using at1,by omega,start1,run1,fun g h => List.mem_append_right _ (goals g h),
          fun g h => List.mem_append_right _ (exits g h),fun τ' eq => List.mem_append_right _ (ends τ' eq),fun b member => ?_⟩
        rcases List.mem_append.mp member with member | member
        · obtain ⟨τ',_,rfl⟩ := here b member
          exact .inr ⟨0,t,by omega,rfl,rfl⟩
        · rcases only b member with one | ⟨j,t2,ne,at2,eq⟩
          · exact .inl one
          · exact .inr ⟨j+1,t2,by omega,by simpa using at2,eq⟩

theorem switches (each : ∀ arm ∈ as, Runs L entry ini arm.body (block p f entry arm.body)) :
    Steps L entry ini ⟨.Switch o as,site,span⟩ (stmt p f entry ⟨.Switch o as,site,span⟩) := by
  intro c vers σ out N ρ0 ℓ ok good base w next found n s k ⟨ρ,agree,h⟩ lands
  simp only [stmt] at ok
  split at ok <;> try contradiction
  rename_i old
  simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨a,known,ty,type,_,order,ts,tests,y,okA,⟨next',j,vers1⟩,meet,rfl⟩ := ok
  have old' : (σ.moved [o]).low c = true := movedLow old
  have facts : ∀ g ∈ (σ.moved [o]).facts, g.holds p ρ := by rw [movedFacts]; exact h.facts
  refine instruct found (by simp) (fun e bad real => real.1 (selectInvalid bad)) (fun d ran _ shape => ?_) (fun d v ran some => ?_)
  · simp only [Calls.inside,Full.perform,select,bindOk,mustOk,pureOk,Prod.exists] at ran
    obtain ⟨v,t,read,i,ps,chosen,u,bound,rfl⟩ := ran
    obtain ⟨arm,here,yes,split,before⟩ := Full.quiet chosen
    have fit := readFit h.sim known type read
    have seen := (readSees h.sim known .refl read).1
    have typed := readHas h.shape .refl type read
    have low := operandLow old known
    obtain ⟨t0,c',v1,τ,m,v2,x,at1,le,start,run,goals,exits,ends,only⟩ := armsAt entry okA here
    have pick : ∀ ρ1, Agree c ρ ρ1 → t0.holds p ρ1 ∧ ∀ (j : Nat) t, ts[j]? = some t → t.holds p ρ1 → j = i := by
      intro ρ1 same
      have keep := Term.sameVal (p := p) low same
      have := picks (i := i) (q := arm.pattern) tests order (by simp) (by simp [here]) yes (fun e r lt at' => by
        obtain ⟨prior,there,no⟩ := before e lt
        simp only [List.getElem?_map,there,Option.map_some,Option.some.injEq] at at'
        subst at'; exact no) (keep ▸ fit) (keep ▸ seen) typed
      exact ⟨this.1 t0 at1,this.2⟩
    obtain ⟨ρ1,agree1,fine1,facts1,sim1,long1⟩ := arrival (s := {t with retired := lost ps ++ t.retired}) start h.fine (fun g inside => by
        rcases List.mem_append.mp inside with inside | inside
        · exact facts g inside
        · cases List.mem_singleton.mp inside; exact (pick ρ .refl).1)
      (readMoves h.sim read).1 (movedLong h.long) seen typed yes split bound
    refine ⟨.block (machine.start arm.body)::.block next::k,by simp [plan,here,after],fun n' le' => ?_⟩
    refine each arm (List.mem_of_getElem? here) (c'+m) v2 τ x c ρ run (fun g inside kind => good g (goals g inside) kind)
      ⟨by omega,(base.move agree (Nat.le_refl c)).past⟩ (machine.start arm.body) (machine.init arm.body) n' u _
      ⟨ρ1,agree1.less le,fine1,facts1,sim1,shape,long1⟩ fun n'' le'' => ⟨?_,?_⟩
    · rintro τ' at' s' ⟨ρ2,same,h'⟩
      obtain ⟨yes',only'⟩ := pick ρ2 same
      obtain ⟨τ2,ρ3,rfl,more,h2⟩ := arrive meet (arm := Arm.mk t0 _ τ') (ends τ' at') h' (factsMove old' same facts) yes'
        (fun b member yes => by
          rcases only b member with ⟨_,eq,rfl⟩ | ⟨j,t',ne,at2,eq⟩
          · rw [at'] at eq; cases eq; rfl
          · exact (ne (only' j t' at2 (eq ▸ yes))).elim)
      exact (lands n'' (by omega)).next τ2 rfl s' ⟨ρ3,agree.trans ((same.trans (more.less (by omega))).less base.le),h2⟩
    · intro e inside
      obtain ⟨k',out,all⟩ := (lands n'' (by omega)).exits e (exits e inside)
      exact ⟨k',out,fun s' m => all s' (m.lift agree base.le)⟩
  · simp only [Calls.inside,Full.perform,select,bindOk,mustOk,pureOk,Prod.exists] at ran
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := ran
    contradiction

#print axioms picks
#print axioms switches
#print axioms arrival
#print axioms binds
end Makoto.S1.Raw.Full.Goal
