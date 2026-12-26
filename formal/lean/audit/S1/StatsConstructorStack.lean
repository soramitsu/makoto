import StatsConstructorBridge
import DataPackage

/-! A per-body interface to the two existing call logics. These are
    the inductions of DataGoalStack and DataGoalReturn with a single
    dispatch at the current body's proof. The resume, recursion, stack,
    read and loan rules remain the original ones. -/
namespace Makoto.S1.Raw.Full.Goal.Package.Composed
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable [Meaning] {p : Program} {f g h : Func} {Q Q0 : Store → Value → Prop}
variable {b : Budget} {M : Nat → Nat} {n fid : Nat} {args : List Value} {code : Block}

/-- A body proves its ordinary postcondition for both safety and total
    call interpretations. The initial store is a newly loaded activation. -/
def BodyRule (p : Program) (f : Func) : Prop :=
  ∀ {Q : Store → Value → Prop} (L : Logic p f Q) {code : Block} {args : List Value},
    f.body = some code → (L.tot = true → f.mayDiverge = false) →
    Suits p f args → Requires p f args → (∀ t v, Promises p f args t v → Q t v) →
    (∀ vs, Less (size p f (inputs vs)) (size p f (inputs args)) → L.low vs) →
    (∀ i ∈ calleesIn code, L.may i) → typed p f (loaded f args) = true →
    ∀ n, L.Go n [.block (machine.start code)] (loaded f args)

theorem ordinary {gs : List Obligation} (made : goals p f = some gs)
    (valid : ∀ g ∈ gs, g.Valid p) : BodyRule p f := by
  intro Q L code args body finite good pre post falls within shape n
  exact runs L made body (fun g inside _ => valid g inside) finite good pre post falls within shape rfl

theorem constructorRule {c : StatsConstructor.Plan} (ok : StatsConstructor.plan p f = some c)
    (valid : StatsConstructor.AllValid p c.questions) : BodyRule p f := by
  intro Q L code args body _ good _ post _ _ _
  exact StatsConstructor.logic L ok valid body good post

def Covered (p : Program) : Prop :=
  ∀ (i : Nat) f, p.fns[i]? = some f → f.body.isSome = true → BodyRule p f

theorem stack (accepted : Calls.accepts handed p = true) (proved : Covered p) (n : Nat) :
    Goal.Correct handed p h Q0 b M n := by
  induction n using Nat.strongRecOn with
  | ind N ih =>
    intro i g code vs c S fn body top store fid good pre sane rest
    have fn' : p.fns[S.live.fid]? = some g := by rw [fid]; exact fn
    have shape : typed p g (loaded g vs) = true := store ▸ actTyped sane.1.shape fn'
    exact proved i g fn (by simp [body]) (nested handedLend (Calls.checkedAll accepted) vs N ih)
      body (by simp [nested]) good pre (fun _ _ h => h) (fun _ _ => trivial) (fun _ _ => trivial)
      shape N c top (Nat.le_refl _) S store fn' sane loadedSized rest

theorem safe (accepted : Calls.accepts handed p = true) (proved : Covered p)
    (index : p.fns[fid]? = some f) (body : f.body = some code)
    (good : Static.Admissible p f args) (pre : Requires p f args) (input : Calls.Oracle) :
    Ends (Promises p f args) (Calls.enter p fid args b n input) := by
  rcases Nat.eq_zero_or_pos b.depth with zero | depth
  · simp [Calls.enter,zero,Ends]
  · have fine := Calls.checkedAll accepted fid f index (by simp [body])
    obtain ⟨m,begins⟩ := Calls.begun fine index body good depth
    have eq := Calls.ready fine good
    rw [begins.2.2.2.2] at eq; cases eq
    rw [Calls.starts begins]
    exact stack accepted proved n fid f code args _ _ index body rfl rfl rfl (suits good) pre
      ⟨Calls.entered fine begins input,Calls.bootSynced begins.1 begins.2.2.1⟩ fun _ _ _ _ h => h.2

/-- The induction on the level and on the self-call measure uses the
    same body interface, this time instantiated with the total logic. -/
theorem returns {level : Nat → Nat} (accepted : Calls.accepts handed p = true) (covered : Covered p)
    (levels : Layered p level) : ∀ (m i : Nat) g, level i = m → p.fns[i]? = some g → g.mayDiverge = false →
      ∀ vs, Returns handed p h Q0 M i g vs := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m outer =>
    intro i g at' fn finite
    have all : ∀ ys, Acc Less ys → ∀ vs, size p g (inputs vs) = ys → Returns handed p h Q0 M i g vs := by
      intro ys acc
      induction acc with
      | intro ys _ inner =>
        intro vs eq code c live saved body top store fid good pre whole rest
        have fn' : p.fns[live.fid]? = some g := by rw [fid]; exact fn
        have shape : typed p g (loaded g vs) = true := by
          rw [← store]
          exact actTyped (S := ⟨live,Calls.noInput,saved,0⟩) whole.1.shape fn'
        have known : ∀ j g' us, p.fns[j]? = some g' → (j = i ∨ level j < level i) → g'.mayDiverge = false →
            (g' = g → Less (size p g (inputs us)) (size p g (inputs vs))) → Returns handed p h Q0 M j g' us := by
          intro j g' us fnj within finite' low
          rcases within with rfl | lower
          · rw [fn] at fnj; cases fnj
            exact inner _ (eq ▸ low rfl) us rfl
          · exact outer (level j) (at' ▸ lower) j g' rfl fnj finite' us
        exact covered i g fn (by simp [body])
          (ending handedLend (Calls.checkedAll accepted) vs (fun j => j = i ∨ level j < level i)
            (fun us => Less (size p g (inputs us)) (size p g (inputs vs))) known)
          body (fun _ => finite) good pre (fun _ _ h => h) (fun _ h => h) (levels i g code fn body finite)
          shape 0 c top live saved store fn' whole loadedSized rest
    exact fun vs => all _ (ends' _ _ rfl) vs rfl

theorem total {level : Nat → Nat} (accepted : Calls.accepts handed p = true) (covered : Covered p)
    (levels : Layered p level) (index : p.fns[fid]? = some f) (body : f.body = some code)
    (finite : f.mayDiverge = false) (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.enter p fid args b fuel input = .success out ∧ Promises p f args out.memory.live.store out.value := by
  have fine := Calls.checkedAll accepted fid f index (by simp [body])
  have begins : ∀ b : Budget, 0 < b.depth → Calls.Begins p fid args b f ⟨Raw.start machine fid code,[],0⟩ (loaded f args) := by
    intro b depth
    obtain ⟨m,begins⟩ := Calls.begun fine index body good depth
    have eq := Calls.ready fine good
    rw [begins.2.2.2.2] at eq; cases eq
    exact begins
  have first := begins ⟨1,1⟩ (by simp)
  obtain ⟨D,T,ready⟩ := returns (h := f) (Q0 := Promises p f args) accepted covered levels (level fid) fid f rfl index finite args code
    ⟨Raw.start machine fid code,[],0⟩ (Calls.boot f fid (loaded f args) ⟨1,1⟩).live [] body rfl rfl rfl (suits good) pre
    ⟨⟨(Calls.entered fine first).both⟩,rfl,rfl,by simp⟩ (fun _ _ _ _ h => h.2) input
  refine ⟨D+1,T,fun b deep long fuel enough => ?_⟩
  rw [Calls.starts (begins b (by omega))]
  exact ready b (b.depth-1) (by omega) (by simpa using long) (by simp only [List.length_nil]; omega) fuel enough

theorem package (accepted : Calls.accepts handed p = true) (levels : layered p = true)
    (covered : Covered p) : Package.Correct p := by
  refine fun i f code args input index body good pre => ⟨fun b n => ?_,fun finite => ?_⟩
  · have ok := safe (b := b) (n := n) accepted covered index body good pre input
    cases result : Calls.enter p i args b n input with
    | rejected why site ticks =>
      rw [result] at ok
      have eq : why = .limit := ok
      exact .inr ⟨site,ticks,by rw [eq]⟩
    | success out =>
      rw [result] at ok
      exact .inl ⟨out,rfl,ok,Calls.ensured result⟩
  · obtain ⟨depth,steps,all⟩ := total accepted covered (layeredSound levels) index body finite good pre input
    refine ⟨depth,steps,fun b deep long n fuel => ?_⟩
    obtain ⟨out,done,post⟩ := all b deep long n fuel
    exact ⟨out,done,post,Calls.ensured done⟩

end Makoto.S1.Raw.Full.Goal.Package.Composed
