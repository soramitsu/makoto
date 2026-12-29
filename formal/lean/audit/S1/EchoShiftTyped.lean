import EchoShiftInput
import EchoShiftChecked

namespace Makoto.S1.Raw.Full.Goal.EchoShiftInput
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def verified (bs : List UInt8) : Bool :=
  (EchoModel.decode bs).any fun p =>
    (p.fns[6]?.any fun f => check p f && output f) && EchoRows.selected EchoRows.Shift.allRows p 6

/-- Preserve the two slice guarantees carried by Goal.returns together
    with the explicit function postcondition. -/
theorem withSlices [Meaning] {p : Program} {f : Func} {i : Nat}
    {code : Block} {vs : List Value} {level : Nat → Nat}
    (accepted : Calls.accepts handed p = true) (settled : Settled p)
    (layered : Layered p level) (index : p.fns[i]? = some f) (body : f.body = some code)
    (finite : f.mayDiverge = false) (good : Static.Admissible p f vs)
    (pre : Requires p f vs) (input : Calls.Oracle) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine i code,[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.enter p i vs b fuel input = .success out ∧
          Static.Has p false f.ret out.value ∧ Complete p f out.memory.live.store ∧
          Spans p f vs out.memory.live.store ∧ Promises p f vs out.memory.live.store out.value := by
  have fine := Calls.checkedAll accepted i f index (by simp [body])
  have begins : ∀ b : Budget, 0 < b.depth →
      Calls.Begins p i vs b f ⟨Raw.start machine i code,[],0⟩ (loaded f vs) := by
    intro b depth
    obtain ⟨m,begins⟩ := Calls.begun fine index body good depth
    have eq := Calls.ready fine good
    rw [begins.2.2.2.2] at eq
    cases eq
    exact begins
  have first := begins ⟨1,1⟩ (by simp)
  let Q := fun t v => Static.Has p false f.ret v ∧ Complete p f t ∧ Spans p f vs t ∧ Promises p f vs t v
  obtain ⟨d,t,run⟩ := returns (h := f) (Q0 := Q) handedLend accepted settled layered (level i) i f
    rfl index finite vs code ⟨Raw.start machine i code,[],0⟩ (Calls.boot f i (loaded f vs) ⟨1,1⟩).live []
    body rfl rfl rfl (suits good) pre ⟨⟨(Calls.entered fine first).both⟩,rfl,rfl,by simp⟩
    (fun _ _ value full post => ⟨value,full,post⟩) input
  refine ⟨d+1,t,fun b deep long fuel enough => ?_⟩
  rw [Calls.starts (begins b (by omega))]
  exact run b (b.depth-1) (by omega) (by simpa using long)
    (by simp only [List.length_nil]; omega) fuel enough

theorem returned {q : Program} {f : Func} {v : Value}
    (ok : output f = true) (typed : Static.Has q false f.ret v) : v = Full.unit := by
  unfold output at ok
  split at ok <;> try contradiction
  rename_i ret _
  rw [ret] at typed
  cases typed with
  | gap bad => contradiction
  | unit => rfl

theorem total {bs : List UInt8} (ok : verified bs = true) :
    ∃ p f code, (∀ q, Represents bs q ↔ q = p) ∧ p.fns[6]? = some f ∧
      f.body = some code ∧ (∃ m, Follows p m) ∧ ∀ [m : Meaning], Follows p m →
        ∀ (xs : List Int) (k used : Nat), EchoParse.Bytes xs → xs.length < 2^64 →
          k ≤ used → used ≤ xs.length → ∀ input,
          ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
            ∀ fuel, rank b (⟨Raw.start machine 6 code,[],0⟩ : Config Window) < fuel →
              ∃ out ys, Calls.enter p 6 (args xs k used) b fuel input = .success out ∧
                out.value = Full.unit ∧
                out.memory.live.store.locals[0]? = some (EchoParse.input ys) ∧
                EchoParse.Bytes ys ∧ ys.length = xs.length ∧
                (∀ i : Int, 0 ≤ i → i < (used : Int) - k →
                  Makoto.Seq.get ys i = Makoto.Seq.get xs (i + k)) ∧
                Promises p f (args xs k used) out.memory.live.store out.value ∧
                Calls.Ensures p 6 (args xs k used) b fuel out input := by
  obtain ⟨p,read,tests⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨entry,rows⟩ := Bool.and_eq_true_iff.mp tests
  have pass : EchoRows.verifySelected EchoRows.Shift.allRows bs 6 = true :=
    (Option.any_eq_true ..).mpr ⟨p,read,rows⟩
  obtain ⟨q,f,code,gs,repr,slot,body,finite,gen,_,model,valid⟩ := EchoRows.Shift.certified pass
  have decoded : decodeAll bs = some p := by
    simpa only [EchoModel.decode,decodeAll,decodeAt,packQuickEq] using read
  have eq := (repr p).mp (represents decoded)
  subst q
  rw [slot,Option.any_some] at entry
  obtain ⟨before,after⟩ := Bool.and_eq_true_iff.mp entry
  have selection : Subset.check p [6].contains = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rows).1).2
  refine ⟨p,f,code,repr,slot,body,model,?_⟩
  intro m follows xs k used bytes size lo hi input
  obtain ⟨admissible,pre⟩ := ready before bytes size lo hi
  let subset := Subset.program p [6].contains
  have proved : Settled subset := by
    apply Subset.settled selection
    intro j keep g hs atIndex _ generated
    have same : j = 6 := by simpa using keep
    subst j
    rw [slot] at atIndex
    cases atIndex
    rw [gen] at generated
    cases generated
    exact (valid follows).1
  simp only [Subset.check,Bool.and_eq_true,beq_iff_eq] at selection
  obtain ⟨⟨⟨width,accepted⟩,levels⟩,_⟩ := selection
  have req := (Requires.withLayout (p := p) (q := subset) rfl width f _).mp pre
  obtain ⟨d,t,runs⟩ := withSlices accepted proved (layeredSound levels) (Subset.kept slot rfl)
    body finite (Subset.admissible admissible) req input
  refine ⟨d,t,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,success,typed,complete,spans,post⟩ := runs b deep long fuel enough
  obtain ⟨ys,readOut,byteOut,len⟩ := preserved before complete spans
  have actual := Calls.Extend.enter (Subset.extension p [6].contains) success
  have promises := (Promises.withLayout (p := p) (q := subset) rfl width f _ _ _).mpr post
  exact ⟨out,ys,actual,returned after typed,readOut,byteOut,len,
    shifted before after readOut promises,promises,Calls.ensured actual⟩

#print axioms withSlices
#print axioms total
end Makoto.S1.Raw.Full.Goal.EchoShiftInput
