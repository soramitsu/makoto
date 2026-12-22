import DataBalance

namespace Makoto.S1.Raw.Data
open Schema
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

variable {v w x y : Value} {s t u : Store} {o : Operand} {d : Change}

theorem bindOk {α β : Type} {e : X α} {k : α → X β} {b : β} :
    (e >>= k) = .ok b ↔ ∃ a, e = .ok a ∧ k a = .ok b := by
  cases e with
  | ok a =>
    exact ⟨fun h => ⟨a,rfl,h⟩,by rintro ⟨_,eq,h⟩; cases eq; exact h⟩
  | error => simp; intro h; contradiction

theorem mustOk {α : Type} {a : α} {r : Option α} : must r = .ok a ↔ r = some a := by
  cases r <;> simp [must]

theorem pureOk {α : Type} {a b : α} : (pure a : X α) = .ok b ↔ a = b := Iff.of_eq (Except.ok.injEq a b)

theorem reqOk {b : Bool} {a : Unit} {why : Failure} :
    require b why = .ok a ↔ b = true := by
  cases a; cases b <;> simp [require] <;> first | contradiction | intro h; contradiction

theorem numFree {i : Int} {ty : IntTy} (ok : numberOp ty i = .ok v) : v.owners = [] := by
  unfold numberOp at ok
  split at ok <;> try contradiction
  cases ok
  simp [Value.owners,number]

theorem binaryFree {op : BinOp} (ok : binary op x y = .ok v) :
    x.owners = [] ∧ y.owners = [] ∧ v.owners = [] := by
  obtain ⟨tag,xs⟩ := x
  obtain ⟨ty,ys⟩ := y
  cases tag <;> cases xs <;> try contradiction
  cases ty <;> cases ys <;> try contradiction
  simp only [binary,bindOk,reqOk] at ok
  obtain ⟨_,_,accepted⟩ := ok
  refine ⟨by simp [Value.owners],by simp [Value.owners],?_⟩
  cases op <;> try contradiction
  all_goals first | exact numFree accepted | cases accepted; simp [bit,Value.owners]

theorem computed {r : Rvalue} (a : Nat) (ok : compute s r = .ok (v,t)) :
    t.inventory.count a + v.owners.count a = s.inventory.count a ∧ s.retired <:+ t.retired := by
  cases r <;> try contradiction
  all_goals
    simp only [compute,bindOk,mustOk,pureOk,reqOk,Prod.mk.injEq] at ok

  case Use =>
    obtain ⟨sum,e⟩ := operandCount a ok
    exact ⟨sum,⟨[],e.symm⟩⟩
  case Binary =>
    obtain ⟨⟨x,u⟩,left,⟨y,t'⟩,right,z,eval,h,g⟩ := ok
    dsimp only at right eval g
    subst t v
    obtain ⟨xh,yh,zh⟩ := binaryFree eval
    obtain ⟨one,e⟩ := operandCount a left
    obtain ⟨two,h⟩ := operandCount a right
    rw [xh] at one
    rw [yh] at two
    simp only [List.count_nil,Nat.add_zero] at one two
    exact ⟨by simpa [zh] using two.trans one,⟨[],(h.trans e).symm⟩⟩
  case Load =>
    obtain ⟨x,_,_,clean,rfl,rfl⟩ := ok
    have no : x.owners = [] := by simpa using clean
    simp [no]
  case Len =>
    obtain ⟨x,_,eval⟩ := ok
    split at eval <;> try contradiction
    cases eval
    simp [number,Value.owners]
  case Unbox op =>
    cases op <;> try contradiction
    simp only [bindOk,mustOk] at ok
    obtain ⟨pair,seen,eval⟩ := ok
    split at eval <;> try contradiction
    rename_i ticket value rem
    cases eval
    obtain ⟨sum,e⟩ := operandCount a seen
    refine ⟨?_,⟨[ticket],by simp [e]⟩⟩
    simp [Store.inventory,Store.ids,Value.owners,List.count_append,List.count_cons] at sum ⊢
    omega
  all_goals
    obtain ⟨⟨xs,u⟩,seen,h,g⟩ := ok
    dsimp only at h g
    subst v t
    obtain ⟨sum,e⟩ := operandsCount a seen
    exact ⟨by simpa [Value.owners] using sum,⟨[],e.symm⟩⟩

def emitted : Option Value → List Nat
  | some v => v.owners
  | none => []

def conserves (a : Nat) (s : Store) (d : Change) :=
  d.data.inventory.count a + (emitted d.result).count a = s.inventory.count a ∧
  s.retired <:+ d.data.retired

theorem branchCount (a : Nat) (ok : branch s o = .ok d) : conserves a s d := by
  obtain ⟨read,none⟩ := truth ok
  obtain ⟨sum,eq⟩ := operandCount a read
  exact ⟨by simpa [none,emitted,bit,Value.owners] using sum,⟨[],eq.symm⟩⟩

theorem actionCount {f : Func} {k : StmtKind} (a : Nat)
    (ok : perform f s k = .ok d) : conserves a s d := by
  cases k <;> try contradiction
  all_goals
    first
    | cases ok; simp [conserves,emitted]
    | exact branchCount a ok
    | simp only [perform,bindOk,mustOk,pureOk,reqOk] at ok

  case Let =>
    obtain ⟨⟨x,u⟩,calcOk,t,assigned,rfl⟩ := ok
    dsimp only at assigned
    obtain ⟨sum,seq⟩ := computed a calcOk
    obtain ⟨change,same⟩ := assignCount a assigned
    exact ⟨by simpa [emitted] using change.trans sum,by simpa [same] using seq⟩
  case Assign =>
    obtain ⟨_,_,_,_,⟨x,u⟩,read,t,assigned,rfl⟩ := ok
    dsimp only at assigned
    obtain ⟨sum,seq⟩ := operandCount a read
    obtain ⟨change,same⟩ := assignCount a assigned
    exact ⟨by simpa [emitted] using change.trans sum,⟨[],(same.trans seq).symm⟩⟩
  case Drop =>
    obtain ⟨t,dropped,rfl⟩ := ok
    simpa [conserves,emitted] using dropCount a dropped
  case Return arg =>
    cases arg with
    | none =>
      cases ok
      simp [conserves,emitted,unit,Value.owners]
    | some =>
      simp only [bindOk,mustOk,pureOk] at ok
      obtain ⟨⟨v,t⟩,read,rfl⟩ := ok
      obtain ⟨sum,seq⟩ := operandCount a read
      exact ⟨sum,⟨[],seq.symm⟩⟩
  case BoundsCheck =>
    obtain ⟨temp,_,eq⟩ := ok
    split at eq <;> try contradiction
    simp only [bindOk,mustOk,reqOk] at eq
    obtain ⟨_,_,_,read,done⟩ := eq
    split at done <;> try contradiction
    split at done <;> try contradiction
    simp only [bindOk,mustOk,pureOk,reqOk] at done
    obtain ⟨_,_,u,assigned,rfl⟩ := done
    obtain ⟨sum,seq⟩ := operandCount a read
    obtain ⟨change,same⟩ := assignCount a assigned
    refine ⟨?_,⟨[],(same.trans seq).symm⟩⟩
    change u.inventory.count a + [].count a = s.inventory.count a
    simpa [number,Value.owners] using change.trans sum

theorem effectCount {f : Func} {k : Spine Window} (a : Nat)
    (ok : effect f s k = .ok d) : conserves a s d := by
  unfold effect at ok
  split at ok <;> try contradiction
  · split at ok
    · exact actionCount a ok
    · cases ok; simp [conserves,emitted]
  · exact branchCount a ok
  · cases ok; simp [conserves,emitted]

theorem conservesInventory {f : Func} {k : Spine Window}
    (ok : effect f s k = .ok d) (free : emitted d.result = []) :
    d.data.inventory.Perm s.inventory ∧ s.retired <:+ d.data.retired := by
  refine ⟨List.perm_iff_count.mpr ?_, (effectCount 0 ok).2⟩
  intro i
  simpa [free] using (effectCount i ok).1

#print axioms computed
#print axioms actionCount
#print axioms effectCount
#print axioms conservesInventory
end Makoto.S1.Raw.Data
