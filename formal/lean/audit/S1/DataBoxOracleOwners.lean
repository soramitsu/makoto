import DataBoxOracleEntry

/-! Erase the unused supply of names. Only arguments and actual grants can
    account for owners in the result or for a retired identity. -/
namespace Makoto.S1.Raw.Full.BoxOracle
open Schema
set_option autoImplicit false
set_option maxHeartbeats 3000000

def grants (oracle : Oracle) : Nat → Nat
  | 0 => 0
  | n+1 => grants oracle n + if oracle n then 1 else 0

def Flow (oracle : Oracle) (s u : State) : Prop :=
  s.next ≤ u.next ∧ ∃ ids, s.stock = ids ++ u.stock ∧
    grants oracle u.next = grants oracle s.next + ids.length

variable {oracle : Oracle} {s t u : State} {p : Program} {f : Func} {l : Nat} {o : Operand}
variable {k : StmtKind} {d : Change} {stack : Spine Window} {b : Budget} {fuel : Nat}
variable {c : Config Window} {out : Answer Window State Value}

theorem Flow.refl (oracle : Oracle) (s : State) : Flow oracle s s :=
  ⟨Nat.le_refl _,[],rfl,by simp⟩

theorem Flow.trans (ab : Flow oracle s t) (bc : Flow oracle t u) : Flow oracle s u := by
  obtain ⟨le₁,as,first,a⟩ := ab
  obtain ⟨le₂,bs,last,b⟩ := bc
  exact ⟨Nat.le_trans le₁ le₂,as ++ bs,by rw [first,last,List.append_assoc],
    by rw [b,a,Nat.add_assoc,List.length_append]⟩

theorem installFlow (ok : install oracle s l o = some u) : Flow oracle s u := by
  simp only [install,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists] at ok
  obtain ⟨x,t,_,v,r,took,w,_,rfl⟩ := ok
  cases choice : oracle s.next
  · simp only [draw,Heap.run,choice,Bool.false_eq_true,if_false,Option.some.injEq,Prod.mk.injEq] at took
    obtain ⟨rfl,rfl⟩ := took
    exact ⟨Nat.le_succ _,[],rfl,by simp [grants,choice]⟩
  · cases stock : s.stock with
    | nil => simp [draw,Heap.run,choice,stock] at took
    | cons a as =>
      simp only [draw,Heap.run,choice,stock,if_true,Option.some.injEq,Prod.mk.injEq] at took
      obtain ⟨rfl,rfl⟩ := took
      exact ⟨Nat.le_succ _,[a],stock,by simp [grants,choice]⟩

theorem liftFlow {r : X Full.Change} (ok : liftX s r = .ok d) : Flow oracle s d.data := by
  cases r with
  | error => contradiction
  | ok a => cases ok; exact ⟨Nat.le_refl _,[],rfl,by simp [lift]⟩

theorem performFlow (ok : perform oracle p f s k = .ok d) : Flow oracle s d.data := by
  unfold perform at ok
  split at ok
  · simp only [bindOk,reqOk,mustOk,pureOk] at ok
    obtain ⟨_,_,u,put,rfl⟩ := ok
    exact installFlow put
  · exact liftFlow ok

theorem effectFlow (ok : effectAt machine (engine oracle) p f s stack = .ok d) :
    Flow oracle s d.data := by
  unfold effectAt at ok
  split at ok <;> try contradiction
  · split at ok
    · exact performFlow ok
    · cases ok; exact .refl _ _
  · exact liftFlow ok
  · cases ok; exact .refl _ _

theorem driveFlow (ok : drive machine (engine oracle) p f b fuel c s = .success out) :
    Flow oracle s out.memory := by
  induction fuel generalizing c s out with
  | zero => contradiction
  | succ n ih =>
    rw [drive] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i d effectOk
    have here := effectFlow effectOk
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · cases rest : drive machine (engine oracle) p f b n (step machine p b d.advice c).state d.data with
      | rejected => rw [rest] at ok; contradiction
      | success q => rw [rest] at ok; cases ok; exact here.trans (ih (out := q) rest)
    · split at ok <;> try contradiction
      cases ok
      exact here

/-- Every returned or retired identity comes from the arguments or from
    the consumed prefix of fresh names. Exactly one name is consumed per
    successful draw in the cursor interval. None can appear twice. -/
theorem owners {bytes : List UInt8} {fid next : Nat} {code : Block} {args : List Value} {t : Store}
    (read : decodeAll bytes = some p) (index : p.fns[fid]? = some f)
    (body : f.body = some code) (checked : function p f = true) (init' : init p f args = some t)
    (ran : entry oracle next bytes fid args b fuel = .success out) :
    next ≤ out.memory.next ∧ out.memory.store.ids = [] ∧ out.value.live = true ∧
    fits p false 64 f.ret out.value = true ∧ (out.value.owners ++ out.memory.store.retired).Nodup ∧
    ∃ issued, (initial t next code.length).stock = issued ++ out.memory.stock ∧
      grants oracle out.memory.next = grants oracle next + issued.length ∧
      (out.value.owners ++ out.memory.store.retired).Perm (args.flatMap Value.owners ++ issued) := by
  simp only [entry,read,enter,index,body,init',checked,if_true] at ran
  split at ran <;> try contradiction
  obtain ⟨le,issued,stock,count⟩ := driveFlow ran
  obtain ⟨_,_,_,⟨_,finish',perm,nodup,_⟩,_⟩ :=
    Full.correct (lawful oracle) (fresh (initialized init').2.1 oracle next code.length) ran
  change finish p f out.memory.store out.value = true at finish'
  simp only [Full.finish,Bool.and_eq_true,List.isEmpty_iff] at finish'
  obtain ⟨⟨empty,live⟩,typed⟩ := finish'
  have done : out.memory.store.inventory = out.memory.store.retired := by simp [Store.inventory,empty]
  rw [books,books,done,stock,← List.append_assoc,← List.append_assoc] at perm
  rw [books,done,← List.append_assoc] at nodup
  refine ⟨le,empty,live,typed,(List.nodup_append.mp nodup).1,issued,stock,count,?_⟩
  rw [← (initialized init').1]
  apply List.perm_iff_count.mpr
  intro i
  have exactCount := List.perm_iff_count.mp perm i
  rw [List.count_append,List.count_append (l₁ := (initial t next code.length).store.inventory ++ issued)] at exactCount
  exact Nat.add_right_cancel exactCount

#print axioms owners
end Makoto.S1.Raw.Full.BoxOracle
