import MutPath

/-! Word stores and assertions in a procedure with borrowed parameters.
A check sees the pre-write path, including the old value of its own
destination. The fresh version only enters the continuation. -/
namespace Makoto.S1.Mutable
open Bridge Emit Owned

def put (f : Fn) (dst : Nat) (a : Arg) (p : Cursor) : Option Cursor :=
  if f.editable dst = true ∧ kind f.base dst = some false ∧ wordArg a = true then do
    let v ← argument p.path a
    write p f.base dst (some v)
  else none

def binary (f : Fn) (site dst : Nat) (op : Bin) (a b : Arg) (p : Cursor) : Option Cursor :=
  if f.editable dst = true ∧ kind f.base dst = some false ∧ outputKind op = false ∧
      wordArg a = true ∧ wordArg b = true then do
    let v := opTerm op (← argument p.path a) (← argument p.path b)
    write (p.raise f.base site "overflow" (word v)) f.base dst (some v)
  else none

def comparison (f : Fn) (dst : Nat) (op : Bin) (a b : Arg) (p : Cursor) : Option Cursor :=
  if f.editable dst = true ∧ kind f.base dst = some true ∧ outputKind op = true ∧
      wordArg a = true ∧ wordArg b = true then do
    let v := opTerm op (← argument p.path a) (← argument p.path b)
    write p f.base dst (some (.decide v))
  else none

def assertion (f : Fn) (site : Nat) (q : Formula) (p : Cursor) : Option Cursor := do
  let v ← expr p.path.vars none q
  return (p.raise f.base site "assert" v).learn [v]

variable {ds : Table} {f : Fn} {id site dst : Nat} {p out : Cursor} {a b : Arg}
    {old s : State} {entry : Scope} {ρ : Env} {Q : Post State Int} {v : Term}

private theorem raised {label : String}
    (ok : Proved (p.raise f.base site label v).supply)
    (real : Realizes p.path s ρ) : v.holds ρ := by
  unfold Proved Cursor.raise at ok
  rw [List.map_append] at ok
  exact ok _ (List.mem_append_right _ List.mem_cons_self) ρ real.1 real.2.1

private theorem store_wp {test : State → Bool} {value : State → Int}
    (ready : test s = true) (safe : wf (value s))
    (next : Q (Bridge.set s dst (value s)) .next) :
    wp (program ds) (id,old) (store id site dst test value) Q s := by
  apply enabled_wp
  · simp [ready,safe]
  · simpa [wp,Op.checked] using next

private theorem assign {x : Int} (h : Context f old entry p s ρ)
    (allowed : f.editable dst = true) (slot : kind f.base dst = some false)
    (ok : write p f.base dst (some v) = some out)
    (bound : Within p.path.decls.length v) (safe : wf x) (value : v.val ρ = x)
    (next : ∀ t σ, Context f old entry out t σ → (∀ i, i < p.path.decls.length → ρ i = σ i) → Q t .next) :
    Q (Bridge.set s dst x) .next := by
  obtain ⟨pre,scope⟩ := write_scope ok h.scope (by simpa using bound)
  obtain ⟨σ,real,ext⟩ := Total.write_value ok h.scope h.real bound slot safe value
  exact next _ σ (h.advance (h.frame.write allowed safe slot safe) scope real pre.length_le ext) ext

theorem put_sound : Models ds id f (.put site dst a) (fun _ => put f dst a) := by
  intro entry p out done ok
  unfold put at done
  split at done
  case isFalse => contradiction
  rename_i legal
  obtain ⟨allowed,slot,input⟩ := legal
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨v,arg,stored⟩ := done
  refine ⟨by rwa [Proved,← write_raised stored],?_⟩
  intro old s ρ Q h next
  obtain ⟨ready,value⟩ := argument_value h.real arg
  have safe := h.word input arg
  rw [code]
  apply store_wp ready safe
  exact assign h allowed slot stored (argument_scoped h.scope arg) safe value next

theorem binary_sound {op : Bin} :
    Models ds id f (.binary site dst op a b) (fun _ => binary f site dst op a b) := by
  intro entry p out done ok
  unfold binary at done
  split at done
  case isFalse => contradiction
  rename_i legal
  obtain ⟨allowed,slot,_⟩ := legal
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨u,la,v,rb,stored⟩ := done
  have check : Proved (p.raise f.base site "overflow" (word (opTerm op u v))).supply := by
    rwa [Proved,← write_raised stored]
  refine ⟨prior_raise check,?_⟩
  intro old s ρ Q h next
  obtain ⟨left,lv⟩ := argument_value h.real la
  obtain ⟨right,rv⟩ := argument_value h.real rb
  have bound : Within p.path.decls.length (opTerm op u v) := by
    cases op <;> exact ⟨argument_scoped h.scope la,argument_scoped h.scope rb⟩
  have value : (opTerm op u v).val ρ = compute op (read s a) (read s b) := by
    rw [← lv,← rv]
    cases op <;> rfl
  have safe : wf (compute op (read s a) (read s b)) := by
    simpa [word,Term.holds,Term.val,value,wf] using raised check h.real
  rw [code]
  apply store_wp (Bool.and_eq_true_iff.mpr ⟨left,right⟩) safe
  exact assign (p := p.raise f.base site "overflow" (word (opTerm op u v)))
    ⟨h.frame,h.scope,h.real,h.saved,h.bound⟩ allowed slot stored bound safe value next

theorem comparison_sound {op : Bin} :
    Models ds id f (.cmp site dst op a b) (fun _ => comparison f dst op a b) := by
  intro entry p out done ok
  unfold comparison at done
  split at done
  case isFalse => contradiction
  rename_i legal
  obtain ⟨allowed,slot,flag,_⟩ := legal
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at done
  obtain ⟨u,la,v,rb,stored⟩ := done
  refine ⟨by rwa [Proved,← write_raised stored],?_⟩
  intro old s ρ Q h next
  obtain ⟨left,lv⟩ := argument_value h.real la
  obtain ⟨right,rv⟩ := argument_value h.real rb
  let x := compute op (read s a) (read s b)
  have bound : Within p.path.decls.length (.decide (opTerm op u v)) := by
    cases op <;> exact ⟨argument_scoped h.scope la,argument_scoped h.scope rb⟩
  have bit : fits true x := by
    unfold x
    cases op <;> simp [outputKind] at flag <;> simp [compute,fits] <;> omega
  have safe : wf x := by
    change x = 0 ∨ x = 1 at bit
    rcases bit with z|z <;> rw [z] <;> decide
  have value : (Term.decide (opTerm op u v)).val ρ = x := by
    unfold x
    rw [← lv,← rv]
    cases op <;> simp [outputKind] at flag <;> simp [compute,Term.val,opTerm] <;> split <;> simp_all
  rw [code]
  apply store_wp (Bool.and_eq_true_iff.mpr ⟨left,right⟩) safe
  obtain ⟨pre,scope⟩ := write_scope stored h.scope (by simpa using bound)
  obtain ⟨σ,real,ext⟩ := Total.write_value stored h.scope h.real bound slot bit value
  exact next _ σ (h.advance (h.frame.write allowed safe slot bit) scope real pre.length_le ext) ext

theorem assertion_sound {q : Formula} :
    Models ds id f (.check site q) (fun _ => assertion f site q) := by
  intro entry p out done ok
  simp only [assertion,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at done
  obtain ⟨v,hv,rfl⟩ := done
  have check : Proved (p.raise f.base site "assert" v).supply := ok
  refine ⟨prior_raise check,?_⟩
  intro old s ρ Q h next
  have valid := raised check h.real
  obtain ⟨defined,value⟩ := expr_sound (v := none) h.vars (by simp) hv
  have bound := expr_scoped h.scope.2 (by simp) hv
  refine ⟨⟨defined,value.symm.trans valid⟩, next s ρ ?_ (fun _ _ => rfl)⟩
  have sc := learn_scoped (ts := [v]) h.scope (by simpa using bound)
  refine ⟨h.frame,sc,⟨h.real.1,?_,h.real.2.2⟩,h.saved,h.bound⟩
  intro t m
  rcases List.mem_append.mp m with prior | one
  · exact h.real.2.1 t prior
  · cases List.mem_singleton.mp one
    exact valid

namespace StoreControls

private def proc : Fn :=
  ⟨⟨"update",[⟨.source "x" 0,false⟩,⟨.source "y" 0,false⟩,⟨.source "z" 0,false⟩,
    ⟨.temp 0,true⟩],3,[],[],.skip,none⟩,[.RefMut,.Ref,.Value],[],.skip,false⟩

private def start : Cursor :=
  { path := { vars := fun i => if i = 0 then some (.var 0) else none
              decls := [("x0_x",.int)], facts := [word (.var 0)] }
    supply := { version := fun _ => 1 } }

theorem illegal :
    put proc 1 (.num 1) start = none ∧ put proc 2 (.num 1) start = none ∧
    put proc 3 (.num 1) start = none ∧ put proc 4 (.num 1) start = none ∧
    put proc 0 (.flag false) start = none ∧ put proc 0 (.num 4294967296) start = none ∧
    put proc 0 (.reg 3) start = none ∧
    binary proc 1 1 .add (.num 1) (.num 2) start = none ∧
    binary proc 1 0 .le (.num 1) (.num 2) start = none ∧
    assertion proc 1 (.binary .eq .result (.num 0)) start = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- The equality for the fresh x cannot be a premise of its overflow goal.
theorem overflow : ∃ q, binary proc 1 0 .add (.reg 0) (.num 1) start = some q ∧
    ¬ Proved q.supply := by
  refine ⟨_,rfl,?_⟩
  change ¬ Valid [⟨"update#s1.overflow.1","overflow",start.path.decls,start.path.facts,
    word (.add (.var 0) (.int 1))⟩]
  intro valid
  have bad : (0 : Int) = 1 := valid _ List.mem_cons_self (fun _ => 4294967295)
    trivial (by simp [start,Holds,word,Term.holds,Term.val])
  contradiction

-- After x := 1 the check uses the new binder, even when x was zero.
theorem current : ∃ t q, put proc 0 (.num 1) start = some t ∧
    assertion proc 2 (.binary .eq (.reg 0) (.num 0)) t = some q ∧
    ¬ Proved q.supply := by
  refine ⟨_,_,rfl,rfl,?_⟩
  change ¬ Valid [⟨"update#s2.assert.1","assert",[("x0_x",.int),("x1_x",.int)],
    [word (.var 0),.eq (.var 1) (.int 1),word (.var 1)],.eq (.var 1) (.int 0)⟩]
  intro valid
  have bad : (0 : Int) = 1 := valid _ List.mem_cons_self (fun i => i)
    trivial (by simp [Holds,word,Term.holds,Term.val])
  contradiction

end StoreControls
end Makoto.S1.Mutable
