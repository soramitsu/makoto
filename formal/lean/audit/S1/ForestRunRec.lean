import ForestRunFrame
import ForestDecodePlans

/-! A recursive edge lends each root as a whole array. The declared
parameter count determines both formal positions and caller roots.
The callee starts with no temporaries, including no pending options. -/
namespace Makoto.S1.Forest
open Loans

def initial (n : Nat) (a : Roots) (i : Nat) (x : Int) : Frame := fun j =>
  if j < n then some (.array (a j))
  else if j = n then some (.num .usize i)
  else if j = n+1 then some (.num .u8 x)
  else none

def resumed (n : Nat) (a : Roots) (s : Frame) : Frame :=
  fun j => if j < n then some (.array (a j)) else s j

variable {ns : List Nat} {a : Roots} {s t : Frame} {i j n : Nat} {x : Int}

theorem initial_free (a : Roots) (i : Nat) (x : Int) (later : n+1 < j) :
    initial n a i x j = none := by
  simp [initial,show ¬j < n by omega,show j ≠ n by omega,show j ≠ n+1 by omega]

theorem initial_count (n : Nat) (a : Roots) (i : Nat) (x : Int) :
    initial n a i x n = some (.num .usize i) := by simp [initial]

theorem initial_arg (n : Nat) (a : Roots) (i : Nat) (x : Int) :
    initial n a i x (n+1) = some (.num .u8 x) := by simp [initial,show ¬ n+1 < n by omega]

theorem State.initial (base : State ns s a) (i : Nat) (x : Int) :
    State ns (Forest.initial ns.length a i x) a :=
  ⟨fun _ lt => if_pos lt,base.len,base.typed⟩

theorem State.resumed (base : State ns t a) (s : Frame) :
    State ns (Forest.resumed ns.length a s) a :=
  ⟨fun _ lt => if_pos lt,base.len,base.typed⟩

private def whole (i : Nat) : Loan := ⟨i,⟨i,[]⟩,true,false⟩

private theorem apart (s : Frame) (rs : List Nat) (ok : rs.Nodup) :
    pairs s (rs.map whole) = true := by
  induction rs with
  | nil => rfl
  | cons i rest ih =>
    rw [List.nodup_cons] at ok
    rw [List.map_cons,pairs,ih ok.2,Bool.and_true,List.all_eq_true]
    intro l mem
    obtain ⟨j,member,rfl⟩ := List.mem_map.mp mem
    have ne : i ≠ j := fun e => ok.1 (e.symm ▸ member)
    simp [Loans.apart,whole,ne]

private theorem formals (n : Nat) : (recPlan n).formals = List.range n ++ [n,n+1] := by
  simp [Mixed.Plan.formals,recPlan,Function.comp_def]

private theorem valid (s : Frame) (n : Nat) : (recPlan n).check s = true := by
  rw [Mixed.Plan.check,formals]
  simp [List.nodup_append,recPlan,Mixed.independent,Mixed.avoids,
    Mixed.moving,List.all_eq_true,Mixed.isolated,List.nodup_range]
  exact ⟨fun _ _ => by omega,fun _ _ => by omega,fun _ _ => by omega⟩

private theorem read_root (base : State ns s a) (lt : i < ns.length) :
    read (Mixed.caller s (recPlan ns.length)) (whole i) = some (.array (a i)) := by
  change Loans.read s (whole i) = _
  simp [Loans.read,whole,readView,view,base.root i lt,descend,Value.allowed,
    allowed_all_iff.mpr ((base.typed i lt).live .read),guard]

theorem prepare_rec (base : State ns s a) (idx : s (ns.length+3) = some (.num .usize i))
    (arg : s (ns.length+1) = some (.num .u8 x)) :
    Mixed.prepare s (recPlan ns.length) = some (s,initial ns.length a i x) := by
  let n := ns.length
  have count : operand s (.copy (n+3)) = some (.num .usize i,s) := by
    simp [operand,readSlot,n,idx,Value.num,Value.allowed,guard]
  have byte : operand s (.copy (n+1)) = some (.num .u8 x,s) := by
    simp [operand,readSlot,n,arg,Value.num,Value.allowed,guard]
  have ready : Mixed.Ready s (recPlan n) := by
    refine ⟨valid s n,?_,apart _ _ List.nodup_range,?_,?_⟩
    · intro b mem
      simp only [recPlan,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨_,_,count⟩
      exact ⟨_,_,byte⟩
    · simp [stable,recPlan]
    · intro l mem
      change l ∈ (List.range n).map whole at mem
      obtain ⟨j,member,rfl⟩ := List.mem_map.mp mem
      exact ⟨_,read_root base (List.mem_range.mp member)⟩
  obtain ⟨e,prep,bindings⟩ := ready.prepare
  have first := bindings.values (n,.copy (n+3)) List.mem_cons_self
  have second := bindings.values (n+1,.copy (n+1)) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_,_,e₁,slot₁⟩ := first
  obtain ⟨_,_,e₂,slot₂⟩ := second
  change operand s (.copy (n+3)) = _ at e₁
  change operand s (.copy (n+1)) = _ at e₂
  rw [count] at e₁
  rw [byte] at e₂
  cases e₁
  cases e₂
  have eq : e = initial n a i x := by
    funext j
    by_cases lt : j < n
    · have mem : whole j ∈ (recPlan n).loans :=
        List.mem_map_of_mem (f := whole) (List.mem_range.mpr lt)
      obtain ⟨v,seen,slot⟩ := bindings.loans _ mem
      rw [read_root base lt] at seen
      cases seen
      exact slot.trans (if_pos lt).symm
    by_cases atI : j = n
    · subst j
      exact slot₁.trans (initial_count _ _ _ _).symm
    by_cases atX : j = n+1
    · subst j
      exact slot₂.trans (initial_arg _ _ _ _).symm
    rw [initial_free _ _ _ (by omega)]
    exact bindings.untouched _ (by simp [formals,lt,atI,atX])
  rw [eq] at prep
  exact prep

private theorem restore_roots (base : State ns t a) (rs : List Nat)
    (ok : ∀ i ∈ rs, i < ns.length) (s : Frame) :
    restore t (rs.map whole) s = some (fun j => if j ∈ rs then some (.array (a j)) else s j) := by
  induction rs generalizing s with
  | nil => simp [restore]
  | cons i rest ih =>
    change (do
      let v ← t i
      let u ← assign s ⟨i,[]⟩ v
      restore t (rest.map whole) u) = _
    rw [base.root _ (ok _ List.mem_cons_self)]
    change restore t (rest.map whole) (setSlot s i (some (.array (a i)))) = _
    rw [ih (fun _ m => ok _ (List.mem_cons_of_mem _ m))]
    congr 1
    funext j
    by_cases same : j = i
    · subst j
      simp [setSlot]
    simp [setSlot,same]

theorem finish_rec (s : Frame) (base : State ns t a) :
    Mixed.finish (recPlan ns.length) s t .unit = some (resumed ns.length a s) := by
  have ready : Mixed.returned (recPlan ns.length) t = true := by
    rw [Mixed.returned,List.all_eq_true]
    intro l mem
    obtain ⟨j,member,rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp member
    simp [readSlot,base.root j lt,Value.allowed,
      allowed_all_iff.mpr ((base.typed j lt).live .read),guard]
  have back : restore t (recPlan ns.length).loans s = some (resumed ns.length a s) := by
    simpa only [List.mem_range] using
      restore_roots base (List.range ns.length) (fun _ m => List.mem_range.mp m) s
  simp only [Mixed.finish,ready,back]
  rfl

end Makoto.S1.Forest
