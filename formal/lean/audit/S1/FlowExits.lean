import FlowLink

/-! Rules 2 §9.7 loop exits. Number the false edge zero and the breaks in
traversal order. The selector is fresh even when the guard or a variable
changes on the way to a break. Only the selected edge has to be feasible. -/
namespace Makoto.S1.Bridge.Extended
open Emit

namespace Exit
abbrev Binders := List (String × Carrier)

/-- A break in a later arm can precede the break reached by an earlier
arm's fallthrough. Keep the union of surviving declarations in allocation
order, counting a shared prefix just once. The checked per-edge map below
rejects an incomplete trace. -/
def union (h : Path) (edges : List Path) (u : Supply) : Binders :=
  let needed := edges.flatMap fun x => x.decls.drop h.decls.length
  h.decls ++ (u.allocated.reverse.filter needed.contains).eraseDups

def index (xs ys : Binders) (i : Nat) := ys.idxOf (xs[i]?.getD ("",.int))

def relabel (m : Nat → Nat) : Term → Term
  | .var i => .var (m i)
  | .int i => .int i
  | .bool b => .bool b
  | .truth b => .truth b
  | .add a b => .add (relabel m a) (relabel m b)
  | .sub a b => .sub (relabel m a) (relabel m b)
  | .mul a b => .mul (relabel m a) (relabel m b)
  | .eq a b => .eq (relabel m a) (relabel m b)
  | .ne a b => .ne (relabel m a) (relabel m b)
  | .lt a b => .lt (relabel m a) (relabel m b)
  | .le a b => .le (relabel m a) (relabel m b)
  | .gt a b => .gt (relabel m a) (relabel m b)
  | .ge a b => .ge (relabel m a) (relabel m b)
  | .and a b => .and (relabel m a) (relabel m b)
  | .or a b => .or (relabel m a) (relabel m b)
  | .imp a b => .imp (relabel m a) (relabel m b)
  | .iff a b => .iff (relabel m a) (relabel m b)
  | .not a => .not (relabel m a)
  | .decide a => .decide (relabel m a)
  | .bnot a => .bnot (relabel m a)
  | .neg a => .neg (relabel m a)
  | .ite c a b => .ite (relabel m c) (relabel m a) (relabel m b)

def check (xs ys : Binders) :=
  decide xs.Nodup && xs.all ys.contains

structure Arm where
  test : Term
  vars : Scope
  guarded : List Term

def arm (decls : Binders) (mark : Nat) (x : Path) (k : Nat) : Arm :=
  let test := Term.eq (.var decls.length) (.int k)
  let rename := relabel (index x.decls decls)
  ⟨test,fun i => (x.vars i).map rename,
    (x.facts.drop mark).map (fun t => Term.imp test (rename t))⟩

def arms (decls : Binders) (mark : Nat) (edges : List Path) : List Arm :=
  edges.zipIdx.map fun (x,k) => arm decls mark x k

def disj : List Term → Term
  | [] => .truth false
  | [x] => x
  | x :: y :: ys => .or x (disj (y :: ys))

def start (site : Nat) (h : Path) (ds : Binders) (as : List Arm) (u : Supply) : Cursor :=
  let facts := h.facts ++ [disj (as.map Arm.test)] ++ as.flatMap Arm.guarded
  let d : String × Carrier := ("ex" ++ toString site,.int)
  ⟨{ decls := ds ++ [d], facts }, { u with allocated := d :: u.allocated }⟩

def read (i : Nat) (a : Arm) := (a.vars i).getD (.int 0)

def equations (as : List Arm) (i : Nat) (v : Term) :=
  as.map fun a => Term.imp a.test (.eq v (read i a))

def step (f : Proc) (as : List Arm) (t : Cursor) (i : Nat) : Option Cursor := do
  if as.all (fun a => (a.vars i).isSome) then
    let v := ((as.head?).map (read i)).getD (.int 0)
    if as.all (fun a => decide (read i a = v)) then
      let vars := fun j => if j = i then some v else t.path.vars j
      return { t with path := {t.path with vars} }
    let (u,w,_) ← alloc t f i
    return u.learn (equations as i w)
  return t

def combine (f : Proc) (site : Nat) (h : Path) (edges : List Path) (u : Supply) : Option Cursor :=
  let ds := union h edges u
  let as := arms ds h.facts.length edges
  if edges.all (fun x => check x.decls ds) then
    (List.range f.locals.length).foldlM (step f as) (start site h ds as u)
  else none

end Exit

def exitJoin (f : Proc) (site : Nat) (head off : Path) (breaks : List Path)
    (u : Supply) : Option Cursor :=
  match breaks with
  | [] => some ⟨off,u⟩
  | _ :: _ => Exit.combine f site head (off :: breaks) u

namespace Exit

variable {xs ys : Binders} {ρ σ : Env} {n k : Nat} {s : State}

private theorem idx_lookup {d : String × Carrier} (h : d ∈ xs) :
    xs[xs.idxOf d]? = some d := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases eq : x = d
    · subst x; simp
    · simp [List.idxOf_cons,cond_eq_ite,eq,ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq))]

private theorem idx_unique {i : Nat} {d : String × Carrier}
    (uniq : xs.Nodup) (h : xs[i]? = some d) : xs.idxOf d = i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp uniq
    cases i with
    | zero => simp at h; subst x; simp
    | succ i =>
      simp at h
      have ne : x ≠ d := fun eq => fresh (eq.symm ▸ List.mem_of_getElem? h)
      simp [List.idxOf_cons,cond_eq_ite,ne,ih uniq h]

private theorem fit_iff :
    FitsAt ρ n xs ↔ ∀ i name, xs[i]? = some (name,.bool) → ρ (n+i) = 0 ∨ ρ (n+i) = 1 := by
  induction xs generalizing n with
  | nil => simp [FitsAt]
  | cons x xs ih =>
    have split (P : Nat → Prop) : (∀ i, P i) ↔ P 0 ∧ ∀ i, P (i+1) :=
      ⟨fun h => ⟨h 0,fun i => h (i+1)⟩,fun h i => by cases i; exact h.1; exact h.2 _⟩
    rw [split]
    have aux : FitsAt ρ (n+1) xs ↔ ∀ i name, xs[i]? = some (name,.bool) →
        ρ (n+(i+1)) = 0 ∨ ρ (n+(i+1)) = 1 := by
      rw [ih]
      apply forall_congr'
      intro i
      rw [show n+(i+1) = n+1+i by omega]
    rcases x with ⟨name,_|_⟩ <;> simp [FitsAt,aux]

private def transport (xs ys : Binders) (ρ : Env) (k : Nat) : Env := fun i =>
  match ys[i]? with
  | none => k
  | some d => if d ∈ xs then ρ (xs.idxOf d) else 0

private theorem fit_transport (ok : Fits xs ρ) :
    Fits ys (transport xs ys ρ k) := by
  apply fit_iff.mpr
  intro i name atI
  simp only [Nat.zero_add,transport,atI]
  split
  · rename_i mem
    simpa using fit_iff.mp ok _ _ (idx_lookup mem)
  · exact .inl rfl

private theorem map_index {i : Nat} (checked : check xs ys) (hi : i < xs.length) :
    index xs ys i < ys.length ∧ transport xs ys ρ k (index xs ys i) = ρ i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at checked
  have old := List.getElem_mem hi
  have mapped := checked.2 _ old
  simp only [index,List.getElem?_eq_getElem hi,Option.getD_some]
  exact ⟨List.idxOf_lt_length_iff.mpr mapped,by
    simp [transport,idx_lookup mapped,old,idx_unique checked.1 (List.getElem?_eq_getElem hi)]⟩

private theorem relabel_ok {t : Term} (checked : check xs ys) (ok : Within xs.length t) :
    Within (ys.length+1) (relabel (index xs ys) t) ∧
      (relabel (index xs ys) t).val (transport xs ys ρ k) = t.val ρ := by
  induction t with
  | var i =>
    have h := map_index (ρ := ρ) (k := k) checked ok
    exact ⟨Nat.lt_succ_of_lt h.1,h.2⟩
  | _ =>
    simp only [Within] at ok
    simp only [relabel,Within,Term.val]
    grind

private theorem disj_ok {ts : List Term}
    (sc : ∀ t ∈ ts, Within n t) (on : ∃ t ∈ ts, t.holds ρ) :
    Within n (disj ts) ∧ (disj ts).holds ρ := by
  induction ts using disj.induct with
  | case1 => simp at on
  | case2 x => exact ⟨sc x (by simp),by simpa [disj] using on⟩
  | case3 x y ys ih =>
    have build : ∀ zs : List Term, (∀ t ∈ zs, Within n t) → Within n (disj zs) := by
      intro zs ready
      induction zs using disj.induct with
      | case1 => trivial
      | case2 x => exact ready x (by simp)
      | case3 x y zs ih =>
        exact ⟨ready x (by simp),ih (fun t m => ready t (.tail _ m))⟩
    refine ⟨build _ sc,?_⟩
    obtain ⟨t,m,good⟩ := on
    rcases List.mem_cons.mp m with rfl | tail
    · simp [disj,Term.holds,Term.val,show t.val ρ = 1 from good]
    · have ok := (ih (fun u m => sc u (.tail _ m)) ⟨t,tail,good⟩).2
      rw [disj]
      simp [Term.holds,Term.val,show (disj (y :: ys)).val ρ = 1 from ok]

/-- The scope argument applies even to unreachable exits. Use a conditional
realizability invariant so the same fold proves both scope and preservation. -/
private structure Incoming (as : List Arm) (live : Prop) (s : State) (ρ : Env) (n : Nat) : Prop where
  choice : ∃ a ∈ as, a.test.holds ρ
  tests : ∀ a ∈ as, Within n a.test
  vars : ∀ a ∈ as, ∀ i t, a.vars i = some t →
    Within n t ∧ (live → a.test.holds ρ → s i = some (t.val ρ))

variable {as : List Arm} {live : Prop} {site : Nat} {h x off : Path}
    {edges : List Path} {u : Supply} {f : Proc} {q : Cursor}

private theorem Incoming.grow (h : Incoming as live s ρ n) (le : n ≤ k)
    (same : ∀ i, i < n → ρ i = σ i) : Incoming as live s σ k := by
  have stable : ∀ a ∈ as, a.test.holds σ ↔ a.test.holds ρ := by
    intro a m
    simp only [Term.holds,(h.tests a m).stable same]
  obtain ⟨a,m,on⟩ := h.choice
  refine ⟨⟨a,m,(stable a m).mpr on⟩,fun b mb => (h.tests b mb).mono le,?_⟩
  intro b mb i t val
  obtain ⟨sc,proved⟩ := h.vars b mb i t val
  exact ⟨sc.mono le,fun reach test =>
    (proved reach ((stable b mb).mp test)).trans (congrArg some (sc.stable same))⟩

private theorem start_ok {ds : Binders} (site : Nat) (u : Supply) (ps : Scoped h)
    (pre : h.decls <+: ds) (ready : ∀ y ∈ edges, h.decls <+: y.decls ∧ Scoped y)
    (checked : ∀ y ∈ edges, check y.decls ds)
    (prior : live → Holds h.facts ρ) (selected : x ∈ edges) (ok : live → Realizes x s ρ) :
    let as := arms ds h.facts.length edges
    let p := (start site h ds as u).path
    Scoped p ∧ ∃ σ, (live → Realizes p s σ) ∧ (∀ i, i < h.decls.length → ρ i = σ i) ∧
      Incoming as live s σ p.decls.length := by
  intro as p
  obtain ⟨k,taken⟩ := List.mem_iff_getElem?.mp selected
  let σ := transport x.decls ds ρ k
  have len : p.decls.length = ds.length+1 := by simp [p,start]
  have same : ∀ i, i < h.decls.length → ρ i = σ i := by
    intro i hi
    have orig := (ready x selected).1
    have old := List.getElem?_eq_getElem hi
    have atX : x.decls[i]? = some h.decls[i] := by
      obtain ⟨ys,eq⟩ := orig
      rw [← eq,List.getElem?_append_left hi,old]
    have atD : ds[i]? = some h.decls[i] := by
      obtain ⟨ys,eq⟩ := pre
      rw [← eq,List.getElem?_append_left hi,old]
    have uniq := checked x selected
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at uniq
    simp [σ,transport,atD,List.mem_of_getElem? atX,idx_unique uniq.1 atX]
  have split : ∀ a ∈ as, ∃ y j, edges[j]? = some y ∧ a = arm ds h.facts.length y j := by
    intro a m
    obtain ⟨⟨y,j⟩,hit,rfl⟩ := List.mem_map.mp m
    exact ⟨y,j,List.mem_zipIdx_iff_getElem?.mp hit,rfl⟩
  have choose : ∀ y j, (arm ds h.facts.length y j).test.holds σ ↔ k = j := by
    intro y j
    simp [arm,Term.holds,Term.val,σ,transport]
    omega
  have takenArm : arm ds h.facts.length x k ∈ as :=
    List.mem_map.mpr ⟨(x,k),List.mem_zipIdx_iff_getElem?.mpr taken,rfl⟩
  have on := (choose x k).mpr rfl
  have scope : ∀ a ∈ as, Within p.decls.length a.test := by
    intro a m
    obtain ⟨y,j,_,rfl⟩ := split a m
    simp [len,arm,Within]
  have guard : ∀ a ∈ as, ∀ t ∈ a.guarded,
      Within p.decls.length t ∧ (live → t.holds σ) := by
    intro a m t mem
    obtain ⟨y,j,atY,rfl⟩ := split a m
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp mem
    have here := List.mem_of_getElem? atY
    have belongs : v ∈ y.facts := List.mem_of_mem_drop vm
    have sv := (ready y here).2.1 v belongs
    refine ⟨⟨scope _ m,len.symm ▸ (relabel_ok (ρ := ρ) (k := k) (checked y here) sv).1⟩,?_⟩
    intro reach
    have imp : (arm ds h.facts.length y j).test.holds σ →
        (relabel (index y.decls ds) v).holds σ := by
      intro test
      have eq := (choose y j).mp test
      subst j
      have eq' := Option.some.inj (atY.symm.trans taken)
      subst y
      unfold Term.holds σ
      rw [(relabel_ok (checked x selected) sv).2]
      exact (ok reach).2.1 v belongs
    simp [arm,Term.holds,Term.val] at imp ⊢
    exact imp
  obtain ⟨outer,good⟩ := disj_ok (n := p.decls.length) (ts := as.map Arm.test)
    (by simpa using scope) ⟨_,List.mem_map_of_mem takenArm,on⟩
  have all : ∀ t ∈ p.facts, Within p.decls.length t ∧ (live → t.holds σ) := by
    intro t m
    simp only [p,start,List.mem_append,List.mem_singleton,List.mem_flatMap] at m
    rcases m with (old | rfl) | ⟨a,ma,mem⟩
    · have le := pre.length_le
      refine ⟨(ps.1 t old).mono (by omega),?_⟩
      intro reach
      unfold Term.holds
      rw [← (ps.1 t old).stable same]
      exact prior reach t old
    · exact ⟨outer,fun _ => good⟩
    · exact guard a ma _ mem
  refine ⟨⟨fun t m => (all t m).1,by simp [p,start]⟩,σ,
    fun reach => ⟨(fit_transport (ys := ds) (k := k) (ok reach).1).appendInt _,
      fun t m => (all t m).2 reach,by simp [p,start]⟩,same,⟨_,takenArm,on⟩,scope,?_⟩
  intro a ma i t val
  obtain ⟨y,j,atY,rfl⟩ := split a ma
  obtain ⟨v,vm,rfl⟩ := Option.map_eq_some_iff.mp val
  have here := List.mem_of_getElem? atY
  have sv := (ready y here).2.2 i v vm
  refine ⟨len.symm ▸ (relabel_ok (ρ := ρ) (k := k) (checked y here) sv).1,?_⟩
  intro reach test
  have eq := (choose y j).mp test
  subst j
  have eq' := Option.some.inj (atY.symm.trans taken)
  subst y
  unfold σ
  rw [(relabel_ok (checked x selected) sv).2]
  exact (ok reach).2.2 i v vm

private def Sound (p q : Path) (live : Prop) (s : State) (ρ : Env) : Prop :=
  p.decls <+: q.decls ∧ Scoped q ∧
    ∃ σ, (live → Realizes q s σ) ∧ (∀ i, i < p.decls.length → ρ i = σ i)

private def bind (p : Path) (i : Nat) (v : Term) : Path :=
  { p with vars := fun j => if j = i then some v else p.vars j }

private theorem bind_ok {p : Path} {i : Nat} {v : Term}
    (sc : Scoped p) (ok : live → Realizes p s ρ) (sv : Within p.decls.length v)
    (val : live → s i = some (v.val ρ)) :
    Scoped (bind p i v) ∧ (live → Realizes (bind p i v) s ρ) := by
  refine ⟨⟨sc.1,?_⟩,fun reach => ⟨(ok reach).1,(ok reach).2.1,?_⟩⟩
  · intro j t m
    change Within p.decls.length t
    by_cases eq : j = i
    · simp [bind,eq] at m
      exact m ▸ sv
    · exact sc.2 j t (by simpa [bind,eq] using m)
  · intro j t m
    by_cases eq : j = i
    · simp [bind,eq] at m
      rw [eq,← m]
      exact val reach
    · exact (ok reach).2.2 j t (by simpa [bind,eq] using m)

private theorem Incoming.reads {i : Nat} (h : Incoming as live s ρ n)
    (init : as.all (fun a => (a.vars i).isSome)) (a : Arm) (m : a ∈ as) :
    Within n (read i a) ∧ (live → a.test.holds ρ → s i = some ((read i a).val ρ)) := by
  obtain ⟨t,atI⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp init a m)
  simpa [read,atI] using h.vars a m i t atI

private def fresh (p : Path) (name : String) (b : Bool) : Path :=
  {p with decls := p.decls ++ [(name, if b then .bool else .int)]}

private theorem phi_ok {p : Path} {i : Nat} {b : Bool} {x : Int}
    (name : String) (sc : Scoped p) (ok : live → Realizes p s ρ)
    (incoming : Incoming as live s ρ p.decls.length)
    (init : as.all (fun a => (a.vars i).isSome))
    (slot : live → s i = some x) (ty : live → fits b x) :
    let v := Term.var p.decls.length
    let q := bind (fresh p name b) i v
    Sound p {q with facts := p.facts ++ equations as i v} live s ρ := by
  intro v q
  let σ : Env := fun i => if i = p.decls.length then x else ρ i
  have atNew : σ p.decls.length = x := if_pos rfl
  have same : ∀ j, j < p.decls.length → ρ j = σ j := fun j hj => (if_neg (by omega)).symm
  have le : p.decls.length ≤ (fresh p name b).decls.length := by simp [fresh]
  have mem : Within (fresh p name b).decls.length v := by simp [fresh,Within,v]
  have val : live → s i = some (v.val σ) := fun r => (slot r).trans (congrArg some atNew.symm)
  have scope : Scoped (fresh p name b) :=
    ⟨fun t m => (sc.1 t m).mono le,fun j t m => (sc.2 j t m).mono le⟩
  have real : live → Realizes (fresh p name b) s σ := by
    intro reach
    have keep := (ok reach).stable sc same
    refine ⟨FitsAt.append keep.1 ?_,keep.2⟩
    cases b
    · trivial
    · exact ⟨by rw [Nat.zero_add,atNew]; exact ty reach,trivial⟩
  obtain ⟨qs,qr⟩ := bind_ok scope real mem val
  have grown := incoming.grow le same
  refine ⟨List.prefix_append _ _,⟨?_,qs.2⟩,σ,
    fun reach => ⟨(qr reach).1,?_,(qr reach).2.2⟩,same⟩
  · intro t m
    rcases List.mem_append.mp m with old | eq
    · exact qs.1 t old
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp eq
    exact ⟨grown.tests a ma,mem,(grown.reads init a ma).1⟩
  · intro t m
    rcases List.mem_append.mp m with old | eq
    · exact (qr reach).2.1 t old
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp eq
    have imp : a.test.holds σ → v.val σ = (read i a).val σ :=
      fun on => Option.some.inj ((val reach).symm.trans ((grown.reads init a ma).2 reach on))
    simp [Term.holds,Term.val] at imp ⊢
    exact imp

private theorem step_sound {t : Cursor} {i : Nat}
    (frame : live → Typed f s) (sc : Scoped t.path) (ok : live → Realizes t.path s ρ)
    (incoming : Incoming as live s ρ t.path.decls.length)
    (done : step f as t i = some q) : Sound t.path q.path live s ρ := by
  by_cases init : as.all (fun a => (a.vars i).isSome)
  · obtain ⟨a,m,on⟩ := incoming.choice
    obtain ⟨within,slot⟩ := incoming.reads init a m
    let v := (as.head?.map (read i)).getD (.int 0)
    by_cases agree : as.all (fun a => decide (read i a = v))
    · unfold v at agree
      simp [step,init,agree] at done
      subst q
      have eq := of_decide_eq_true (List.all_eq_true.mp agree a m)
      rw [eq] at within slot
      obtain ⟨scope,real⟩ := bind_ok sc ok within (fun r => slot r on)
      exact ⟨List.prefix_refl _,scope,ρ,real,fun _ _ => rfl⟩
    · unfold v at agree
      cases dst : f.locals[i]? with
      | none => simp [step,init,agree,alloc,dst] at done
      | some d =>
        simp [step,init,agree,alloc,dst] at done
        subst q
        refine phi_ok (spelling (t.supply.version i) d.origin) sc ok incoming init
          (fun r => slot r on) ?_
        intro reach
        obtain ⟨b,kindI,ty⟩ := frame reach _ _ (slot reach on)
        simp [kind,dst] at kindI
        subst b
        exact ty
  · simp [step,init] at done
    subst q
    exact ⟨List.prefix_refl _,sc,ρ,ok,fun _ _ => rfl⟩

private theorem fold_sound {t : Cursor} {indices : List Nat}
    (frame : live → Typed f s) (sc : Scoped t.path) (ok : live → Realizes t.path s ρ)
    (incoming : Incoming as live s ρ t.path.decls.length)
    (done : indices.foldlM (step f as) t = some q) : Sound t.path q.path live s ρ := by
  induction indices generalizing t ρ with
  | nil =>
    simp at done
    subst q
    exact ⟨List.prefix_refl _,sc,ρ,ok,fun _ _ => rfl⟩
  | cons i rest ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨w,first,later⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨le,sc',σ,ok',same⟩ := step_sound frame sc ok incoming first
    obtain ⟨more,scope,τ,real,agree⟩ := ih sc' ok' (incoming.grow le.length_le same) later
    exact ⟨le.trans more,scope,τ,real,
      fun j hj => (same j hj).trans (agree j (Nat.lt_of_lt_of_le hj le.length_le))⟩

private theorem step_raised {t : Cursor} {i : Nat} (done : step f as t i = some q) :
    q.supply.raised = t.supply.raised := by
  unfold step at done
  split at done
  · dsimp only at done
    split at done
    · exact (Option.some.inj done) ▸ rfl
    · cases dst : f.locals[i]? with
      | none => simp [alloc,dst] at done
      | some d =>
        simp [alloc,dst] at done
        subst q
        rfl
  · exact (Option.some.inj done) ▸ rfl

private theorem fold_raised {t : Cursor} {indices : List Nat}
    (done : indices.foldlM (step f as) t = some q) : q.supply.raised = t.supply.raised := by
  induction indices generalizing t with
  | nil =>
    simp at done
    subst q
    rfl
  | cons i rest ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨w,first,later⟩ := Option.bind_eq_some_iff.mp done
    exact (ih later).trans (step_raised first)

private theorem combine_ok (done : combine f site h edges u = some q)
    (ps : Scoped h) (ready : ∀ y ∈ edges, h.decls <+: y.decls ∧ Scoped y)
    (prior : live → Holds h.facts ρ) (frame : live → Typed f s)
    (selected : x ∈ edges) (ok : live → Realizes x s ρ) :
    Sound h q.path live s ρ := by
  unfold combine at done
  dsimp only at done
  split at done
  · rename_i check
    have pre : h.decls <+: union h edges u := List.prefix_append _ _
    obtain ⟨scope,σ,real,same,incoming⟩ :=
      start_ok site u ps pre ready (List.all_eq_true.mp check) prior selected ok
    obtain ⟨le,sc,τ,out,preserved⟩ := fold_sound frame scope real incoming done
    have old := pre.trans (List.prefix_append _ [("ex" ++ toString site,Carrier.int)])
    exact ⟨old.trans le,sc,τ,out,
      fun j hj => (same j hj).trans (preserved j (Nat.lt_of_lt_of_le hj old.length_le))⟩
  · contradiction

end Exit

variable {f : Proc} {site : Nat} {h off x : Path} {bs : List Path} {u : Supply}
    {q : Cursor} {s : State} {ρ : Env}

theorem exit_raised (done : exitJoin f site h off bs u = some q) :
    q.supply.raised = u.raised := by
  cases bs with
  | nil =>
    simp [exitJoin] at done
    subst q
    rfl
  | cons b tail =>
    simp only [exitJoin,Exit.combine] at done
    split at done
    · exact Exit.fold_raised done
    · contradiction

theorem exit_scope (done : exitJoin f site h off bs u = some q) (ps : Scoped h)
    (ready : ∀ x ∈ off :: bs, h.decls <+: x.decls ∧ Scoped x) :
    h.decls <+: q.path.decls ∧ Scoped q.path := by
  cases bs with
  | nil =>
    simp [exitJoin] at done
    subst q
    exact ready off (by simp)
  | cons b tail =>
    simp only [exitJoin] at done
    obtain ⟨pre,scope,_⟩ := Exit.combine_ok (live := False) (ρ := fun _ => 0) (s := fun _ => none)
      done ps ready False.elim False.elim (List.mem_cons_self (a := off)) False.elim
    exact ⟨pre,scope⟩

/-- Any reached edge has an extension that realizes the emitted join.
Registers defined on only some edges disappear. Every older value in the
loop-head declaration prefix survives, including values in the invariant. -/
theorem exit_sound (done : exitJoin f site h off bs u = some q) (ps : Scoped h)
    (ready : ∀ x ∈ off :: bs, h.decls <+: x.decls ∧ Scoped x)
    (prior : Holds h.facts ρ) (frame : Typed f s)
    (selected : x ∈ off :: bs) (live : Realizes x s ρ) :
    ∃ σ, Realizes q.path s σ ∧ ∀ i, i < h.decls.length → ρ i = σ i := by
  cases bs with
  | nil =>
    simp [exitJoin] at done
    subst q
    simp at selected
    subst x
    exact ⟨ρ,live,fun _ _ => rfl⟩
  | cons b tail =>
    simp only [exitJoin] at done
    obtain ⟨_,_,σ,real,same⟩ := Exit.combine_ok (live := True) done ps ready
      (fun _ => prior) (fun _ => frame) selected (fun _ => live)
    exact ⟨σ,real trivial,same⟩


/-- The first break uses the later allocation. Both breaks share a
Boolean declaration, then allocate different versions at the same local
offset. Only the second break is feasible. Neither a stale value nor a
selector pointing at the other break can satisfy the exit facts. -/
theorem exit_collision_control :
    let f : Proc := ⟨"exit",[⟨.temp 0,false⟩,⟨.temp 1,false⟩],0,[],[],.skip,none⟩
    let off : Path := ⟨fun _ => some (.int 0),[],[.truth false]⟩
    let left : Path := ⟨fun _ => some (.var 1),[("bit",.bool),("left",.int)],[.truth false]⟩
    let right : Path := ⟨fun i => if i = 0 then some (.var 1) else none,
      [("bit",.bool),("right",.int)],[.eq (.var 1) (.int 7)]⟩
    let u : Supply := {allocated := [("left",.int),("discarded",.int),("right",.int),("bit",.bool)]}
    ∃ q, exitJoin f 9 {} off [left,right] u = some q ∧
      q.path.decls = [("bit",.bool),("right",.int),("left",.int),("ex9",.int),("t0_0",.int)] ∧
      q.path.vars 0 = some (.var 4) ∧ q.path.vars 1 = none ∧
      Holds q.path.facts (fun i => if i = 3 then 2 else if i = 1 ∨ i = 4 then 7 else 0) ∧
      ∀ ρ, Holds q.path.facts ρ → ρ 3 = 2 ∧ ρ 4 = 7 := by
  intro f off left right u
  let q := (exitJoin f 9 {} off [left,right] u).getD {}
  let edge (i : Int) := Term.eq (.var 3) (.int i)
  have shape : q.path.facts = [
      .or (edge 0) (.or (edge 1) (edge 2)),
      .imp (edge 0) (.truth false),
      .imp (edge 1) (.truth false),
      .imp (edge 2) (.eq (.var 1) (.int 7)),
      .imp (edge 0) (.eq (.var 4) (.int 0)),
      .imp (edge 1) (.eq (.var 4) (.var 2)),
      .imp (edge 2) (.eq (.var 4) (.var 1))] := rfl
  refine ⟨q,rfl,by decide +kernel,rfl,rfl,?_⟩
  rw [shape]
  simp [Holds,edge,Term.holds,Term.val]
  omega

end Makoto.S1.Bridge.Extended
