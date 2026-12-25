import SemanticsFlagMachine
import Lean.Elab.Tactic.Basic
import Lean.Meta.Closure

/-! A second form of the block memory for evaluation by the kernel. The kernel
passes terms on without computing them, so a long run would carry every earlier
state inside the present one. The functions here pass on lists and numbers that
are already computed. `quick_is` states that nothing else differs. -/
namespace NiuePay.SemanticsFlagQuick
open SemanticsFlagMachine
open SemanticsMachine (Word Val Res need)
set_option autoImplicit false
noncomputable section

section
variable {α β : Type}

/-- `forceBy h xs k` is `k xs` with every element passed through `h`. -/
def forceBy (h : α → (α → β) → β) (xs : List α) (k : List α → β) : β :=
  List.rec (motive := fun _ => (List α → β) → β) (fun k => k [])
    (fun x _ ih k => h x fun x => ih fun xs => k (x::xs)) xs k

theorem forceBy_is {h : α → (α → β) → β} (same : ∀ x k, h x k = k x) (xs : List α) (k : List α → β) :
    forceBy h xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    change h x (fun x => forceBy h xs fun xs => k (x::xs)) = _
    rw [same,ih]

/-- The kernel writes the elements of this list as numerals. -/
def numerals : List Nat := List.range 300

/-- `k n`, with a numeral in place of a computation of `n`. -/
def numeral (n : Nat) (k : Nat → β) : β := match numerals[n]? with
  | some i => bif i.beq n then k i else k n
  | none => k n

theorem numeral_is (n : Nat) (k : Nat → β) : numeral n k = k n := by
  unfold numeral
  split
  · rename_i i _
    cases h : i.beq n
    · rfl
    · rw [Nat.eq_of_beq_eq_true h]; rfl
  · rfl

def neatField (f : Field) (k : Field → β) : β := match f with
  | ⟨o,kind,v⟩ => numeral o fun o => k ⟨o,kind,v⟩

theorem neatField_is (f : Field) (k : Field → β) : neatField f k = k f := numeral_is ..

def neat (b : Area) (k : Area → β) : β := match b with
  | ⟨n,a,fs,kept⟩ => forceBy neatField fs fun fs => k ⟨n,a,fs,kept⟩

theorem neat_is (b : Area) (k : Area → β) : neat b k = k b := forceBy_is neatField_is ..

/-- The fields of a block that was not written keep their form. -/
def neatCell (b : Area) (k : Area → β) : β := match b with
  | ⟨n,a,fs,true⟩ => numeral n fun n => numeral a fun a => k ⟨n,a,fs,true⟩
  | ⟨n,a,fs,false⟩ => numeral n fun n => numeral a fun a => forceBy neatField fs fun fs => k ⟨n,a,fs,false⟩

theorem neatCell_is (b : Area) (k : Area → β) : neatCell b k = k b := by
  obtain ⟨n,a,fs,kept⟩ := b
  cases kept
  · exact (numeral_is ..).trans ((numeral_is ..).trans (forceBy_is neatField_is ..))
  · exact (numeral_is ..).trans (numeral_is ..)

def neatSome (b : Option Area) (k : Option Area → β) : β := match b with
  | none => k none
  | some b => neatCell b fun b => k (some b)

theorem neatSome_is (b : Option Area) (k : Option Area → β) : neatSome b k = k b := by
  cases b
  · rfl
  · exact neatCell_is _ fun b => k (some b)

/-- An object keeps its size, which a statement may leave open. -/
def neatObject (b : Option Area) (k : Option Area → β) : β := match b with
  | none => k none
  | some ⟨n,a,fs,true⟩ => k (some ⟨n,a,fs,true⟩)
  | some ⟨n,a,fs,false⟩ => forceBy neatField fs fun fs => k (some ⟨n,a,fs,false⟩)

theorem neatObject_is (b : Option Area) (k : Option Area → β) : neatObject b k = k b := by
  rcases b with _ | ⟨n,a,fs,kept⟩
  · rfl
  · cases kept
    · exact forceBy_is neatField_is fs fun fs => k (some ⟨n,a,fs,false⟩)
    · rfl

/-- `k (xs.set i x)` when the elements of `xs` are already computed. -/
def swap (x : α) (xs : List α) (i : Nat) (k : List α → β) : β :=
  List.rec (motive := fun _ => Nat → (List α → β) → β) (fun _ k => k [])
    (fun y ys ih i k => Nat.rec (k (x::ys)) (fun i _ => ih i fun ys => k (y::ys)) i) xs i k

theorem swap_is (x : α) (xs : List α) (i : Nat) (k : List α → β) : swap x xs i k = k (xs.set i x) := by
  induction xs generalizing i k with
  | nil => rfl
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i fun ys => k (y::ys)

/-- `xs[i]?` in fewer steps. -/
def pick (xs : List α) (i : Nat) : Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun x _ ih i => Nat.rec (some x) (fun i _ => ih i) i) xs i

theorem pick_is (xs : List α) (i : Nat) : pick xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (List.getElem?_cons_succ ..).symm

/-- `k (xs ++ [x]) (n + xs.length)`, where `ls` lists the numerals from `n`. -/
def walk (x : α) (xs : List α) (ls : List Nat) (n : Nat) (k : List α → Nat → β) : β :=
  List.rec (motive := fun _ => List Nat → Nat → (List α → Nat → β) → β)
    (fun ls n k => match ls with
      | [] => k [x] n
      | l::_ => bif l.beq n then k [x] l else k [x] n)
    (fun y _ ih ls n k => List.rec (ih [] (n+1) fun ys => k (y::ys))
      (fun _ ls _ => ih ls (n+1) fun ys => k (y::ys)) ls) xs ls n k

theorem walk_is (x : α) (xs : List α) (ls : List Nat) (n : Nat) (k : List α → Nat → β) :
    walk x xs ls n k = k (xs ++ [x]) (n + xs.length) := by
  induction xs generalizing ls n k with
  | nil =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      change (bif l.beq n then k [x] l else k [x] n) = k [x] n
      cases h : l.beq n
      · rfl
      · rw [Nat.eq_of_beq_eq_true h]; rfl
  | cons y ys ih =>
    have := fun ls => ih ls (n+1) fun ys => k (y::ys)
    rw [show n + 1 + ys.length = n + (y::ys).length by simp only [List.length_cons]; omega] at this
    cases ls <;> exact this _

/-- The length of a list as a numeral. -/
def size (xs : List α) (ls : List Nat) (n : Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat → Nat)
    (fun ls n => match ls with
      | [] => n
      | l::_ => bif l.beq n then l else n)
    (fun _ _ ih ls n => List.rec (ih [] (n+1)) (fun _ ls _ => ih ls (n+1)) ls) xs ls n

theorem size_is (xs : List α) (ls : List Nat) (n : Nat) : size xs ls n = n + xs.length := by
  induction xs generalizing ls n with
  | nil =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      change (bif l.beq n then l else n) = n
      cases h : l.beq n
      · rfl
      · exact Nat.eq_of_beq_eq_true h
  | cons y ys ih =>
    have := fun ls => ih ls (n+1)
    rw [show n + 1 + ys.length = n + (y::ys).length by simp only [List.length_cons]; omega] at this
    cases ls <;> exact this _

/-- Keep `n` slots and clear the others. -/
def clear (xs : List (Option α)) (n : Nat) (k : List (Option α) → β) : β :=
  List.rec (motive := fun _ => Nat → (List (Option α) → β) → β) (fun _ k => k [])
    (fun x _ ih n k => Nat.rec (ih 0 fun xs => k (none::xs)) (fun n _ => ih n fun xs => k (x::xs)) n) xs n k

theorem clear_is (xs : List (Option α)) (n : Nat) (k : List (Option α) → β) :
    clear xs n k = k (xs.take n ++ List.replicate (xs.length - n) none) := by
  induction xs generalizing n k with
  | nil => change k [] = _; simp
  | cons x xs ih =>
    cases n with
    | zero => exact (ih 0 fun xs => k (none::xs)).trans (by simp [List.replicate_succ])
    | succ n => exact (ih n fun xs => k (x::xs)).trans (by simp)

def put (s : Blocks) (b : Area) (p : Place) (k : Blocks → β) : β := neat b fun b => match s with
  | ⟨g,sl,ob⟩ => match p with
    | .glob i => swap b g i fun g => k ⟨g,sl,ob⟩
    | .slot i => swap (some b) sl i fun sl => k ⟨g,sl,ob⟩
    | .obj i => swap (some b) ob i fun ob => k ⟨g,sl,ob⟩

theorem put_is (s : Blocks) (b : Area) (p : Place) (k : Blocks → β) : put s b p k = k (s.put b p) := by
  unfold put
  rw [neat_is]
  cases p <;> exact swap_is ..

/-- The objects with the changes of the last library call. -/
def objects (s : Blocks) (k : Blocks → β) : β := match s with
  | ⟨g,sl,ob⟩ => forceBy neatObject ob fun ob => k ⟨g,sl,ob⟩

theorem objects_is (s : Blocks) (k : Blocks → β) : objects s k = k s := forceBy_is neatObject_is ..

def cells (s : Blocks) (k : Blocks → β) : β := match s with
  | ⟨g,sl,ob⟩ => forceBy neatCell g fun g => k ⟨g,sl,ob⟩

theorem cells_is (s : Blocks) (k : Blocks → β) : cells s k = k s := forceBy_is neatCell_is ..

/-- The objects keep their form, because a statement may leave them open. -/
def tidy (s : Blocks) (k : Blocks → β) : β := match s with
  | ⟨g,sl,ob⟩ => forceBy neatCell g fun g => forceBy neatSome sl fun sl => k ⟨g,sl,ob⟩

theorem tidy_is (s : Blocks) (k : Blocks → β) : tidy s k = k s :=
  (forceBy_is neatCell_is ..).trans (forceBy_is neatSome_is ..)
end

/-! ### The memory -/

def find (s : Blocks) : Place → Option Area
  | .glob i => pick s.glob i
  | .slot i => (pick s.slots i).join
  | .obj i => (pick s.objs i).join

theorem find_is : find = Blocks.at := by
  funext s p
  cases p
  · exact pick_is ..
  · exact congrArg Option.join (pick_is ..)
  · exact congrArg Option.join (pick_is ..)

def get (s : Blocks) (k : Kind) (r : Ref) : Res Datum :=
  match find s r.loc with
  | none => .error .undefined
  | some b =>
    match b.find r.off with
    | none => .error .undefined
    | some f => bif decide (f.kind = k) && b.even r k.align then .ok f.value else .error .undefined

theorem get_is : get = Blocks.get := by
  funext s k r
  unfold get Blocks.get
  rw [find_is]
  cases s.at r.loc <;> rfl

def set (s : Blocks) (k : Kind) (d : Datum) (r : Ref) : Res Blocks :=
  match find s r.loc with
  | none => .error .undefined
  | some b =>
    bif b.even r k.align && decide (r.off + k.size ≤ b.size) then
      put s (b.lay r.off k.size [⟨r.off,k,d⟩]) r.loc .ok
    else .error .undefined

theorem set_is : set = Blocks.set := by
  funext s k d r
  unfold set Blocks.set
  simp only [put_is,find_is]
  cases s.at r.loc <;> rfl

def lay (s : Blocks) (align : Nat) (p : Piece) (r : Ref) : Res Blocks :=
  match find s r.loc with
  | none => .error .undefined
  | some b =>
    bif b.even r align && decide (r.off + p.size ≤ b.size) then
      put s (b.lay r.off p.size (p.fields.map fun f => {f with off := r.off + f.off})) r.loc .ok
    else .error .undefined

theorem lay_is : lay = Blocks.lay := by
  funext s a p r
  unfold lay Blocks.lay
  simp only [put_is,find_is]
  cases s.at r.loc <;> rfl

/-- A new slot. -/
def push (limit : Nat) (s : Blocks) (b : Area) : Res (Ref × Blocks) := match s with
  | ⟨g,sl,ob⟩ => walk (some b) sl numerals 0 fun sl n =>
    if n < limit then .ok (⟨.slot n,0⟩,⟨g,sl,ob⟩) else .error .exhausted

theorem push_is (limit : Nat) (s : Blocks) (b : Area) :
    push limit s b = if s.slots.length < limit then
      .ok (⟨.slot s.slots.length,0⟩,{s with slots := s.slots ++ [some b]}) else .error .exhausted := by
  obtain ⟨g,sl,ob⟩ := s
  refine (walk_is ..).trans ?_
  rw [Nat.zero_add]

def place (limit n a : Nat) (s : Blocks) : Res (Ref × Blocks) :=
  bif decide (n ≤ Blocks.slotLimit) && (a == 8 || a == 16) then push limit s ⟨n,a,[],false⟩ else .error .exhausted

theorem place_is (limit n a : Nat) (s : Blocks) : place limit n a s =
    bif decide (s.slots.length < limit) && decide (n ≤ Blocks.slotLimit) && (a == 8 || a == 16) then
      .ok (⟨.slot s.slots.length,0⟩,{s with slots := s.slots ++ [some ⟨n,a,[],false⟩]})
    else .error .exhausted := by
  unfold place
  rw [push_is]
  by_cases h : s.slots.length < limit
  · rw [if_pos h,decide_eq_true h,Bool.true_and]
  · rw [if_neg h,decide_eq_false h,Bool.false_and,Bool.false_and]
    cases decide (n ≤ Blocks.slotLimit) && (a == 8 || a == 16) <;> rfl

/-- What a library call changes: one cell, nothing or the objects. -/
def after (name : String) : Res (Option (Val Ref) × Blocks) → Res (Option (Val Ref) × Blocks)
  | .error e => .error e
  | .ok (v,s) =>
    bif name == "__gmpz_set_ui" || name == "__gmpz_set_si" then cells s fun s => .ok (v,s)
    else bif name == "__gmpz_get_ui" then .ok (v,s)
    else objects s fun s => .ok (v,s)

theorem after_is (name : String) (r : Res (Option (Val Ref) × Blocks)) : after name r = r := by
  unfold after
  cases r with
  | error => rfl
  | ok r =>
    simp only [cells_is,objects_is]
    cases name == "__gmpz_set_ui" || name == "__gmpz_set_si" <;> cases name == "__gmpz_get_ui" <;> rfl

def quick (limit cap : Nat) (known : Bool) : Model Blocks Ref Piece :=
  {blocks limit cap known with
    alloc := fun t s => push limit s ⟨t.size,t.size,[],false⟩
    load := fun t r s => do
      match ← get s (.int t) r with
      | .word v => .ok v
      | _ => .error .undefined
    store := fun t r v s => set s (.int t) (.word (t.norm v)) r
    mark := fun s => size s.slots numerals 0
    release := fun n s => match s with
      | ⟨g,sl,ob⟩ => clear sl n fun sl => ⟨g,sl,ob⟩
    room := fun n a s => place limit n a s
    aligned := fun n r s =>
      match find s r.loc with
      | some b => bif b.even r n then .ok () else .error .undefined
      | none => .error .undefined
    loadp := fun r s => do
      match ← get s .ptr r with
      | .ref q => .ok q
      | _ => .error .undefined
    storep := fun r q s =>
      match find s q.loc with
      | some b => bif q.off == 0 || decide (q.off ≤ b.size) then set s .ptr (.ref q) r else .error .undefined
      | none => .error .undefined
    give := fun n p r s => bif p.size == n then lay s 8 p r else .error .undefined
    shift := fun r w s =>
      match find s r.loc with
      | some b =>
        bif decide (w.toNat < 2^63) && decide (r.off + w.toNat ≤ b.size) then
          numeral (r.off + w.toNat) fun n => .ok ⟨r.loc,n⟩
        else .error .undefined
      | none => .error .undefined
    extern := fun name args s => after name (s.extern cap known name args)}

theorem quick_is : quick = blocks := by
  funext limit cap known
  unfold quick blocks
  simp only [place_is,push_is,find_is,get_is,set_is,lay_is,numeral_is,after_is,clear_is,size_is,Nat.zero_add]
  rfl

/-! ### The search for a label

The labels of a function ascend, so a search for a later label can begin after
the present block. -/

section
variable {σ P R : Type} (m : Model σ P R) (callee : Target σ P R)

/-- The labels ascend from `n` or a later number. -/
def climbs : Nat → List Part → Bool
  | _,[] => true
  | n,b::bs => n.ble b.label && climbs (b.label+1) bs

abbrev ascends (bs : List Part) : Bool := climbs 0 bs

theorem climbs_from {bs : List Part} {m n : Nat} (le : m ≤ n) (up : climbs n bs = true) :
    climbs m bs = true ∧ ∀ b ∈ bs, n ≤ b.label := by
  induction bs generalizing m n with
  | nil => exact ⟨rfl,fun _ h => absurd h List.not_mem_nil⟩
  | cons b bs ih =>
    simp only [climbs,Bool.and_eq_true,Nat.ble_eq] at up ⊢
    refine ⟨⟨Nat.le_trans le up.1,up.2⟩,fun c mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact up.1
    · have := (ih (Nat.le_refl _) up.2).2 c mem
      omega

/-- The block with label `l` and the blocks after it. -/
def seek (l : Nat) (bs : List Part) : Option (Part × List Part) :=
  List.rec none (fun b bs ih => bif b.label == l then some (b,bs) else ih) bs

def locate (f : Proc) (l : Nat) (bs : List Part) : Option (Part × List Part) := match seek l bs with
  | some r => some r
  | none => seek l f.parts

theorem seek_find (l : Nat) (bs : List Part) : (seek l bs).map (·.1) = bs.find? (fun b => b.label == l) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (bif b.label == l then some (b,bs) else seek l bs).map _ = _
    rw [List.find?_cons]
    cases b.label == l
    · exact ih
    · rfl

theorem seek_suffix {l : Nat} {bs : List Part} {r : Part × List Part} (h : seek l bs = some r) : r.2 <:+ bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    change (bif b.label == l then some (b,bs) else seek l bs) = _ at h
    cases e : b.label == l
    · rw [e] at h
      exact (ih h).trans (List.suffix_cons ..)
    · rw [e] at h
      cases h
      exact List.suffix_cons ..

theorem find_suffix {l : Nat} {bs cs : List Part} (up : ascends bs = true) (suffix : cs <:+ bs) {b : Part}
    (h : cs.find? (fun b => b.label == l) = some b) : bs.find? (fun b => b.label == l) = some b := by
  induction bs with
  | nil => rw [List.suffix_nil.mp suffix] at h; cases h
  | cons a bs ih =>
    rcases List.suffix_cons_iff.mp suffix with rfl | inner
    · exact h
    · simp only [climbs,Bool.and_eq_true] at up
      obtain ⟨rise,above⟩ := climbs_from (Nat.zero_le _) up.2
      have found := ih rise inner
      have less := above b (List.mem_of_find?_eq_some found)
      have label : b.label = l := eq_of_beq (List.find?_some (p := fun b : Part => b.label == l) h)
      rw [List.find?_cons,beq_false_of_ne (show a.label ≠ l by omega)]
      exact found

theorem locate_is {f : Proc} (up : ascends f.parts = true) (l : Nat) {bs : List Part} (suffix : bs <:+ f.parts) :
    (locate f l bs).map (·.1) = f.parts.find? (fun b => b.label == l) ∧ ∀ r, locate f l bs = some r → r.2 <:+ f.parts := by
  unfold locate
  cases h : seek l bs with
  | none => exact ⟨seek_find l f.parts,fun r hit => seek_suffix hit⟩
  | some r =>
    refine ⟨?_,fun q hit => ?_⟩
    · have := seek_find l bs
      rw [h] at this
      exact (find_suffix up suffix this.symm).symm
    · cases hit
      exact (seek_suffix h).trans suffix

def fly (f : Proc) : Nat → List Part → Nat → Regfile P R → σ → Res (Option (Val P) × σ)
  | 0,_,_,_,_ => .error .fuel
  | n+1,bs,l,e,s => match locate f l bs with
    | none => .error .undefined
    | some (b,bs) => along m callee b.code e s >>= fun r => match b.exit with
      | .base (.jump l) => fly f n bs l r.1 r.2
      | .base (.branch c x y) => do
        let v ← SemanticsMachine.integer m.toMemory r.1.vals c
        fly f n bs (if v = 0 then y else x) r.1 r.2
      | .base (.ret t x) => do
        let v ← SemanticsMachine.integer m.toMemory r.1.vals x
        .ok (some (.int (t.norm v)),r.2)
      | .base .abort => .error .aborted
      | .void => .ok (none,r.2)
      | .retp x => do
        let p ← SemanticsMachine.pointer m.toMemory r.1.vals x
        .ok (some (.ptr p),r.2)

theorem fly_is {f : Proc} (up : ascends f.parts = true) (n : Nat) {bs : List Part} (suffix : bs <:+ f.parts) (l : Nat)
    (e : Regfile P R) (s : σ) : fly m callee f n bs l e s = travel m callee f n l e s := by
  induction n generalizing bs l e s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨same,after⟩ := locate_is up l suffix
    simp only [fly,travel]
    rw [← same]
    cases hit : locate f l bs with
    | none => rfl
    | some r =>
      obtain ⟨b,bs'⟩ := r
      have next := fun l e s => ih (after _ hit) l e s
      simp only [next]
      rfl

def perform (p : List Proc) (steps : Nat) : Nat → Target σ P R
  | 0,_,_,_ => .error .fuel
  | n+1,name,xs,s => match p.find? (fun f => f.name == name) with
    | none => m.extern name xs s
    | some f =>
      if f.params = xs.length then do
        let b ← need f.parts.head?
        let (v,t) ← fly m (perform p steps n) f steps f.parts b.label (entry xs) s
        .ok (v,m.release (m.mark s) t)
      else .error .undefined

theorem perform_is {p : List Proc} (up : p.all (fun f => ascends f.parts) = true) (steps n : Nat) :
    perform m p steps n = execute m p steps n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext name xs s
    simp only [perform,execute,ih]
    cases h : p.find? (fun f => f.name == name) with
    | none => rfl
    | some f =>
      have mine := List.all_eq_true.mp up f (List.mem_of_find?_eq_some h)
      simp only [fly_is m _ mine _ (List.suffix_refl _)]
end

/-! ### Cases

A list of runs is split into its elements, and every evaluation is a theorem of
its own. The kernel then drops the terms of one run before the next. -/

section
variable {β : Type}

theorem two {F G : Nat → β} (h0 : F 0 = G 0) (h1 : F 1 = G 1) : (List.range 2).map F = (List.range 2).map G := by
  change [F 0,F 1] = [G 0,G 1]
  rw [h0,h1]

theorem four {F G : Nat → β} (h0 : F 0 = G 0) (h1 : F 1 = G 1) (h2 : F 2 = G 2) (h3 : F 3 = G 3) :
    (List.range 4).map F = (List.range 4).map G := by
  change [F 0,F 1,F 2,F 3] = [G 0,G 1,G 2,G 3]
  rw [h0,h1,h2,h3]

theorem five {F G : Nat → β} (h0 : F 0 = G 0) (h1 : F 1 = G 1) (h2 : F 2 = G 2) (h3 : F 3 = G 3) (h4 : F 4 = G 4) :
    (List.range 5).map F = (List.range 5).map G := by
  change [F 0,F 1,F 2,F 3,F 4] = [G 0,G 1,G 2,G 3,G 4]
  rw [h0,h1,h2,h3,h4]

theorem both {F G : Bool → β} (h0 : F false = G false) (h1 : F true = G true) :
    [false,true].map F = [false,true].map G := by
  change [F false,F true] = [G false,G true]
  rw [h0,h1]
end

open Lean Meta Elab Tactic in
/-- `kernel_refl` as a separate theorem. -/
elab "kernel_theorem" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    let some (_,lhs,_) := type.eq? | throwError "expected equality"
    goal.assign (← mkAuxTheorem type (← mkEqRefl lhs))
  replaceMainGoal []

/-! ### Comparison of results

When two values of a structure type differ, the kernel compares every part again
through the eta rule. A result has structures inside structures, so a refusal
could take hours. The types below have two constructors each. The eta rule does
not apply to them, and the first difference ends the comparison. `left` and
`right` are the same function under two names, because the kernel compares the
arguments of equal functions before it computes them. -/

abbrev Reply := Res (Option (Val Ref) × Blocks)

inductive FieldCode | none | some (off : Nat) (kind : Kind) (value : Datum)
inductive AreaCode | none | some (size align : Nat) (fields : List FieldCode) (kept : Bool)
inductive ReplyCode | error (e : SemanticsMachine.Stop) | ok (v : Option (Val Ref)) (glob slots objs : List AreaCode)

def codeField (f : Field) : FieldCode := Field.rec (fun o kind v => .some o kind v) f
def codeArea (b : Area) : AreaCode := Area.rec (fun n a fs kept => .some n a (fs.map codeField) kept) b
def codeSome (b : Option Area) : AreaCode := Option.rec .none codeArea b

def left (r : Reply) : ReplyCode := Except.rec .error (fun p => Prod.rec (fun v s =>
  Blocks.rec (fun g sl ob => .ok v (g.map codeArea) (sl.map codeSome) (ob.map codeSome)) s) p) r

def right (r : Reply) : ReplyCode := Except.rec .error (fun p => Prod.rec (fun v s =>
  Blocks.rec (fun g sl ob => .ok v (g.map codeArea) (sl.map codeSome) (ob.map codeSome)) s) p) r

def fieldOf : FieldCode → Field
  | .none => ⟨0,.ptr,.big 0⟩
  | .some o kind v => ⟨o,kind,v⟩

def areaOf : AreaCode → Area
  | .none => ⟨0,0,[],true⟩
  | .some n a fs kept => ⟨n,a,fs.map fieldOf,kept⟩

def someOf : AreaCode → Option Area
  | .none => .none
  | b => some (areaOf b)

def replyOf : ReplyCode → Reply
  | .error e => .error e
  | .ok v g sl ob => .ok (v,⟨g.map areaOf,sl.map someOf,ob.map someOf⟩)

theorem back {α β : Type} {f : α → β} {g : β → α} (h : ∀ x, g (f x) = x) (xs : List α) : (xs.map f).map g = xs := by
  rw [List.map_map,funext (f := g ∘ f) (g := id) h,List.map_id]

theorem area_back (b : Area) : areaOf (codeArea b) = b := by
  change Area.mk b.size b.align ((b.fields.map codeField).map fieldOf) b.kept = b
  rw [back fun _ => rfl]

theorem some_back (b : Option Area) : someOf (codeSome b) = b := by
  cases b with
  | none => rfl
  | some b => exact congrArg some (area_back b)

theorem left_back (r : Reply) : replyOf (left r) = r := by
  rcases r with e | ⟨v,s⟩
  · rfl
  · change Except.ok (v,(⟨(s.glob.map codeArea).map areaOf,(s.slots.map codeSome).map someOf,
      (s.objs.map codeSome).map someOf⟩ : Blocks)) = _
    rw [back area_back,back some_back,back some_back]

theorem right_back (r : Reply) : replyOf (right r) = r := left_back r

def each {α β : Type} (h : α → β) (xs : List α) : List β := List.rec [] (fun x _ ih => h x :: ih) xs

theorem each_is {α β : Type} (h : α → β) (xs : List α) : each h xs = xs.map h := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (h x :: ·) ih

theorem by0 {x y : Reply} (h : left x = right y) : x = y := by
  rw [← left_back x,h,right_back]

theorem by1 {xs ys : List Reply} (h : xs.map left = each right ys) : xs = ys := by
  rw [← back left_back xs,h,each_is,back right_back]
end

#print axioms forceBy_is
#print axioms numeral_is
#print axioms neatField_is
#print axioms neat_is
#print axioms neatCell_is
#print axioms neatSome_is
#print axioms neatObject_is
#print axioms swap_is
#print axioms pick_is
#print axioms walk_is
#print axioms size_is
#print axioms clear_is
#print axioms put_is
#print axioms objects_is
#print axioms cells_is
#print axioms tidy_is
#print axioms find_is
#print axioms get_is
#print axioms set_is
#print axioms lay_is
#print axioms push_is
#print axioms place_is
#print axioms after_is
#print axioms quick_is
#print axioms climbs_from
#print axioms seek_find
#print axioms seek_suffix
#print axioms find_suffix
#print axioms locate_is
#print axioms fly_is
#print axioms perform_is
#print axioms two
#print axioms four
#print axioms five
#print axioms both
#print axioms back
#print axioms area_back
#print axioms some_back
#print axioms left_back
#print axioms right_back
#print axioms each_is
#print axioms by0
#print axioms by1
end NiuePay.SemanticsFlagQuick
