import InnerChain
import InnerReplyRows
import InnerGuardedRows

/-! Replace a separate atCall hypothesis per selected site with an exact
lookup in one of the four checked families. -/
namespace NiuePay.InnerCoverage
open InnerJoin InnerChain InnerPaths OperandSites
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000
noncomputable section

def Covered (d : Decoder) (i : Nat) (s : Site) (code : Code) : Prop :=
  InnerPlain.good s ∨
  (∃ x ∈ InnerGuarded.inventory,
    x.decoder = d.name ∧ x.ordinal = i ∧ x.site = s ∧ x.code = code) ∨
  (∃ (b : List InnerBuiltin.Ticket) (x : InnerBuiltin.Ticket),
    InnerBuiltin.table[s.index.val]? = some b ∧ x ∈ b ∧
    x.decoder = d.name ∧ x.localIndex = i ∧ x.gated = s.gated ∧ x.code = code) ∨
  (∃ (b : List InnerReplies.Ticket) (x : InnerReplies.Ticket),
    InnerReplies.table[s.index.val]? = some b ∧ x ∈ b ∧
    x.decoder = d.name ∧ x.localIndex = i ∧ x.gated = s.gated ∧ x.code = code)

structure Location where
  decoder : String
  ordinal : Nat
  body : Code

def region (d : Decoder) (c : Code) : List Location :=
  (List.range d.count).map fun i => ⟨d.name,i,c⟩

def locations (ds : List Decoder) (cs : List Code) :=
  (ds.zip cs).flatMap fun x => region x.1 x.2

theorem locate (ds : List Decoder) (cs : List Code) (first : Nat)
    (ok : contiguous first ds = true) (j : Nat) (d : Decoder) (c : Code)
    (hd : ds[j]? = some d) (hc : cs[j]? = some c) (i : Fin d.count) :
    first ≤ d.offset ∧
      (locations ds cs)[d.offset+i.val-first]? = some ⟨d.name,i.val,c⟩ := by
  induction ds generalizing cs first j with
  | nil => simp at hd
  | cons x xs ih =>
    cases cs with
    | nil => simp at hc
    | cons y ys =>
      simp only [contiguous,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,good⟩ := ok
      change _ ∧ (region x y ++ locations xs ys)[_]? = _
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hd hc
        subst x y
        have bound := i.isLt
        refine ⟨Nat.le_refl _,?_⟩
        rw [List.getElem?_append_left (by simp [region])]
        rw [show d.offset+i.val-d.offset=i.val by omega]
        simp [region,bound]
      | succ j =>
        obtain ⟨after,found⟩ := ih ys _ good j hd hc
        have len : (region x y).length = x.count := by simp [region]
        refine ⟨by omega,?_⟩
        rw [List.getElem?_append_right (by rw [len]; omega),len]
        rwa [show d.offset+i.val-x.offset-x.count=d.offset+i.val-(x.offset+x.count) by omega]

variable {α : Type}

def indexed (t : List (List α)) : List (Nat × α) :=
  t.zipIdx.flatMap fun p => p.1.map fun x => (p.2,x)

theorem bucket {t : List (List α)} {p : Nat} {x : α} (m : (p,x) ∈ indexed t) :
    ∃ b, t[p]? = some b ∧ x ∈ b := by
  obtain ⟨⟨b,n⟩,hb,hx⟩ := List.mem_flatMap.mp m
  obtain ⟨y,hy,e⟩ := List.mem_map.mp hx
  change (n,y) = (p,x) at e
  cases e
  exact ⟨b,List.mem_zipIdx_iff_getElem?.mp hb,hy⟩

theorem lookupPage {pages : List (List α)} {i j : Nat} {x : α}
    (hit : pages[i]?.bind (fun page => page[j]?) = some x) : x ∈ pages.flatten := by
  cases eq : pages[i]? with
  | none => simp only [eq,Option.bind_none,reduceCtorEq] at hit
  | some page =>
    rw [eq] at hit
    exact List.mem_flatten.mpr ⟨page,List.mem_of_getElem? eq,List.mem_of_getElem? hit⟩

inductive Stamp where
  | plain (flag : Bool) (p : Nat)
  | guarded (x : InnerGuarded.Ticket) (ok : x ∈ InnerGuarded.inventory)
  | builtin (p : Nat) (x : InnerBuiltin.Ticket)
      (ok : ∃ b, InnerBuiltin.table[p]? = some b ∧ x ∈ b)
  | reply (p : Nat) (x : InnerReplies.Ticket)
      (ok : ∃ b, InnerReplies.table[p]? = some b ∧ x ∈ b)

def slot : Stamp → Bool × Nat
  | .plain g p => (g,p)
  | .guarded x _ => (x.site.gated,x.site.index.val)
  | .builtin p x _ => (x.gated,p)
  | .reply p x _ => (x.gated,p)

def loc : Stamp → Option Location
  | .plain .. => none
  | .guarded x _ => some ⟨x.decoder,x.ordinal,x.code⟩
  | .builtin _ x _ => some ⟨x.decoder,x.localIndex,x.code⟩
  | .reply _ x _ => some ⟨x.decoder,x.localIndex,x.code⟩

def mask (x : Stamp) (l : Location) : Option Location :=
  match x with
  | .plain .. => none
  | _ => some l

def ready (ver : Nat → Bool × Bool) : Stamp → Bool
  | .plain g p => if g then (ver p).2 else (ver p).1
  | _ => true


theorem issue (ver : Nat → Bool × Bool)
    (valid : (List.range 4817).map ver = InnerPlain.verdicts)
    (x : Stamp) (d : Decoder) (i : Nat) (s : Site) (code : Code)
    (same : slot x = (s.gated,s.index.val))
    (place : loc x = mask x ⟨d.name,i,code⟩)
    (ok : ready ver x = true) : Covered d i s code := by
  cases x with
  | plain g p =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    refine Or.inl ⟨(ver s.index.val).1,(ver s.index.val).2,?_,ok⟩
    rw [← valid,List.getElem?_map,List.getElem?_range s.index.isLt]
    rfl
  | guarded x h =>
    simp only [loc,mask,Option.some.injEq,Location.mk.injEq] at place
    obtain ⟨g,p⟩ := Prod.mk.inj same
    exact Or.inr (Or.inl ⟨x,h,place.1,place.2.1,
      Site.mk.injEq _ _ _ _ |>.mpr ⟨g,Fin.ext p⟩,place.2.2⟩)
  | builtin p x h =>
    simp only [loc,mask,Option.some.injEq,Location.mk.injEq] at place
    obtain ⟨g,pi⟩ := Prod.mk.inj same
    obtain ⟨b,r,m⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨b,x,pi ▸ r,m,place.1,place.2.1,g,place.2.2⟩))
  | reply p x h =>
    simp only [loc,mask,Option.some.injEq,Location.mk.injEq] at place
    obtain ⟨g,pi⟩ := Prod.mk.inj same
    obtain ⟨b,r,m⟩ := h
    exact Or.inr (Or.inr (Or.inr ⟨b,x,pi ▸ r,m,place.1,place.2.1,g,place.2.2⟩))

theorem discharge (ver : Nat → Bool × Bool) (stamps : List Stamp)
    (valid : (List.range 4817).map ver = InnerPlain.verdicts)
    (rows : stamps.map slot = OrderedSites.rows)
    (marks : stamps.map loc =
      List.zipWith mask stamps (locations InnerJoin.inventory InnerPaths.inventory))
    (checked : stamps.all (ready ver) = true)
    (j : Fin 3909) (i : Fin (decoder j).count) :
    Covered (decoder j) i.val (lookup (decoder j) i) (bodyAt j) := by
  have dh : InnerJoin.inventory[j.val]? = some (decoder j) :=
    List.getElem?_eq_getElem (by rw [InnerJoin.count]; exact j.isLt)
  have ch : InnerPaths.inventory[j.val]? = some (bodyAt j) :=
    List.getElem?_eq_getElem (by rw [InnerPaths.count]; exact j.isLt)
  let n := (decoder j).offset + i.val
  have l : (locations InnerJoin.inventory InnerPaths.inventory)[n]? =
      some ⟨(decoder j).name,i.val,bodyAt j⟩ := (locate _ _ _ packed _ _ _ dh ch i).2
  have upper : n < OrderedSites.rows.length := (position (decoder j) i).isLt
  have atSlot := congrArg (fun xs : List (Bool × Nat) => xs[n]?) rows
  have atLoc := congrArg (fun xs : List (Option Location) => xs[n]?) marks
  simp only [List.getElem?_map,List.getElem?_eq_getElem upper] at atSlot
  simp only [List.getElem?_map,List.getElem?_zipWith,l] at atLoc
  cases h : stamps[n]? with
  | none => rw [h] at atSlot; contradiction
  | some x =>
    rw [h] at atSlot atLoc
    exact issue ver valid x _ _ _ _ (Option.some.inj atSlot) (Option.some.inj atLoc)
      (List.all_eq_true.mp checked x (List.mem_of_getElem? h))

#print axioms locate
#print axioms bucket
#print axioms lookupPage
#print axioms issue
#print axioms discharge
end
end NiuePay.InnerCoverage
