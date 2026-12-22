import LoanRegions

/-!
The real snapshot checks determine the bounds and non-overlap of the
patches. An individual successful write updates its own interval and
preserves each other slot, every index and each vector's capacity.
-/

namespace Makoto.S1.Loans.Regions

variable {w : Patch} {p : Part} {s out : Frame} {cap : Option Nat}
  {xs : List Value} {x : Value} {a b : Patch} {i k : Nat}

private theorem element_bound (source : s w.root = some (pack cap xs))
    {slot atIndex : Nat} {y : Value} (part : w.part = .element slot atIndex y)
    (idx : index s slot = some atIndex) (seen : ∃ v, view s w.loan.place = some v) :
    atIndex + 1 ≤ xs.length := by
  obtain ⟨v,h⟩ := seen
  apply Classical.byContradiction
  intro bad
  have outside : xs[atIndex]? = none := List.getElem?_eq_none (by omega)
  cases cap <;> simp [Patch.loan,part,Part.projection,view,source,pack,descend,idx,outside] at h

private theorem window_bound (source : s w.root = some (pack cap xs))
    {l h lo hi : Nat} {ys : List Value} (part : w.part = .window l h lo hi ys)
    (left : index s l = some lo) (right : index s h = some hi)
    (seen : ∃ v, view s w.loan.place = some v) :
    lo ≤ hi ∧ hi ≤ xs.length := by
  obtain ⟨v,ok⟩ := seen
  apply Classical.byContradiction
  intro bad
  by_cases ord : lo ≤ hi
  · have bound : ¬hi ≤ xs.length := fun h => bad ⟨ord,h⟩
    cases cap <;>
      simp [Patch.loan,part,Part.projection,view,source,pack,descend,left,right,window,guard,bound] at ok <;> cases ok
  · cases cap <;>
      simp [Patch.loan,part,Part.projection,view,source,pack,descend,left,right,window,guard,ord] at ok <;> cases ok

private theorem rooted (seen : ∃ v, view s w.loan.place = some v) :
    ∃ cap xs, s w.root = some (pack cap xs) := by
  obtain ⟨v,h⟩ := seen
  cases src : s w.root with
  | none => simp [Patch.loan,view,src] at h
  | some z =>
    cases z with
    | array xs => exact ⟨none,xs,rfl⟩
    | vector xs cap => exact ⟨some cap,xs,rfl⟩
    | _ =>
      cases kind : w.part <;>
        simp [Patch.loan,kind,Part.projection,view,src,descend] at h

theorem ready_of_read (readOK : read s w.loan = some x) (records : w.Matches s out) :
    Ready w s out := by
  obtain ⟨v,readView,_⟩ := Option.bind_eq_some_iff.mp readOK
  have seen : ∃ v, view s w.loan.place = some v := ⟨v,(readView_allowed readView).1⟩
  obtain ⟨cap,xs,src⟩ := rooted seen
  refine ⟨records,cap,xs,src,?_⟩
  have slots := records.1
  cases part : w.part with
  | element =>
    rw [part] at slots
    exact ⟨Nat.le_succ _,element_bound src part slots seen⟩
  | window =>
    rw [part] at slots
    exact window_bound src part slots.1 slots.2 seen

theorem separated (left : a.Matches s out) (right : b.Matches s out)
    (ok : apart s a.loan b.loan = true) : Separated a b := by
  rintro i k ⟨r,low,high⟩ ⟨r',low',high'⟩
  have sep : separate s [a.part.projection] [b.part.projection] = true := by
    simpa [apart,Patch.loan,← r,← r'] using ok
  have ia := left.1
  have ib := right.1
  cases pa : a.part <;> cases pb : b.part <;>
    rw [pa] at ia low high sep <;> rw [pb] at ib low' high' sep <;>
    simp only [Part.Indices,Part.lo,Part.hi,Part.projection] at ia ib low high low' high' sep
  · simp [separate,ia,ib] at sep
    omega
  · rename_i i n x l h lo hi ys
    change (match index s i, index s l, index s h with
      | some a, some b, some c => decide (a < b) || decide (c ≤ a)
      | _,_,_ => false) = true at sep
    simp [ia,ib.1,ib.2] at sep
    omega
  · rename_i l h lo hi ys i n x
    change (match index s i, index s l, index s h with
      | some a, some b, some c => decide (a < b) || decide (c ≤ a)
      | _,_,_ => false) = true at sep
    simp [ia.1,ia.2,ib] at sep
    omega
  · simp [separate,ia.1,ia.2,ib.1,ib.2] at sep
    grind

theorem Part.put_length (size : p.Sized) (ord : p.lo ≤ p.hi) (bound : p.hi ≤ xs.length) :
    (p.put xs).length = xs.length := by
  cases p with
  | element => simp [Part.put]
  | window => exact (splice_frame ord bound size).1

theorem Part.put_inside (size : p.Sized) (ord : p.lo ≤ p.hi) (bound : p.hi ≤ xs.length)
    (low : p.lo ≤ k) (high : k < p.hi) :
    (p.put xs)[k]? = p.contents[k - p.lo]? := by
  cases p with
  | element _ j v =>
    simp only [Part.lo,Part.hi] at low high bound
    have eq : k = j := by omega
    subst k
    simp [Part.put,Part.contents,Part.lo,show j < xs.length by omega]
  | window _ _ l h ys =>
    simp only [Part.lo,Part.hi,Part.Sized] at low high ord bound size
    have head : (xs.take l).length = l := by simp; omega
    have both : (xs.take l ++ ys).length = h := by rw [List.length_append,head,size]; omega
    simp only [Part.put,Part.lo,Part.contents]
    rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),head]

theorem Part.put_outside (size : p.Sized) (ord : p.lo ≤ p.hi) (bound : p.hi ≤ xs.length)
    (outside : ¬(p.lo ≤ k ∧ k < p.hi)) :
    (p.put xs)[k]? = xs[k]? := by
  cases p with
  | element _ j v =>
    simp only [Part.lo,Part.hi] at outside
    exact List.getElem?_set_ne (by omega)
  | window => exact (splice_frame ord bound size).2 k (by omega)

private theorem update (source : s w.root = some (pack cap xs)) (reply : w.Matches s out)
    (ord : w.part.lo ≤ w.part.hi) (bound : w.part.hi ≤ xs.length) :
    write s w.loan w.part.result =
      some (setSlot s w.root (some (pack cap (w.part.put xs)))) := by
  obtain ⟨slots,_,size⟩ := reply
  rcases w with ⟨r,f,p,coerce⟩
  cases p with
  | element slot j v =>
    change assign s ⟨r,[.index slot]⟩ v = some (setSlot s r (some (pack cap (xs.set j v))))
    change j + 1 ≤ xs.length at bound
    change index s slot = some j at slots
    have present := List.getElem?_eq_getElem (l := xs) (i := j) (by omega)
    change s r = some (pack cap xs) at source
    cases cap <;>
      simp [assign,view,source,pack,descend,slots,present,View.child]
  | window a b l h ys =>
    change index s a = some l ∧ index s b = some h at slots
    change s r = some (pack cap xs) at source
    change ys.length = h - l at size
    change l ≤ h at ord
    change h ≤ xs.length at bound
    have len : ((xs.drop l).take (h-l)).length = h-l := by
      rw [List.length_take,List.length_drop]
      omega
    cases coerce with
    | false =>
      change assign s ⟨r,[.range a b]⟩ (.array ys) =
        some (setSlot s r (some (pack cap (xs.take l ++ ys ++ xs.drop h))))
      cases cap <;> simp [assign,view,source,pack,descend,slots.1,slots.2,window,guard,ord,bound,size]
    | true =>
      change (do
        let v ← view s ⟨r,[.range a b]⟩
        let vs ← v.value.elems
        guard (vs.length == ys.length)
        match v.value with
        | .array _ => some (Value.array ys)
        | .vector _ cap => some (.vector ys cap)
        | _ => none).bind (assign s ⟨r,[.range a b]⟩) =
          some (setSlot s r (some (pack cap (xs.take l ++ ys ++ xs.drop h))))
      cases cap <;> simp [assign,view,source,pack,descend,slots.1,slots.2,window,
        guard,ord,bound,size,Value.elems,len]

theorem Ready.write (h : Ready w s out) :
    ∃ t, Loans.write s w.loan w.part.result = some t ∧ Applied [w] s t := by
  obtain ⟨reply,cap,xs,source,ord,bound⟩ := h
  have size := reply.2.2
  let ys := w.part.put xs
  let t := setSlot s w.root (some (pack cap ys))
  have now : t w.root = some (pack cap ys) := if_pos rfl
  refine ⟨t,update source reply ord bound,
    Shape.replace source (Part.put_length size ord bound),?_,?_⟩
  · intro a mem i k hit
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨rfl,lo,hi⟩ := hit
    exact (get_pack now).trans (Part.put_inside size ord bound lo hi)
  · intro i k untouched
    by_cases atRoot : i = w.root
    · subst i
      rw [get_pack now,get_pack source]
      exact Part.put_outside size ord bound
        (fun inside => untouched _ List.mem_cons_self ⟨rfl,inside⟩)
    · simp [get,t,setSlot,atRoot]

end Makoto.S1.Loans.Regions
