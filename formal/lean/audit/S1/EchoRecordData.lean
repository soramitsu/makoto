import EchoRecordBase

/-! Typed slot updates and concrete arithmetic for the recorder. An old
    payload is a pair of U64 values. No order invariant is needed here. -/
namespace Makoto.S1.EchoLock.Record
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev put := StatsRefinement.installed
abbrev Fit (p : Schema.Program) (ty : Schema.Ty) (v : V) := fits p true 64 ty v = true

variable {p : Schema.Program} {g : Func} {u : Store} {i j : Nat} {v : V}
  {ty : Schema.Ty} {r s x y : Int} {b : Bool}

@[simp] theorem wordLive (x : Int) : (word x).live = true := by
  simp [word,number,Raw.Full.Value.live,Raw.Full.Value.every,filled]
@[simp] theorem wordFree (x : Int) : (word x).owners = [] := by
  simp [word,number,Raw.Full.Value.owners,Kind.owns]
@[simp] theorem bitLive (b : Bool) : (bit b).live = true := by
  simp [bit,Raw.Full.Value.live,Raw.Full.Value.every,filled]
@[simp] theorem bitFree (b : Bool) : (bit b).owners = [] := by
  simp [bit,Raw.Full.Value.owners,Kind.owns]
@[simp] theorem statsLive (r s : Int) : (stats r s).live = true := by
  simp [stats,number,Raw.Full.Value.live,Raw.Full.Value.every,filled]
@[simp] theorem statsFree (r s : Int) : (stats r s).owners = [] := by
  simp [stats,number,Raw.Full.Value.owners,Kind.owns]

theorem wordFit (p : Schema.Program) (h : Word x) : Fit p (.Int .U64) (word x) := by
  change (decide (IntTy.U64 = .U64) && Raw.Data.inRange .U64 x) = true
  simp [h]

theorem statsFit (h : known p) (hr : Word r) (hs : Word s) :
    Fit p (.Refined 2) (stats r s) := by
  have pair : Static.Has p false (.Refined 2) (stats r s) :=
    (StatsRefinement.typed_iff h).mpr ⟨r,s,rfl,hr,hs⟩
  exact Static.hasFits (StatsRefinement.carrier h).1 (Static.widen pair)

theorem typedMap {ts : List Schema.Ty} (decl : g.locals.map (·.ty) = ts) :
    Raw.Full.typed p g u = true ↔ u.locals.length = ts.length ∧
      ∀ (i : Nat) (v : V) (ty : Schema.Ty), u.locals[i]? = some v → ts[i]? = some ty → Fit p ty v := by
  rw [← decl]
  simp only [Raw.Full.typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll,
    List.length_map,List.getElem?_map]
  constructor
  · rintro ⟨len,all⟩
    refine ⟨len,fun i v ty slot loc => ?_⟩
    obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp loc
    exact all i v d slot found
  · rintro ⟨len,all⟩
    exact ⟨len,fun i v d slot loc => all i v d.ty slot (by simp [loc])⟩

theorem firstThree {m : Nat} (decl : g.locals.map (·.ty) = parameterTypes ++ types.drop 3)
    (hr : Fit p (.Refined 2) v) (hx : Word x) (hy : Word y) (count : m = 15) :
    Raw.Full.typed p g ⟨[v,word x,word y] ++ List.replicate m empty,[],[]⟩ = true := by
  apply (typedMap decl).mpr
  refine ⟨by subst m; rfl,fun k a t here kind => ?_⟩
  match k with
  | 0 => cases here; cases kind; exact hr
  | 1 => cases here; cases kind; exact wordFit p hx
  | 2 => cases here; cases kind; exact wordFit p hy
  | n+3 =>
    have mem : a ∈ List.replicate m empty := List.mem_of_getElem? (i := n) here
    simp at mem
    rw [mem.2]
    rfl

theorem initialGood (h : Local p g) (hr : Word r) (hs : Word s) (hx : Word x) (hy : Word y) :
    Good p g (initial r s x y) := by
  have decl : g.locals.map (·.ty) = parameterTypes ++ types.drop 3 := h.locals
  refine ⟨firstThree decl (statsFit h.stats hr hs) hx hy rfl,?_,rfl⟩
  intro i v at'
  have mem := List.mem_of_getElem? at'
  simp [initial] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> first | exact statsFree _ _ | exact wordFree _ | simp [empty,Raw.Full.Value.owners,Kind.owns]

theorem Good.len (h : Local p g) (ok : Good p g u) : u.locals.length = 18 :=
  ((typedMap h.locals).mp ok.typed).1

theorem typedAt (h : Local p g) (ok : Good p g u) (here : u.locals[i]? = some (word x))
    (decl : types[i]? = some (.Int .U64)) : Word x := by
  have typed := ((typedMap h.locals).mp ok.typed).2 _ _ _ here decl
  simpa [Fit,word,fits,number] using typed

theorem inside (h : Local p g) (ok : Good p g u) (decl : types[i]? = some ty) : i < u.locals.length := by
  rw [ok.len h]
  exact (List.getElem?_eq_some_iff.mp decl).choose

theorem same (ne : i ≠ j) : (put u i v).locals[j]? = u.locals[j]? := by simp [put,StatsRefinement.installed,ne]

theorem changed (h : Local p g) (ok : Good p g u) (decl : types[i]? = some ty) (v : V) :
    (put u i v).locals[i]? = some v := by simp [put,StatsRefinement.installed,inside h ok decl]

theorem Good.putAt (h : Local p g) (ok : Good p g u) (decl : types[i]? = some ty)
    (fit : Fit p ty v) (owner : v.owners = []) : Good p g (put u i v) := by
  have before := (typedMap h.locals).mp ok.typed
  refine ⟨(typedMap h.locals).mpr ⟨by simp [put,StatsRefinement.installed,before.1],?_⟩,?_,ok.retired⟩
  · intro k w y slot loc
    by_cases eq : i = k
    · subst k
      rw [decl] at loc
      rw [changed h ok decl] at slot
      cases loc; cases slot; exact fit
    exact before.2 k w y ((same eq).symm.trans slot) loc
  · intro k w slot
    by_cases eq : i = k
    · subst k
      rw [changed h ok decl] at slot
      cases slot; exact owner
    exact ok.free k w ((same eq).symm.trans slot)

theorem assignSlot (h : Local p g) (ok : Good p g u) (decl : types[i]? = some ty)
    (live : v.live = true) : Raw.Full.assign u ⟨i,[]⟩ v = some (put u i v) := by
  have lt := inside h ok decl
  have old := ok.free i u.locals[i] (List.getElem?_eq_getElem lt)
  simp [Raw.Full.assign,Raw.Full.locate,resolve,Raw.Full.get,Raw.Full.patch,live,old,guard,lt,
    Store.replace,put,StatsRefinement.installed]

theorem copy (slot : u.locals[i]? = some v) (live : v.live = true) (free : v.owners = []) :
    readOperand u (.Copy i) = some (v,u) := by
  simp [readOperand,load,Raw.Full.locate,slot,resolve,Raw.Full.get,live,free,guard]

theorem maxWord : Word top := by decide

theorem maxRead (u : Store) : readOperand u (.Const (.Int limit .U64)) = some (word top,u) := by
  have z : limit.toInt? = some top := Int.toInt?_repr 18446744073709551615
  simp [readOperand,constant,z,guard,maxWord]

theorem add (h : Word (x+y)) :
    Raw.Full.binary .Add (word x) (word y) = .ok (word (x+y)) := by
  have eq := (exactOk (sg := false) (w := 64) (x := x+y) (r := x+y)).mpr
    ⟨(rangeEq .U64 _).mp h,rfl⟩
  change (do return number (← Raw.Full.exact false 64 (x+y)) .U64 : X V) = _
  rw [eq]; rfl

theorem sub (h : Word (top-x)) :
    Raw.Full.binary .Sub (word top) (word x) = .ok (word (top-x)) := by
  have eq := (exactOk (sg := false) (w := 64) (x := top-x) (r := top-x)).mpr
    ⟨(rangeEq .U64 _).mp h,rfl⟩
  change (do return number (← Raw.Full.exact false 64 (top-x)) .U64 : X V) = _
  rw [eq]; rfl

theorem le (x y : Int) :
    Raw.Full.binary .Le (word x) (word y) = .ok (bit (decide (x ≤ y))) := rfl

theorem calcBinary {lhs rhs : Operand} {op : Schema.BinOp} {a b : V}
    (l : readOperand u lhs = some (a,u)) (r : readOperand u rhs = some (b,u))
    (did : Raw.Full.binary op a b = .ok v) :
    compute u (.Binary op lhs rhs) = .ok (v,u) := by
  simp only [compute,l,must,bind,Except.bind,r,did]
  rfl

end Makoto.S1.EchoLock.Record
