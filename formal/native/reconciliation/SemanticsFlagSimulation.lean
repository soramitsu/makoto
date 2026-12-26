import SemanticsFlagMemory

/-! Every run on named blocks that returns, or that stops at a failed
assertion, is a run of the byte memory. This holds for every layout, prior
heap, stack placement, allocator reply and lawful GMP. -/
namespace NiuePay.SemanticsFlagSimulation
open SemanticsPending SemanticsMachine SemanticsFlagMachine SemanticsFlagMemory
set_option autoImplicit false

/-! ### Outcomes -/

/-- A full stack, a full heap or an allocator that breaks its contract. None
of them can happen in `Setup.room`. -/
def Refused (w : Setup) (e : Stop) : Prop := (e = .exhausted ∨ e = .placement) ∧ ¬ w.room

def Matches (w : Setup) {α β : Type} (r : α → β → Prop) : Res α → Res β → Prop
  | .ok x,.ok y => r x y
  | .ok _,.error e => Refused w e
  | .error .aborted,.ok _ => False
  | .error .aborted,.error e => e = .aborted ∨ Refused w e
  | .error _,_ => True

theorem Matches.bind {w : Setup} {α β γ δ : Type} {r : α → β → Prop} {q : γ → δ → Prop}
    {x : Res α} {y : Res β} {f : α → Res γ} {g : β → Res δ} (h : Matches w r x y)
    (k : ∀ a b, r a b → Matches w q (f a) (g b)) : Matches w q (x >>= f) (y >>= g) := by
  cases x with
  | error e =>
    cases e with
    | aborted =>
      cases y with
      | error => exact h
      | ok => exact h.elim
    | _ => trivial
  | ok a =>
    cases y with
    | error e =>
      change Matches w q (f a) (.error e)
      cases f a with
      | error d =>
        cases d with
        | aborted => exact .inr h
        | _ => trivial
      | ok => exact h
    | ok b => exact k a b h

theorem Matches.mono {w : Setup} {α β : Type} {r q : α → β → Prop} {x : Res α} {y : Res β}
    (h : Matches w r x y) (k : ∀ a b, r a b → q a b) : Matches w q x y := by
  cases x with
  | error e =>
    cases e with
    | aborted => cases y <;> exact h
    | _ => trivial
  | ok a =>
    cases y with
    | error => exact h
    | ok b => exact k a b h

theorem same_value {w : Setup} {α : Type} (x : Res α) : Matches w Eq x x := by
  cases x with
  | ok => rfl
  | error e =>
    cases e with
    | aborted => exact .inl rfl
    | _ => trivial

/-- An ill-formed block run asks nothing of the byte run. -/
theorem undefined {w : Setup} {α β : Type} {r : α → β → Prop} (y : Res β) :
    Matches w r (.error .undefined) y := trivial

/-! ### Bytes -/

theorem fetch_move {h k : Heap} {a b : Nat} (n : Nat) (eq : ∀ i, i < n → k (b+i) = h (a+i)) :
    fetch k b n = fetch h a n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    have here := eq 0 (by omega)
    simp only [Nat.add_zero] at here
    rw [fetch,fetch,here,ih (a := a+1) (b := b+1) (fun i lt => by
      have := eq (i+1) (by omega)
      rwa [show b+1+i = b+(i+1) by omega,show a+1+i = a+(i+1) by omega])]

theorem put_inside (h : Heap) (a : Nat) (bs : List (Option UInt8)) {i : Nat} (lt : i < bs.length) :
    put h a bs (a+i) = (bs[i]?).join := by
  induction bs generalizing h a i with
  | nil => simp at lt
  | cons b bs ih =>
    rw [put]
    cases i with
    | zero =>
      rw [put_outside _ _ _ _ (by omega)]
      simp [store]
    | succ i =>
      rw [show a+(i+1) = a+1+i by omega,ih _ _ (by simpa using lt)]
      simp

theorem grab_length (h : Heap) (a n : Nat) : (SemanticsFlagMemory.grab h a n).length = n := by
  simp [SemanticsFlagMemory.grab]

theorem grab_at (h : Heap) (a n : Nat) {i : Nat} (lt : i < n) :
    ((SemanticsFlagMemory.grab h a n)[i]?).join = h (a+i) := by
  simp [SemanticsFlagMemory.grab,lt]

theorem shown_move {l : Space} {h k : Heap} {a b : Nat} {d : Kind} {v : Datum}
    (eq : ∀ i, i < d.size → k (b+i) = h (a+i)) (shown : Shown l h a d v) : Shown l k b d v := by
  cases d with
  | mpz => trivial
  | int t =>
    cases v with
    | word v =>
      obtain ⟨bs,got,rest⟩ := shown
      exact ⟨bs,(fetch_move _ eq).trans got,rest⟩
    | _ => exact shown
  | ptr =>
    cases v with
    | ref r =>
      obtain ⟨b,bs,at_,got,rest⟩ := shown
      exact ⟨b,bs,at_,(fetch_move _ eq).trans got,rest⟩
    | _ => exact shown

theorem apart_symm {p q : Span} (h : apart p q) : apart q p := SemanticsMachine.apart_symm h

theorem outside {a n b m x : Nat} (sep : apart ⟨a,n⟩ ⟨b,m⟩) (inside : b ≤ x ∧ x < b+m) : x < a ∨ a+n ≤ x := by
  simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
  omega

theorem mpz_stable {l : Space} {h k : Heap} {a : Nat} {v : Int} {s : Shape} (m : Mpz l h a v s)
    (words : ∀ x, Contains ⟨a,16⟩ x → k x = h x) (limbs : ∀ x, l.arena x = true → k x = h x) :
    Mpz l k a v s where
  alloc := by
    obtain ⟨bs,got,eq⟩ := m.alloc
    exact ⟨bs,(fetch_same _ _ _ _ fun x lo hi =>
      words x ⟨by change a ≤ x; omega,by change x < a+16; omega⟩).trans got,eq⟩
  size := by
    obtain ⟨bs,got,eq⟩ := m.size
    exact ⟨bs,(fetch_same _ _ _ _ fun x lo hi =>
      words x ⟨by change a ≤ x; omega,by change x < a+16; omega⟩).trans got,eq⟩
  d := by
    obtain ⟨bs,got,eq⟩ := m.d
    exact ⟨bs,(fetch_same _ _ _ _ fun x lo hi =>
      words x ⟨by change a ≤ x; omega,by change x < a+16; omega⟩).trans got,eq⟩
  aligned := m.aligned
  room := m.room
  limbs := by
    rw [← m.limbs]
    have := m.room
    exact fetch_same _ _ _ _ fun x lo hi => limbs x (m.arena x ⟨lo,by change x < s.d + 8*s.alloc; omega⟩)
  value := m.value
  normal := m.normal
  arena := m.arena

theorem integers_stable {l : Space} {h k : Heap} {full : Prop} {live few : Nat → Prop}
    {value : RuntimeMixed.Heap} (i : Integers l h full live value) (sub : ∀ a, few a → live a)
    (words : ∀ a, few a → ∀ x, Contains ⟨a,16⟩ x → k x = h x) (limbs : ∀ x, l.arena x = true → k x = h x) :
    Integers l k full few value := by
  obtain ⟨shape,each,pair⟩ := i
  refine ⟨shape,fun a la => ?_,fun a b la lb => pair a b (sub a la) (sub b lb)⟩
  obtain ⟨m,rest⟩ := each a (sub a la)
  exact ⟨mpz_stable m (words a la) limbs,rest⟩

/-! ### Block lookups -/

theorem put_at {c : Blocks} {p q : Place} {x y : Area} (hit : c.at p = some x) :
    (c.put y p).at q = if q = p then some y else c.at q := by
  cases p with
  | glob i =>
    have lt : i < c.glob.length := (List.getElem?_eq_some_iff.mp hit).1
    cases q with
    | glob j =>
      by_cases eq : j = i
      · subst eq; simp [Blocks.at,Blocks.put,lt]
      · simp [Blocks.at,Blocks.put,Ne.symm eq,eq]
    | slot j => simp [Blocks.at,Blocks.put]
    | obj j => simp [Blocks.at,Blocks.put]
  | slot i =>
    have lt : i < c.slots.length := by
      simp only [Blocks.at] at hit
      cases h : c.slots[i]? with
      | none => simp [h] at hit
      | some v => exact (List.getElem?_eq_some_iff.mp h).1
    cases q with
    | glob j => simp [Blocks.at,Blocks.put]
    | obj j => simp [Blocks.at,Blocks.put]
    | slot j =>
      by_cases eq : j = i
      · subst eq; simp [Blocks.at,Blocks.put,lt]
      · simp [Blocks.at,Blocks.put,Ne.symm eq,eq]
  | obj i =>
    have lt : i < c.objs.length := by
      simp only [Blocks.at] at hit
      cases h : c.objs[i]? with
      | none => simp [h] at hit
      | some v => exact (List.getElem?_eq_some_iff.mp h).1
    cases q with
    | glob j => simp [Blocks.at,Blocks.put]
    | slot j => simp [Blocks.at,Blocks.put]
    | obj j =>
      by_cases eq : j = i
      · subst eq; simp [Blocks.at,Blocks.put,lt]
      · simp [Blocks.at,Blocks.put,Ne.symm eq,eq]

theorem join_append {α : Type} (xs : List (Option α)) (y : α) (j : Nat) :
    ((xs ++ [some y])[j]?).join = if j = xs.length then some y else (xs[j]?).join := by
  by_cases eq : j = xs.length
  · subst eq; simp
  · rw [if_neg eq]
    by_cases lt : j < xs.length
    · rw [List.getElem?_append_left lt]
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]

theorem at_slot (c : Blocks) (y : Area) (q : Place) :
    ({c with slots := c.slots ++ [some y]} : Blocks).at q =
      if q = .slot c.slots.length then some y else c.at q := by
  cases q with
  | slot j => simp only [Blocks.at,join_append,Place.slot.injEq]
  | _ => simp [Blocks.at]

theorem at_obj (c : Blocks) (y : Area) (q : Place) :
    ({c with objs := c.objs ++ [some y]} : Blocks).at q =
      if q = .obj c.objs.length then some y else c.at q := by
  cases q with
  | obj j => simp only [Blocks.at,join_append,Place.obj.injEq]
  | _ => simp [Blocks.at]

theorem at_drop (c : Blocks) (k : Nat) (q : Place) :
    ({c with objs := c.objs.set k none} : Blocks).at q = if q = .obj k then none else c.at q := by
  cases q with
  | obj j =>
    simp only [Blocks.at,Place.obj.injEq,List.getElem?_set]
    by_cases eq : j = k
    · subst eq
      simp only [if_true]
      split <;> rfl
    · simp [eq,Ne.symm eq]
  | _ => simp [Blocks.at]

/-! ### Writes -/

/-- Fields of a piece hold at every address where its bytes are. -/
structure RawRel (l : Space) (p : Piece) (bs : List (Option UInt8)) : Prop where
  len : bs.length = p.size
  fields : ∀ f ∈ p.fields, f.off + f.kind.size ≤ p.size ∧ f.kind ≠ .mpz ∧
    ∀ (h : Heap) a, (∀ i, i < p.size → h (a+i) = (bs[i]?).join) → Shown l h (a + f.off) f.kind f.value
  pair : p.fields.Pairwise fun f g => f.clear g.off g.kind.size

variable {w : Setup}

theorem inside_live {c : Blocks} {s : State} (sim : Sim w c s) {p : Place} {b : Area} {a : Nat}
    (hit : c.at p = some b) (at_ : address w.l p = some a) :
    ∃ q ∈ spans w.l s, within q a b.size := by
  cases p with
  | glob i =>
    cases Option.some.inj at_
    obtain ⟨q,mem,ok⟩ := sim.globals i b hit
    exact ⟨q,by simp [spans,mem],ok⟩
  | slot n =>
    obtain ⟨x,here,mem⟩ := sim.slots n b hit
    cases Option.some.inj (here.symm.trans at_)
    exact ⟨⟨a,b.size⟩,by
      simp only [spans,List.mem_append]
      exact .inl (.inr (List.mem_map_of_mem mem)),by simp [within]⟩
  | obj n =>
    obtain ⟨x,here,mem⟩ := sim.objs n b hit
    cases Option.some.inj (here.symm.trans at_)
    exact ⟨⟨a,b.size⟩,by
      simp only [spans,List.mem_append]
      exact .inr (List.mem_map_of_mem mem),by simp [within]⟩

/-- Every byte of a block is an ordinary address below the top. -/
theorem block_clear {c : Blocks} {s : State} (sim : Sim w c s) {p : Place} {b : Area} {a : Nat}
    (hit : c.at p = some b) (at_ : address w.l p = some a) :
    a + b.size < 2^64 ∧ ∀ x, a ≤ x → x < a + b.size → w.l.arena x = false := by
  obtain ⟨q,mem,ok⟩ := inside_live sim hit at_
  obtain ⟨top,arena⟩ := sim.clear q mem
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨by omega,fun x lo hi => arena x ⟨by omega,by omega⟩⟩

theorem clear_iff {f : Field} {o n : Nat} : f.clear o n = true ↔ f.off + f.kind.size ≤ o ∨ o + n ≤ f.off := by
  simp [Field.clear]

theorem rewrites {c : Blocks} {s : State} (sim : Sim w c s) {p : Place} {b : Area} {a : Nat}
    (hit : c.at p = some b) (at_ : address w.l p = some a) (o : Nat) (piece : Piece)
    (fit : o + piece.size ≤ b.size) (bs : List (Option UInt8)) (rel : RawRel w.l piece bs) :
    Sim w (c.put (b.lay o piece.size (piece.fields.map fun f => {f with off := o + f.off})) p)
      {s with heap := put s.heap (a+o) bs} := by
  generalize new : b.lay o piece.size (piece.fields.map fun f => {f with off := o + f.off}) = b'
  have size : b'.size = b.size := by rw [← new]; rfl
  have align : b'.align = b.align := by rw [← new]; rfl
  have fields : ∀ f ∈ b'.fields, (∃ g ∈ piece.fields, f = {g with off := o + g.off}) ∨
      (f ∈ b.fields ∧ f.clear o piece.size = true) := by
    intro f mem
    rw [← new] at mem
    simp only [Area.lay,List.mem_append,List.mem_map,List.mem_filter] at mem
    rcases mem with ⟨g,mem,eq⟩ | mem
    · exact .inl ⟨g,mem,eq.symm⟩
    · exact .inr mem
  have old : ∀ {q y}, (c.put b' p).at q = some y → ∃ z, c.at q = some z ∧ z.size = y.size ∧ z.align = y.align ∧
      (q ≠ p → z = y) ∧ (q = p → y = b' ∧ z = b) := by
    intro q y now
    rw [put_at hit] at now
    split at now
    · rename_i eq
      subst eq
      cases Option.some.inj now
      exact ⟨b,hit,size.symm,align.symm,fun ne => absurd rfl ne,fun _ => ⟨rfl,rfl⟩⟩
    · rename_i ne
      exact ⟨y,now,rfl,rfl,fun _ => rfl,fun eq => absurd eq ne⟩
  have wrote : ∀ i, i < piece.size → put s.heap (a+o) bs (a+o+i) = (bs[i]?).join :=
    fun i lt => put_inside _ _ _ (by rw [rel.len]; exact lt)
  have away : ∀ x, x < a+o ∨ a+o+piece.size ≤ x → put s.heap (a+o) bs x = s.heap x :=
    fun x out => put_outside _ _ _ _ (by rw [rel.len]; exact out)
  obtain ⟨top,arena⟩ := block_clear sim hit at_
  -- A field that survives keeps its bytes.
  have kept : ∀ {q y z}, (c.put b' p).at q = some y → address w.l q = some z → ∀ f ∈ y.fields,
      (q = p ∧ ∃ g ∈ piece.fields, f = {g with off := o + g.off}) ∨
      ∃ d, c.at q = some d ∧ f ∈ d.fields ∧
        ∀ i, i < f.kind.size → put s.heap (a+o) bs (z + f.off + i) = s.heap (z + f.off + i) := by
    intro q y z now az f mem
    obtain ⟨d,had,_,_,other,same⟩ := old now
    by_cases eq : q = p
    · obtain ⟨rfl,rfl⟩ := same eq
      subst eq
      cases Option.some.inj (at_.symm.trans az)
      rcases fields f mem with new | ⟨mem,free⟩
      · exact .inl ⟨rfl,new⟩
      · refine .inr ⟨d,had,mem,fun i lt => away _ ?_⟩
        rw [clear_iff] at free
        omega
    · cases other eq
      refine .inr ⟨y,had,mem,fun i lt => away _ ?_⟩
      have sep := sim.separate q p y b z a eq had hit az at_
      have small := (sim.inside q y had).1 f mem
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
      omega
  have live : ∀ x, Live w.l (c.put b' p) x → Live w.l c x := by
    rintro x ⟨q,y,f,z,now,mem,kind,az,rfl⟩
    rcases kept now az f mem with ⟨_,g,gm,rfl⟩ | ⟨d,had,fm,_⟩
    · exact absurd kind (rel.fields g gm).2.1
    · exact ⟨q,d,f,z,had,fm,kind,az,rfl⟩
  refine {
    count := ?_, short := ?_, asks := ?_, grown := sim.grown, slots := ?_, objs := ?_, born := sim.born, made := ?_
    positive := sim.positive, placed := sim.placed, granted := sim.granted, away := sim.away, clear := sim.clear
    aligned := ?_, globals := ?_, separate := ?_, inside := ?_, holds := ?_, numbers := ?_, frame := ?_, kept := ?_ }
  · have : (c.put b' p).slots.length = c.slots.length := by cases p <;> simp [Blocks.put]
    exact sim.count.trans this.symm
  · have : (c.put b' p).slots.length = c.slots.length := by cases p <;> simp [Blocks.put]
    exact this ▸ sim.short
  · have : (c.put b' p).objs.length = c.objs.length := by cases p <;> simp [Blocks.put]
    exact sim.asks.trans this.symm
  · intro n y now
    obtain ⟨z,had,eq,_⟩ := old now
    exact eq ▸ sim.slots n z had
  · intro n y now
    obtain ⟨z,had,eq,_⟩ := old now
    exact eq ▸ sim.objs n z had
  · intro q mem
    obtain ⟨z,had,here,eq⟩ := sim.made q mem
    by_cases same : .obj q.1 = p
    · subst same
      cases Option.some.inj (had.symm.trans hit)
      exact ⟨b',by rw [put_at hit,if_pos rfl],here,eq.trans size.symm⟩
    · exact ⟨z,by rw [put_at hit,if_neg same]; exact had,here,eq⟩
  · intro q y x now ax
    obtain ⟨z,had,_,eq,_⟩ := old now
    exact eq ▸ sim.aligned q z x had ax
  · intro i y now
    obtain ⟨z,had,eq,_⟩ := old now
    exact eq ▸ sim.globals i z had
  · intro q r y z x x' ne hy hz ax ax'
    obtain ⟨y',oy,ey,_⟩ := old hy
    obtain ⟨z',oz,ez,_⟩ := old hz
    rw [← ey,← ez]
    exact sim.separate q r y' z' x x' ne oy oz ax ax'
  · intro q y now
    obtain ⟨z,had,_,_,other,same⟩ := old now
    by_cases eq : q = p
    · obtain ⟨rfl,rfl⟩ := same eq
      obtain ⟨ins,pw⟩ := sim.inside q z had
      constructor
      · intro f mem
        rw [size]
        rcases fields f mem with ⟨g,gm,rfl⟩ | ⟨mem,_⟩
        · have := (rel.fields g gm).1
          simp only
          omega
        · exact ins f mem
      · rw [← new]
        simp only [Area.lay]
        rw [List.pairwise_append]
        refine ⟨?_,pw.sublist (List.filter_sublist),?_⟩
        · rw [List.pairwise_map]
          refine rel.pair.imp fun {f g} h => ?_
          rw [clear_iff] at h ⊢
          simp only
          omega
        · intro f fm g gm
          obtain ⟨k,km,rfl⟩ := List.mem_map.mp fm
          have small := (rel.fields k km).1
          have free := clear_iff.mp (List.mem_filter.mp gm).2
          rw [clear_iff]
          simp only
          omega
    · cases other eq
      exact sim.inside q y had
  · intro q y z now az f mem
    rcases kept now az f mem with ⟨eq,g,gm,rfl⟩ | ⟨d,had,fm,same⟩
    · subst eq
      cases Option.some.inj (at_.symm.trans az)
      have shown := (rel.fields g gm).2.2 (put s.heap (a+o) bs) (a+o) wrote
      rw [Nat.add_assoc] at shown
      exact shown
    · exact shown_move same (sim.holds q d z had az f fm)
  · obtain ⟨value,named,ints⟩ := sim.numbers
    refine ⟨value,?_,integers_stable ints live ?_ ?_⟩
    · intro q y z now az f mem kind
      rcases kept now az f mem with ⟨_,g,gm,rfl⟩ | ⟨d,had,fm,_⟩
      · exact absurd kind (rel.fields g gm).2.1
      · exact named q d z had az f fm kind
    · rintro x ⟨q,y,f,z,now,mem,kind,az,rfl⟩ u ⟨lo,hi⟩
      rcases kept now az f mem with ⟨_,g,gm,rfl⟩ | ⟨d,had,fm,same⟩
      · exact absurd kind (rel.fields g gm).2.1
      · have h := same (u-(z+f.off)) (by rw [kind]; change _ < 16; simp only at lo hi; omega)
        simp only at lo hi
        rwa [show z+f.off+(u-(z+f.off)) = u by omega] at h
    · intro x inside
      apply away
      apply Classical.byContradiction
      intro no
      have := arena x (by omega) (by omega)
      rw [inside] at this
      cases this
  · intro x inRegion outside
    have before : ∀ i y, c.at (.glob i) = some y → ¬ Contains ⟨w.l.place i,y.size⟩ x := by
      intro i y hy
      by_cases eq : (Place.glob i) = p
      · subst eq
        cases Option.some.inj (hit.symm.trans hy)
        have h := outside i b' (by rw [put_at hit,if_pos rfl])
        rwa [size] at h
      · exact outside i y (by rw [put_at hit,if_neg eq]; exact hy)
    rw [← sim.frame x inRegion before]
    apply away
    obtain ⟨r,rm,seen⟩ := inRegion
    simp only [Contains] at seen
    cases p with
    | glob i =>
      cases Option.some.inj at_
      have h := before i b hit
      simp only [Contains] at h
      omega
    | slot n =>
      obtain ⟨x',here,mem⟩ := sim.slots n b hit
      cases Option.some.inj (here.symm.trans at_)
      have sep := sim.away _ (List.mem_append.mpr (.inl mem)) r rm
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
      omega
    | obj n =>
      obtain ⟨x',here,mem⟩ := sim.objs n b hit
      cases Option.some.inj (here.symm.trans at_)
      have sep := sim.away _ (List.mem_append.mpr (.inr mem)) r rm
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
      omega
  · intro q y z now az mark x seen
    obtain ⟨d,had,_,_,other,same⟩ := old now
    by_cases eq : q = p
    · obtain ⟨rfl,_⟩ := same eq
      rw [← new] at mark
      cases mark
    · cases other eq
      rw [← sim.kept q y z had az mark x seen]
      have sep := sim.separate q p y b z a eq had hit az at_
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
      simp only [Contains] at seen
      apply away
      omega

/-! ### New and dead blocks -/

/-- The clauses of `Sim` that do not name the lists of live objects. -/
structure Core (w : Setup) (c : Blocks) (h : Heap) : Prop where
  aligned : ∀ p b a, c.at p = some b → address w.l p = some a → a % b.align = 0
  globals : ∀ i b, c.at (.glob i) = some b → ∃ p ∈ w.l.regions, within p (w.l.place i) b.size
  separate : ∀ p q b d x y, p ≠ q → c.at p = some b → c.at q = some d →
    address w.l p = some x → address w.l q = some y → apart ⟨x,b.size⟩ ⟨y,d.size⟩
  inside : ∀ p b, c.at p = some b → (∀ f ∈ b.fields, f.off + f.kind.size ≤ b.size) ∧
    b.fields.Pairwise fun f g => f.clear g.off g.kind.size
  holds : ∀ p b a, c.at p = some b → address w.l p = some a →
    ∀ f ∈ b.fields, Shown w.l h (a + f.off) f.kind f.value
  numbers : ∃ value, (∀ p b a, c.at p = some b → address w.l p = some a →
    ∀ f ∈ b.fields, f.kind = .mpz → f.value = .big (value (a + f.off))) ∧
    Integers w.l h w.room (Live w.l c) value
  frame : ∀ x, (∃ p ∈ w.l.regions, Contains p x) →
    (∀ i b, c.at (.glob i) = some b → ¬ Contains ⟨w.l.place i,b.size⟩ x) → h x = w.start x
  kept : ∀ p b a, c.at p = some b → address w.l p = some a → b.kept = true →
    ∀ x, Contains ⟨a,b.size⟩ x → h x = w.start x

theorem less {c d : Blocks} {s : State} (sim : Sim w c s)
    (old : ∀ {q y}, d.at q = some y → c.at q = some y) (globs : ∀ i, d.at (.glob i) = c.at (.glob i)) :
    Core w d s.heap where
  aligned q y a h := sim.aligned q y a (old h)
  globals i y h := sim.globals i y (old h)
  separate q r x y a b ne hx hy := sim.separate q r x y a b ne (old hx) (old hy)
  inside q y h := sim.inside q y (old h)
  holds q y a h := sim.holds q y a (old h)
  numbers := by
    obtain ⟨value,named,ints⟩ := sim.numbers
    refine ⟨value,fun q y a h => named q y a (old h),integers_stable ints ?_ (fun _ _ _ _ => rfl) (fun _ _ => rfl)⟩
    rintro x ⟨q,y,f,z,now,rest⟩
    exact ⟨q,y,f,z,old now,rest⟩
  frame x inRegion outside := sim.frame x inRegion fun i y h => outside i y ((globs i).trans h)
  kept q y a h := sim.kept q y a (old h)

theorem adds {c d : Blocks} {s : State} (sim : Sim w c s) {p : Place} {new : Area} {a : Nat}
    (now : ∀ q, d.at q = if q = p then some new else c.at q) (at_ : address w.l p = some a)
    (inner : ∀ i, Place.glob i ≠ p) (even : a % new.align = 0) (raw : new.kept = false)
    (free : ∀ q ∈ spans w.l s, apart ⟨a,new.size⟩ q)
    (dark : ∀ x, a ≤ x → x < a + new.size → w.l.arena x = false)
    (bs : List (Option UInt8)) (rel : RawRel w.l ⟨new.size,new.fields⟩ bs) :
    Core w d (put s.heap a bs) := by
  have old : ∀ {q y}, q ≠ p → d.at q = some y → c.at q = some y := by
    intro q y ne h
    rwa [now,if_neg ne] at h
  have here : ∀ {y}, d.at p = some y → y = new := by
    intro y h
    rw [now,if_pos rfl] at h
    exact (Option.some.inj h).symm
  have away : ∀ {q y b}, c.at q = some y → address w.l q = some b → apart ⟨a,new.size⟩ ⟨b,y.size⟩ := by
    intro q y b hy ab
    obtain ⟨r,mem,inside⟩ := inside_live sim hy ab
    have sep := free r mem
    simp only [apart,within,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at sep inside ⊢
    omega
  have far : ∀ x, x < a ∨ a + new.size ≤ x → put s.heap a bs x = s.heap x :=
    fun x out => put_outside _ _ _ _ (by rw [rel.len]; exact out)
  have still : ∀ {q y b}, c.at q = some y → address w.l q = some b → ∀ f ∈ y.fields, ∀ i, i < f.kind.size →
      put s.heap a bs (b + f.off + i) = s.heap (b + f.off + i) := by
    intro q y b hy ab f mem i lt
    have sep := away hy ab
    have small := (sim.inside q y hy).1 f mem
    apply far
    simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
    omega
  have live : ∀ x, Live w.l d x → Live w.l c x := by
    rintro x ⟨q,y,f,z,hy,mem,kind,rest⟩
    by_cases eq : q = p
    · subst eq
      cases here hy
      exact absurd kind (rel.fields f mem).2.1
    · exact ⟨q,y,f,z,old eq hy,mem,kind,rest⟩
  constructor
  · intro q y b hy ab
    by_cases eq : q = p
    · subst eq
      cases here hy
      cases Option.some.inj (at_.symm.trans ab)
      exact even
    · exact sim.aligned q y b (old eq hy) ab
  · exact fun i y hy => sim.globals i y (old (inner i) hy)
  · intro q r x y b e ne hx hy ab ae
    by_cases eq : q = p
    · subst eq
      cases here hx
      cases Option.some.inj (at_.symm.trans ab)
      exact away (old (Ne.symm ne) hy) ae
    · by_cases eq' : r = p
      · subst eq'
        cases here hy
        cases Option.some.inj (at_.symm.trans ae)
        exact apart_symm (away (old eq hx) ab)
      · exact sim.separate q r x y b e ne (old eq hx) (old eq' hy) ab ae
  · intro q y hy
    by_cases eq : q = p
    · subst eq
      cases here hy
      exact ⟨fun f mem => (rel.fields f mem).1,rel.pair⟩
    · exact sim.inside q y (old eq hy)
  · intro q y b hy ab f mem
    by_cases eq : q = p
    · subst eq
      cases here hy
      cases Option.some.inj (at_.symm.trans ab)
      exact (rel.fields f mem).2.2 _ a fun i lt => put_inside _ _ _ (by rw [rel.len]; exact lt)
    · exact shown_move (still (old eq hy) ab f mem) (sim.holds q y b (old eq hy) ab f mem)
  · obtain ⟨value,named,ints⟩ := sim.numbers
    refine ⟨value,?_,integers_stable ints live ?_ ?_⟩
    · intro q y b hy ab f mem kind
      by_cases eq : q = p
      · subst eq
        cases here hy
        exact absurd kind (rel.fields f mem).2.1
      · exact named q y b (old eq hy) ab f mem kind
    · rintro x hx u ⟨lo,hi⟩
      obtain ⟨q,y,f,z,hy,mem,kind,az,rfl⟩ := live x hx
      have h := still hy az f mem (u-(z+f.off)) (by rw [kind]; change _ < 16; simp only at lo hi; omega)
      simp only at lo hi
      rwa [show z+f.off+(u-(z+f.off)) = u by omega] at h
    · intro x inside
      apply far
      apply Classical.byContradiction
      intro no
      have := dark x (by omega) (by omega)
      rw [inside] at this
      cases this
  · intro x inRegion outside
    rw [← sim.frame x inRegion (fun i y hy => outside i y (by rw [now,if_neg (inner i)]; exact hy))]
    apply far
    obtain ⟨r,mem,seen⟩ := inRegion
    have sep := free r (by simp [spans,mem])
    simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
    simp only [Contains] at seen
    omega
  · intro q y b hy ab mark x seen
    by_cases eq : q = p
    · subst eq
      cases here hy
      rw [raw] at mark
      cases mark
    · rw [← sim.kept q y b (old eq hy) ab mark x seen]
      have sep := away (old eq hy) ab
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
      simp only [Contains] at seen
      apply far
      omega

/-- What `fresh` checks. -/
theorem fresh_iff {l : Space} {s : State} {al : Nat} {p : Span} : fresh l s al p = true ↔
    (p.base % al = 0 ∧ p.base + p.size < 2^64) ∧ (∀ q ∈ spans l s, apart p q) ∧
      ∀ x, p.base ≤ x → x < p.base + p.size → l.arena x = false := by
  simp only [fresh,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,Bool.not_eq_true',and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h x lo hi
    have := h (x-p.base) (by omega)
    rwa [show p.base + (x-p.base) = x by omega] at this
  · exact fun h i lt => h _ (by omega) (by omega)

theorem apart_sub {p q : Span} {a n b m : Nat} (sep : apart p q) (lo : p.base ≤ a) (hi : a + n ≤ p.base + p.size)
    (lo' : q.base ≤ b) (hi' : b + m ≤ q.base + q.size) : apart ⟨a,n⟩ ⟨b,m⟩ := by
  simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep ⊢
  omega

/-- An object of the program lies in what was live at entry or in the free heap. -/
theorem heap_home {c : Blocks} {s : State} (sim : Sim w c s) {sb hb : Nat} (room : Roomy w sb hb)
    {q : Nat × Span} (mem : q ∈ s.objs) :
    q.2 ∈ w.held.map Prod.snd ∨ (q.1 < s.asks ∧ q.1 < w.cap ∧ q.2.base = hb + 64*q.1 ∧ q.2.size ≤ 64) := by
  rcases sim.granted q mem with held | ⟨new,small⟩
  · exact .inl (List.mem_map_of_mem held)
  · obtain ⟨b,had,at_,_⟩ := sim.made q mem
    have lt : q.1 < c.objs.length := by
      apply Classical.byContradiction
      intro no
      simp [Blocks.at,List.getElem?_eq_none (Nat.not_lt.mp no)] at had
    rw [← sim.asks] at lt
    have := sim.grown.2
    have cap : q.1 < w.cap := by omega
    exact .inr ⟨lt,cap,(Option.some.inj ((room.grant _ new cap).symm.trans at_)).symm,small⟩

theorem slot_fresh {c : Blocks} {s : State} (sim : Sim w c s) (yes : w.room) (lt : c.slots.length < w.limit)
    {a n al : Nat} (at_ : w.l.slot s.next = some a) (small : n ≤ 16) (div : 16 % al = 0) :
    fresh w.l s al ⟨a,n⟩ = true := by
  obtain ⟨_,sb,hb,room⟩ := yes
  rw [← sim.count] at lt
  have eq := Option.some.inj ((room.slot _ lt).symm.trans at_)
  have := room.top.1
  rw [fresh_iff]
  refine ⟨⟨?_,by simp only; omega⟩,fun q mem => ?_,fun x lo hi => room.arena x (.inl ⟨?_,?_⟩)⟩
  · have base := room.aligned.1
    have d : al ∣ 16 := Nat.dvd_of_mod_eq_zero div
    have e : a % 16 = 0 := by omega
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero e))
  · have area : ∀ p, apart ⟨sb,16*w.limit⟩ p → apart ⟨a,n⟩ p := by
      intro p sep
      exact apart_sub sep (by simp only; omega) (by simp only; omega) (Nat.le_refl _) (Nat.le_refl _)
    simp only [spans,List.mem_append,or_assoc] at mem
    rcases mem with mem | mem | mem
    · exact area q (room.stack q (by simp [mem]))
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      have old := sim.born r hr
      obtain ⟨here,size⟩ := sim.placed r hr
      have same := Option.some.inj ((room.slot r.1 (by omega)).symm.trans here)
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq]
      omega
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      rcases heap_home sim room hr with held | ⟨_,cap,base,size⟩
      · exact area r.2 (room.stack r.2 (List.mem_append.mpr (.inr held)))
      · exact apart_sub room.both (by change sb ≤ a; omega) (by change a + n ≤ sb + 16*w.limit; omega)
          (by change hb ≤ r.2.base; omega) (by change r.2.base + r.2.size ≤ hb + 64*w.cap; omega)
  · simp only at lo ⊢; omega
  · simp only at hi ⊢; omega

theorem carves {c : Blocks} {s : State} (sim : Sim w c s) (lt : c.slots.length < w.limit) {n al a : Nat} (small : n ≤ 16)
    (at_ : w.l.slot s.next = some a) (ok : fresh w.l s al ⟨a,n⟩ = true) :
    Sim w {c with slots := c.slots ++ [some ⟨n,al,[],false⟩]}
      {s with heap := put s.heap a (List.replicate n none), live := (s.next,⟨a,n⟩)::s.live, next := s.next+1} := by
  obtain ⟨⟨even,top⟩,free,dark⟩ := fresh_iff.mp ok
  have here : address w.l (.slot c.slots.length) = some a := by rw [← sim.count]; exact at_
  have core := adds sim (new := ⟨n,al,[],false⟩) (at_slot c ⟨n,al,[],false⟩) here (by simp) even rfl free dark
    (List.replicate n none) ⟨by simp,by simp,List.Pairwise.nil⟩
  have inSpans : ∀ q, q ∈ spans w.l {s with heap := put s.heap a (List.replicate n none), live := (s.next,⟨a,n⟩)::s.live, next := s.next+1} →
      q = ⟨a,n⟩ ∨ q ∈ spans w.l s := by
    intro q mem
    simp only [spans,List.map_cons,List.mem_append,List.mem_cons] at mem ⊢
    rcases mem with (h | h | h) | h <;> simp [h]
  refine {
    count := by simp [sim.count], short := by simpa using lt, asks := sim.asks, grown := sim.grown, slots := ?_, objs := ?_, born := ?_
    made := ?_, positive := sim.positive, placed := ?_, granted := sim.granted, away := ?_, clear := ?_
    aligned := core.aligned, globals := core.globals, separate := core.separate, inside := core.inside
    holds := core.holds, numbers := core.numbers, frame := core.frame, kept := core.kept }
  · intro m y hy
    rw [at_slot] at hy
    split at hy
    · rename_i eq
      cases Option.some.inj hy
      cases Place.slot.inj eq
      exact ⟨a,here,by rw [← sim.count]; exact List.mem_cons_self⟩
    · obtain ⟨b,ab,mem⟩ := sim.slots m y hy
      exact ⟨b,ab,List.mem_cons_of_mem _ mem⟩
  · intro m y hy
    rw [at_slot,if_neg (by simp)] at hy
    exact sim.objs m y hy
  · intro q mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (sim.born q rest)
  · intro q mem
    obtain ⟨b,had,rest⟩ := sim.made q mem
    exact ⟨b,by rw [at_slot,if_neg (by simp)]; exact had,rest⟩
  · intro q mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨at_,small⟩
    · exact sim.placed q rest
  · intro q mem p hp
    simp only [List.cons_append,List.mem_cons] at mem
    rcases mem with rfl | rest
    · exact apart_symm (free p (by simp [spans,hp]))
    · exact sim.away q rest p hp
  · intro q mem
    rcases inSpans q mem with rfl | old
    · exact ⟨top,fun x hit => dark x hit.1 hit.2⟩
    · exact sim.clear q old

theorem at_release {limit cap : Nat} {known : Bool} (c : Blocks) (n : Nat) (q : Place) :
    ((blocks limit cap known).release n c).at q = match q with
      | .slot j => if j < n then c.at (.slot j) else none
      | q => c.at q := by
  cases q with
  | glob i => rfl
  | obj i => rfl
  | slot j =>
    simp only [blocks,Blocks.at]
    by_cases lt : j < n
    · rw [if_pos lt]
      by_cases inside : j < c.slots.length
      · rw [List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt lt]
      · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
    · rw [if_neg lt]
      by_cases short : c.slots.length ≤ j
      · rw [List.getElem?_eq_none (by simp; omega)]
        rfl
      · rw [List.getElem?_append_right (by simp; omega),List.getElem?_replicate]
        split <;> rfl

theorem releases {limit cap : Nat} {known : Bool} {g : Gmp} {c : Blocks} {s : State} (sim : Sim w c s) (n : Nat)
    (le : n ≤ s.next) :
    Sim w ((blocks limit cap known).release n c) ((flat w.l g).release n s) := by
  have old : ∀ {q y}, ((blocks limit cap known).release n c).at q = some y → c.at q = some y := by
    intro q y h
    rw [at_release] at h
    cases q with
    | slot j =>
      simp only at h
      split at h
      · exact h
      · cases h
    | _ => exact h
  have core := less sim old (fun i => at_release c n (.glob i))
  have fewer : ∀ q, q ∈ spans w.l ((flat w.l g).release n s) → q ∈ spans w.l s := by
    intro q mem
    simp only [spans,flat,List.mem_append,List.mem_map,List.mem_filter] at mem ⊢
    rcases mem with (h | ⟨r,⟨h,_⟩,eq⟩) | h
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨r,h,eq⟩)
    · exact .inr h
  refine {
    count := ?_, short := ?_, asks := sim.asks, grown := sim.grown, slots := ?_, objs := fun m y h => sim.objs m y (old h)
    born := fun q mem => sim.born q (List.mem_filter.mp mem).1, made := sim.made, positive := sim.positive
    placed := fun q mem => sim.placed q (List.mem_filter.mp mem).1, granted := sim.granted
    away := ?_, clear := fun q mem => sim.clear q (fewer q mem)
    aligned := core.aligned, globals := core.globals, separate := core.separate, inside := core.inside
    holds := core.holds, numbers := core.numbers, frame := core.frame, kept := core.kept }
  · have := sim.count
    simp only [blocks,flat,List.length_append,List.length_take,List.length_replicate]
    omega
  · have := sim.short
    simp only [blocks,List.length_append,List.length_take,List.length_replicate]
    omega
  · intro j y h
    obtain ⟨a,here,mem⟩ := sim.slots j y (old h)
    rw [at_release] at h
    simp only at h
    split at h
    · rename_i lt
      exact ⟨a,here,List.mem_filter.mpr ⟨mem,decide_eq_true lt⟩⟩
    · cases h
  · intro q mem
    rcases List.mem_append.mp mem with h | h
    · exact sim.away q (List.mem_append.mpr (.inl (List.mem_filter.mp h).1))
    · exact sim.away q (List.mem_append.mpr (.inr h))

/-! ### Accesses -/

def PtrRel (l : Space) (r : Ref) (a : Nat) : Prop := ∃ b, address l r.loc = some b ∧ a = b + r.off

theorem even_mod {b : Area} {r : Ref} {n x : Nat} (even : b.even r n = true) (base : x % b.align = 0) :
    (x + r.off) % n = 0 := by
  simp only [Area.even,Bool.and_eq_true,beq_iff_eq] at even
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add
    (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even.1) (Nat.dvd_of_mod_eq_zero base)) (Nat.dvd_of_mod_eq_zero even.2))

theorem valid_at {c : Blocks} {s : State} (sim : Sim w c s) {r : Ref} {b : Area} {x : Nat}
    (hit : c.at r.loc = some b) (at_ : address w.l r.loc = some x) {n al : Nat} (even : b.even r al = true)
    (fit : r.off + n ≤ b.size) : valid w.l s al (x + r.off) n = true := by
  obtain ⟨q,mem,ok⟩ := inside_live sim hit at_
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.any_eq_true]
  refine ⟨even_mod even (sim.aligned _ _ _ hit at_),q,mem,?_⟩
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  omega

theorem get_ok {c : Blocks} {k : Kind} {r : Ref} {d : Datum} (run : c.get k r = .ok d) :
    ∃ b f, c.at r.loc = some b ∧ f ∈ b.fields ∧ f.off = r.off ∧ f.kind = k ∧ f.value = d ∧
      b.even r k.align = true := by
  unfold Blocks.get at run
  split at run
  · cases run
  · rename_i b hit
    split at run
    · cases run
    · rename_i f found
      cases ok : decide (f.kind = k) && b.even r k.align with
      | false => rw [ok] at run; cases run
      | true =>
        rw [ok] at run
        cases run
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        have off := List.find?_some found
        exact ⟨b,f,hit,List.mem_of_find?_eq_some found,by simpa using off,ok.1,rfl,ok.2⟩

theorem get_quiet (c : Blocks) (k : Kind) (r : Ref) : c.get k r ≠ .error .aborted := by
  unfold Blocks.get
  split
  · simp
  · split
    · simp
    · cases decide (_ = k) && _ <;> simp

/-- A field of a live block, seen from the byte memory. -/
theorem gets {c : Blocks} {s : State} (sim : Sim w c s) {k : Kind} {r : Ref} {d : Datum} {a : Nat}
    (run : c.get k r = .ok d) (rel : PtrRel w.l r a) :
    valid w.l s k.align a k.size = true ∧ Shown w.l s.heap a k d := by
  obtain ⟨b,f,hit,mem,off,rfl,rfl,even⟩ := get_ok run
  obtain ⟨x,at_,rfl⟩ := rel
  have fit := (sim.inside _ b hit).1 f mem
  have shown := sim.holds _ b x hit at_ f mem
  rw [off] at fit shown
  exact ⟨valid_at sim hit at_ even fit,shown⟩

/-- Turn a statement about successful block runs into a simulation step. -/
theorem steps {α β : Type} {r : α → β → Prop} {x : Res α} {y : Res β} (quiet : x ≠ .error .aborted)
    (h : ∀ a, x = .ok a → (∃ b, y = .ok b ∧ r a b) ∨ ∃ e, y = .error e ∧ Refused w e) : Matches w r x y := by
  cases x with
  | error e =>
    cases e with
    | aborted => exact absurd rfl quiet
    | _ => trivial
  | ok a =>
    rcases h a rfl with ⟨b,rfl,rel⟩ | ⟨e,rfl,no⟩
    · exact rel
    · exact no

/-- One field written over old ones. -/
theorem single {l : Space} {k : Kind} {d : Datum} {bs : List UInt8} (len : bs.length = k.size) (ne : k ≠ .mpz)
    (shown : ∀ (h : Heap) a, fetch h a k.size = some bs → Shown l h a k d) :
    RawRel l ⟨k.size,[⟨0,k,d⟩]⟩ (bs.map some) where
  len := by simp [len]
  fields := by
    intro f mem
    cases List.mem_singleton.mp mem
    refine ⟨by simp,ne,fun h a eq => shown h (a+0) ?_⟩
    have base := fetch_put h a bs
    rw [len] at base
    rw [← base]
    refine fetch_move k.size fun i lt => ?_
    rw [put_inside _ _ _ (by simpa [len] using lt)]
    simpa using eq i lt
  pair := List.pairwise_singleton _ _

theorem set_ok {c d : Blocks} {k : Kind} {v : Datum} {r : Ref} (run : c.set k v r = .ok d) :
    ∃ b, c.at r.loc = some b ∧ b.even r k.align = true ∧ r.off + k.size ≤ b.size ∧
      d = c.put (b.lay r.off k.size [⟨r.off,k,v⟩]) r.loc := by
  unfold Blocks.set at run
  split at run
  · cases run
  · rename_i b hit
    cases ok : b.even r k.align && decide (r.off + k.size ≤ b.size) with
    | false => rw [ok] at run; cases run
    | true =>
      rw [ok] at run
      cases run
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨b,hit,ok.1,ok.2,rfl⟩

theorem set_quiet (c : Blocks) (k : Kind) (v : Datum) (r : Ref) : c.set k v r ≠ .error .aborted := by
  unfold Blocks.set
  split
  · simp
  · cases _ && _ <;> simp

theorem sets {c d : Blocks} {s : State} (sim : Sim w c s) {k : Kind} {v : Datum} {r : Ref} {a : Nat}
    (run : c.set k v r = .ok d) (rel : PtrRel w.l r a) {bs : List UInt8} (len : bs.length = k.size)
    (ne : k ≠ .mpz) (shown : ∀ (h : Heap) a, fetch h a k.size = some bs → Shown w.l h a k v) :
    valid w.l s k.align a k.size = true ∧ Sim w d {s with heap := put s.heap a (bs.map some)} := by
  obtain ⟨b,hit,even,fit,rfl⟩ := set_ok run
  obtain ⟨x,at_,rfl⟩ := rel
  exact ⟨valid_at sim hit at_ even fit,
    rewrites sim hit at_ r.off ⟨k.size,[⟨0,k,v⟩]⟩ fit (bs.map some) (single len ne shown)⟩

theorem piece_rel {c : Blocks} {s : State} (sim : Sim w c s) {p : Place} {b : Area} {x : Nat}
    (hit : c.at p = some b) (at_ : address w.l p = some x) (o n : Nat) :
    RawRel w.l (b.piece o n) (SemanticsFlagMemory.grab s.heap (x+o) n) where
  len := grab_length _ _ _
  fields := by
    intro f mem
    simp only [Area.piece,List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,
      Bool.not_eq_true',decide_eq_false_iff_not] at mem
    obtain ⟨g,⟨gm,⟨lo,hi⟩,ne⟩,rfl⟩ := mem
    refine ⟨by simp only [Area.piece]; omega,ne,fun h a eq => ?_⟩
    refine shown_move (fun i lt => ?_) (sim.holds p b x hit at_ g gm)
    simp only at lt ⊢
    have := eq (g.off - o + i) (by simp only [Area.piece]; omega)
    rw [grab_at _ _ _ (by omega)] at this
    rw [show a + (g.off - o) + i = a + (g.off - o + i) by omega,this]
    congr 1
    omega
  pair := by
    simp only [Area.piece]
    rw [List.pairwise_map]
    have pw := (sim.inside p b hit).2
    refine List.Pairwise.imp_of_mem ?_ (pw.sublist List.filter_sublist)
    intro f g fm gm h
    simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at fm gm
    rw [clear_iff] at h ⊢
    simp only
    omega

theorem grabs {c : Blocks} {s : State} (sim : Sim w c s) {al n : Nat} {r : Ref} {a : Nat} {p : Piece}
    (run : c.grab al n r = .ok p) (rel : PtrRel w.l r a) :
    valid w.l s al a n = true ∧ RawRel w.l p (SemanticsFlagMemory.grab s.heap a n) ∧ p.size = n := by
  unfold Blocks.grab at run
  split at run
  · cases run
  · rename_i b hit
    cases ok : b.even r al && decide (r.off + n ≤ b.size) with
    | false => rw [ok] at run; cases run
    | true =>
      rw [ok] at run
      cases run
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨x,at_,rfl⟩ := rel
      exact ⟨valid_at sim hit at_ ok.1 ok.2,piece_rel sim hit at_ r.off n,rfl⟩

theorem grab_quiet (c : Blocks) (al n : Nat) (r : Ref) : c.grab al n r ≠ .error .aborted := by
  unfold Blocks.grab
  split
  · simp
  · cases _ && _ <;> simp

theorem lays {c d : Blocks} {s : State} (sim : Sim w c s) {al : Nat} {r : Ref} {a : Nat} {p : Piece}
    (run : c.lay al p r = .ok d) (rel : PtrRel w.l r a) {bs : List (Option UInt8)} (raw : RawRel w.l p bs) :
    valid w.l s al a p.size = true ∧ Sim w d {s with heap := put s.heap a bs} := by
  unfold Blocks.lay at run
  split at run
  · cases run
  · rename_i b hit
    cases ok : b.even r al && decide (r.off + p.size ≤ b.size) with
    | false => rw [ok] at run; cases run
    | true =>
      rw [ok] at run
      cases run
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨x,at_,rfl⟩ := rel
      exact ⟨valid_at sim hit at_ ok.1 ok.2,rewrites sim hit at_ r.off p ok.2 bs raw⟩

theorem lay_quiet (c : Blocks) (al : Nat) (p : Piece) (r : Ref) : c.lay al p r ≠ .error .aborted := by
  unfold Blocks.lay
  split
  · simp
  · cases _ && _ <;> simp

/-! ### Objects -/

theorem objects {c : Blocks} {s : State} (sim : Sim w c s) {k : Nat} {b : Area} {a : Nat}
    (hit : c.at (.obj k) = some b) (at_ : w.l.grant k = some a) (test : Nat × Span → Bool)
    (yes : test (k,⟨a,b.size⟩) = true) (meets : ∀ q ∈ s.objs, test q = true → ¬ apart ⟨a,b.size⟩ q.2) :
    s.objs.find? test = some (k,⟨a,b.size⟩) := by
  obtain ⟨x,here,mem⟩ := sim.objs k b hit
  cases Option.some.inj (here.symm.trans at_)
  cases found : s.objs.find? test with
  | none => exact absurd yes (by simpa using List.find?_eq_none.mp found _ mem)
  | some q =>
    have qm := List.mem_of_find?_eq_some found
    have qt := List.find?_some found
    obtain ⟨d,had,qa,size⟩ := sim.made q qm
    by_cases eq : q.1 = k
    · obtain ⟨j,p,n⟩ := q
      simp only at eq qa size had
      subst eq
      cases Option.some.inj (at_.symm.trans qa)
      cases Option.some.inj (hit.symm.trans had)
      rw [size]
    · have sep := sim.separate (.obj k) (.obj q.1) b d a q.2.base (by simpa using Ne.symm eq) hit had at_ qa
      rw [← size] at sep
      exact absurd sep (meets q qm qt)

theorem object_at {c : Blocks} {s : State} (sim : Sim w c s) {k : Nat} {b : Area} {a : Nat}
    (hit : c.at (.obj k) = some b) (at_ : w.l.grant k = some a) : object s a = some (k,⟨a,b.size⟩) := by
  refine objects sim hit at_ _ (by simp) fun q qm same sep => ?_
  obtain ⟨x,here,mem⟩ := sim.objs k b hit
  have p1 := sim.positive _ mem
  have p2 := sim.positive q qm
  simp only [beq_iff_eq] at same
  simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
  simp only at p1
  omega

theorem drop_ok {c d : Blocks} {r : Ref} {b : Area} (run : c.drop r = .ok (b,d)) :
    ∃ k, r = ⟨.obj k,0⟩ ∧ c.at (.obj k) = some b ∧ d = {c with objs := c.objs.set k none} := by
  unfold Blocks.drop at run
  split at run
  · rename_i k
    split at run
    · rename_i x hit
      cases run
      exact ⟨k,rfl,hit,rfl⟩
    · cases run
  · cases run

theorem drop_quiet (c : Blocks) (r : Ref) : c.drop r ≠ .error .aborted := by
  unfold Blocks.drop
  split
  · split <;> simp
  · simp

theorem drops {c d : Blocks} {s : State} (sim : Sim w c s) {r : Ref} {b : Area} {a : Nat}
    (run : c.drop r = .ok (b,d)) (rel : PtrRel w.l r a) :
    ∃ t, SemanticsFlagMemory.drop s a = .ok (⟨a,b.size⟩,t) ∧ Sim w d t ∧ t.heap = s.heap ∧ t.next = s.next := by
  obtain ⟨k,rfl,hit,rfl⟩ := drop_ok run
  obtain ⟨x,at_,rfl⟩ := rel
  have at' : w.l.grant k = some a := at_
  refine ⟨{s with objs := s.objs.filter fun x => x.1 != k},
    by rw [SemanticsFlagMemory.drop,object_at sim hit at'],?_,rfl,rfl⟩
  have old : ∀ {q y}, ({c with objs := c.objs.set k none} : Blocks).at q = some y → c.at q = some y ∧ q ≠ .obj k := by
    intro q y h
    rw [at_drop] at h
    split at h
    · cases h
    · rename_i ne; exact ⟨h,ne⟩
  have core := less sim (fun h => (old h).1) (fun i => by rw [at_drop,if_neg (by simp)])
  have few : ∀ q, q ∈ s.objs.filter (fun x => x.1 != k) → q ∈ s.objs ∧ q.1 ≠ k := by
    intro q mem
    simpa using mem
  refine {
    count := sim.count, short := sim.short, asks := by simp [sim.asks], grown := sim.grown, slots := ?_, objs := ?_, born := sim.born
    made := ?_, positive := fun q mem => sim.positive q (few q mem).1, placed := sim.placed
    granted := fun q mem => sim.granted q (few q mem).1, away := ?_, clear := ?_
    aligned := core.aligned, globals := core.globals, separate := core.separate, inside := core.inside
    holds := core.holds, numbers := core.numbers, frame := core.frame, kept := core.kept }
  · exact fun n y h => sim.slots n y (old h).1
  · intro n y h
    obtain ⟨had,ne⟩ := old h
    obtain ⟨z,here,mem⟩ := sim.objs n y had
    exact ⟨z,here,List.mem_filter.mpr ⟨mem,by simpa using ne⟩⟩
  · intro q mem
    obtain ⟨qm,ne⟩ := few q mem
    obtain ⟨d,had,rest⟩ := sim.made q qm
    exact ⟨d,by rw [at_drop,if_neg (by simpa using ne)]; exact had,rest⟩
  · intro q mem
    rcases List.mem_append.mp mem with h | h
    · exact sim.away q (List.mem_append.mpr (.inl h))
    · exact sim.away q (List.mem_append.mpr (.inr (few q h).1))
  · intro q mem
    apply sim.clear q
    simp only [spans,List.mem_append,List.mem_map] at mem ⊢
    rcases mem with h | ⟨r,h,eq⟩
    · exact .inl h
    · exact .inr ⟨r,(few r h).1,eq⟩

theorem heap_fresh {c : Blocks} {s : State} (sim : Sim w c s) (yes : w.room) (lt : c.objs.length < w.cap)
    {a n : Nat} (at_ : w.l.grant s.asks = some a) (small : n ≤ 64) : fresh w.l s 16 ⟨a,n⟩ = true := by
  obtain ⟨_,sb,hb,room⟩ := yes
  rw [← sim.asks] at lt
  have eq := Option.some.inj ((room.grant _ sim.grown.1 lt).symm.trans at_)
  have := room.top.2
  rw [fresh_iff]
  refine ⟨⟨?_,by simp only; omega⟩,fun q mem => ?_,fun x lo hi => room.arena x (.inr ⟨?_,?_⟩)⟩
  · have := room.aligned.2
    change a % 16 = 0
    omega
  · have area : ∀ p, apart ⟨hb,64*w.cap⟩ p → apart ⟨a,n⟩ p := by
      intro p sep
      exact apart_sub sep (by simp only; omega) (by simp only; omega) (Nat.le_refl _) (Nat.le_refl _)
    simp only [spans,List.mem_append,or_assoc] at mem
    rcases mem with mem | mem | mem
    · exact area q (room.heap q (by simp [mem]))
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      have old := sim.born r hr
      obtain ⟨here,size⟩ := sim.placed r hr
      by_cases lt' : r.1 < w.limit
      · have same := Option.some.inj ((room.slot r.1 lt').symm.trans here)
        exact apart_sub (apart_symm room.both) (by change hb ≤ a; omega) (by change a + n ≤ hb + 64*w.cap; omega)
          (by change sb ≤ r.2.base; omega) (by change r.2.base + r.2.size ≤ sb + 16*w.limit; omega)
      · exact absurd (Nat.lt_of_lt_of_le old (by rw [sim.count]; exact sim.short)) lt'
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      rcases heap_home sim room hr with held | ⟨id,cap,base,size⟩
      · exact area r.2 (room.heap r.2 (List.mem_append.mpr (.inr held)))
      · simp only [apart,Bool.or_eq_true,decide_eq_true_eq]
        omega
  · simp only at lo ⊢; omega
  · simp only at hi ⊢; omega

theorem grow_ok {c d : Blocks} {cap n : Nat} {fs : List Field} {r : Ref} (run : c.grow cap n fs = .ok (r,d)) :
    c.objs.length < cap ∧ 0 < n ∧ n ≤ 64 ∧ r = ⟨.obj c.objs.length,0⟩ ∧
      d = {c with objs := c.objs ++ [some ⟨n,16,fs,false⟩]} := by
  unfold Blocks.grow at run
  cases ok : decide (c.objs.length < cap) && decide (0 < n) && decide (n ≤ Blocks.objectLimit) with
  | false => rw [ok] at run; cases run
  | true =>
    rw [ok] at run
    cases run
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2,rfl,rfl⟩

theorem grow_quiet (c : Blocks) (cap n : Nat) (fs : List Field) : c.grow cap n fs ≠ .error .aborted := by
  unfold Blocks.grow
  cases _ && _ && _ <;> simp

/-- A new object whose first bytes are a copied piece. -/
theorem grows {c d : Blocks} {s : State} (sim : Sim w c s) {n : Nat} {p : Piece} {r : Ref}
    (run : c.grow w.cap n p.fields = .ok (r,d)) {bs : List (Option UInt8)} (raw : RawRel w.l p bs)
    (fit : p.size ≤ n) :
    (∃ a t, SemanticsFlagMemory.grow w.l s n bs = .ok (a,t) ∧ PtrRel w.l r a ∧ Sim w d t ∧ t.next = s.next) ∨
      ∃ e, SemanticsFlagMemory.grow w.l s n bs = .error e ∧ Refused w e := by
  obtain ⟨lt,pos,small,rfl,rfl⟩ := grow_ok run
  cases at_ : w.l.grant s.asks with
  | none =>
    refine .inr ⟨.exhausted,by rw [SemanticsFlagMemory.grow,at_],.inl rfl,fun ⟨_,sb,hb,room⟩ => ?_⟩
    rw [room.grant _ sim.grown.1 (by rw [sim.asks]; exact lt)] at at_
    cases at_
  | some a =>
    cases ok : fresh w.l s 16 ⟨a,n⟩ with
    | false =>
      refine .inr ⟨.placement,by simp [SemanticsFlagMemory.grow,at_,ok],.inr rfl,fun yes => ?_⟩
      rw [heap_fresh sim yes lt at_ small] at ok
      cases ok
    | true =>
      obtain ⟨⟨even,top⟩,free,dark⟩ := fresh_iff.mp ok
      have here : address w.l (.obj c.objs.length) = some a := by rw [← sim.asks]; exact at_
      have full : RawRel w.l ⟨n,p.fields⟩ (bs ++ List.replicate (n - bs.length) none) := by
        refine ⟨by simp [raw.len]; omega,fun f mem => ?_,raw.pair⟩
        obtain ⟨ins,ne,shown⟩ := raw.fields f mem
        refine ⟨Nat.le_trans ins fit,ne,fun h x eq => shown h x fun i lt' => ?_⟩
        rw [eq i (by simp only; omega),List.getElem?_append_left (by rw [raw.len]; exact lt')]
      have core := adds sim (new := ⟨n,16,p.fields,false⟩) (at_obj c ⟨n,16,p.fields,false⟩) here (by simp) even rfl free dark
        (bs ++ List.replicate (n - bs.length) none) full
      refine .inl ⟨a,{s with heap := put s.heap a (bs ++ List.replicate (n - bs.length) none)
                             objs := (s.asks,⟨a,n⟩)::s.objs, asks := s.asks + 1},
        by simp only [SemanticsFlagMemory.grow,at_,ok,if_true],⟨a,here,rfl⟩,?_,rfl⟩
      have bound := sim.grown
      have asks := sim.asks
      refine {
        count := sim.count, short := sim.short, asks := by simp [sim.asks]
        grown := ⟨by simp only; omega,by simp only; omega⟩
        slots := ?_, objs := ?_, born := sim.born, made := ?_, positive := ?_, placed := sim.placed, granted := ?_
        away := ?_, clear := ?_
        aligned := core.aligned, globals := core.globals, separate := core.separate, inside := core.inside
        holds := core.holds, numbers := core.numbers, frame := core.frame, kept := core.kept }
      · intro m y hy
        rw [at_obj,if_neg (by simp)] at hy
        exact sim.slots m y hy
      · intro m y hy
        rw [at_obj] at hy
        split at hy
        · rename_i eq
          cases Option.some.inj hy
          cases Place.obj.inj eq
          exact ⟨a,here,by rw [← sim.asks]; exact List.mem_cons_self⟩
        · obtain ⟨b,ab,mem⟩ := sim.objs m y hy
          exact ⟨b,ab,List.mem_cons_of_mem _ mem⟩
      · intro q mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact ⟨⟨n,16,p.fields,false⟩,by rw [at_obj,if_pos (by rw [sim.asks])],at_,rfl⟩
        · obtain ⟨b,had,more⟩ := sim.made q rest
          refine ⟨b,?_,more⟩
          rw [at_obj,if_neg ?_]
          · exact had
          · intro eq
            rw [eq] at had
            simp [Blocks.at] at had
      · intro q mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact pos
        · exact sim.positive q rest
      · intro q mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact .inr ⟨sim.grown.1,small⟩
        · exact sim.granted q rest
      · intro q mem r hr
        simp only [List.mem_append,List.mem_cons] at mem
        rcases mem with h | rfl | h
        · exact sim.away q (List.mem_append.mpr (.inl h)) r hr
        · exact apart_symm (free r (by simp [spans,hr]))
        · exact sim.away q (List.mem_append.mpr (.inr h)) r hr
      · intro q mem
        simp only [spans,List.map_cons,List.mem_append,List.mem_cons] at mem
        rcases mem with h | rfl | h
        · exact sim.clear q (by simp only [spans,List.mem_append]; exact .inl h)
        · exact ⟨top,fun x hit => dark x hit.1 hit.2⟩
        · exact sim.clear q (by simp only [spans,List.mem_append]; exact .inr h)

/-! ### Strings -/

theorem length_rel {c : Blocks} {s : State} (sim : Sim w c s) {p : Place} {b : Area} {x : Nat}
    (hit : c.at p = some b) (at_ : address w.l p = some x) (n o k m : Nat) (run : b.length o n = some k)
    (more : k < m) : SemanticsFlagMemory.length s.heap (x+o) m = some k ∧ o + k + 1 ≤ b.size := by
  induction n generalizing o k m with
  | zero => cases run
  | succ n ih =>
    simp only [Area.length] at run
    split at run
    · rename_i f v found
      have mem := List.mem_of_find?_eq_some found
      have off := List.find?_some found
      simp only [beq_iff_eq] at off
      obtain ⟨bs,got,value,_⟩ := sim.holds p b x hit at_ _ mem
      have fit := (sim.inside p b hit).1 _ mem
      simp only [Kind.size,Ty.size] at fit
      simp only [off] at got fit
      simp only [Ty.size,fetch] at got
      cases here : s.heap (x+o) with
      | none => rw [here] at got; cases got
      | some byte =>
        rw [here] at got
        cases got
        have small := byte.toNat_lt
        have zero : v = 0 ↔ byte = 0 := by
          rw [← value]
          constructor
          · intro h
            have := congrArg BitVec.toNat h
            simp only [join,BitVec.toNat_ofNat,Nat.mul_zero,Nat.add_zero] at this
            apply UInt8.toNat_inj.mp
            change _ = 0
            have z : (0 : Word).toNat = 0 := rfl
            rw [z,Nat.mod_eq_of_lt (by omega)] at this
            exact this
          · rintro rfl
            rfl
        cases m with
        | zero => omega
        | succ m =>
          simp only [SemanticsFlagMemory.length,here]
          by_cases z : v = 0
          · rw [if_pos z] at run
            cases run
            exact ⟨if_pos (zero.mp z),by omega⟩
          · rw [if_neg z] at run
            cases rest : b.length (o+1) n with
            | none => rw [rest] at run; cases run
            | some j =>
              rw [rest] at run
              cases run
              have more' : j + 1 < m + 1 := more
              obtain ⟨len,bound⟩ := ih (o+1) j m rest (by omega)
              rw [if_neg (fun h => z (zero.mpr h)),Nat.add_assoc,len]
              exact ⟨rfl,by change o + (j+1) + 1 ≤ b.size; omega⟩
    · cases run

theorem strlens {c : Blocks} {s : State} (sim : Sim w c s) {r : Ref} {a k : Nat} (run : c.strlen r = .ok k)
    (rel : PtrRel w.l r a) : SemanticsFlagMemory.strlen w.l s a = .ok k := by
  unfold Blocks.strlen at run
  split at run
  · cases run
  · rename_i b hit
    cases len : b.length r.off (b.size - r.off) with
    | none => rw [len] at run; cases run
    | some j =>
      rw [len] at run
      cases run
      obtain ⟨x,at_,rfl⟩ := rel
      obtain ⟨top,_⟩ := block_clear sim hit at_
      have bound := (length_rel sim hit at_ _ r.off k (k+1) len (by omega)).2
      have got := (length_rel sim hit at_ _ r.off k (2^64) len (by omega)).1
      have ok : valid w.l s 1 (x + r.off) (k+1) = true :=
        valid_at sim hit at_ (by simp [Area.even,Nat.mod_one]) (by omega)
      simp only [SemanticsFlagMemory.strlen,got,ok,if_true]

theorem strlen_quiet (c : Blocks) (r : Ref) : c.strlen r ≠ .error .aborted := by
  unfold Blocks.strlen
  split
  · simp
  · cases Area.length _ _ _ <;> simp [need]

/-! ### GMP -/

theorem number_ok {c : Blocks} {r : Ref} {z : Int} (run : c.number r = .ok z) : c.get .mpz r = .ok (.big z) := by
  unfold Blocks.number at run
  cases got : c.get .mpz r with
  | error => rw [got] at run; cases run
  | ok d =>
    rw [got] at run
    cases d with
    | big x => cases run; rfl
    | _ => cases run

theorem number_quiet (c : Blocks) (r : Ref) : c.number r ≠ .error .aborted := by
  unfold Blocks.number
  cases got : c.get .mpz r with
  | error e =>
    intro h
    cases h
    exact get_quiet _ _ _ got
  | ok d => cases d <;> (intro h; cases h)

theorem number_live {c : Blocks} {s : State} (sim : Sim w c s) {r : Ref} {z : Int} {a : Nat}
    (run : c.number r = .ok z) (rel : PtrRel w.l r a) :
    ∃ value, value a = z ∧ (∀ p b a, c.at p = some b → address w.l p = some a →
        ∀ f ∈ b.fields, f.kind = .mpz → f.value = .big (value (a + f.off))) ∧
      Integers w.l s.heap w.room (Live w.l c) value ∧ Live w.l c a := by
  obtain ⟨b,f,hit,mem,off,kind,val,_⟩ := get_ok (number_ok run)
  obtain ⟨x,at_,rfl⟩ := rel
  obtain ⟨value,named,ints⟩ := sim.numbers
  have eq := named _ b x hit at_ f mem kind
  rw [val,off] at eq
  exact ⟨value,(Datum.big.inj eq).symm,named,ints,⟨_,b,f,x,hit,mem,kind,at_,by rw [off]⟩⟩

theorem pair_of {α : Type} {R : α → α → Prop} {xs : List α} (h : xs.Pairwise R) {x y : α}
    (hx : x ∈ xs) (hy : y ∈ xs) (ne : x ≠ y) : R x y ∨ R y x := by
  induction h with
  | nil => cases hx
  | cons first _ ih =>
    rcases List.mem_cons.mp hx with eq | mx
    · rcases List.mem_cons.mp hy with eq' | my
      · exact absurd (eq.trans eq'.symm) ne
      · exact .inl (eq ▸ first _ my)
    · rcases List.mem_cons.mp hy with eq' | my
      · exact .inr (eq' ▸ first _ mx)
      · exact ih mx my

/-- A lawful GMP keeps every ordinary field, because it changes one integer
and the arena only. -/
theorem lawful_keeps {c : Blocks} {s : State} (sim : Sim w c s) {r : Ref} {z : Int} {a : Nat} {k : Heap}
    (run : c.number r = .ok z) (rel : PtrRel w.l r a)
    (frame : ∀ x, ¬ Contains ⟨a,16⟩ x → w.l.arena x = false → k x = s.heap x) :
    (∀ p b y, p ≠ r.loc → c.at p = some b → address w.l p = some y → b.kept = true →
      ∀ x, Contains ⟨y,b.size⟩ x → k x = w.start x) ∧
    (∀ p b y, c.at p = some b → address w.l p = some y → ∀ f ∈ b.fields, Shown w.l k (y + f.off) f.kind f.value) ∧
    (∀ x, (∃ p ∈ w.l.regions, Contains p x) →
      (∀ i b, c.at (.glob i) = some b → ¬ Contains ⟨w.l.place i,b.size⟩ x) → k x = w.start x) := by
  obtain ⟨b,f,hit,mem,off,kind,val,_⟩ := get_ok (number_ok run)
  obtain ⟨x,at_,rfl⟩ := rel
  have fit := (sim.inside _ b hit).1 f mem
  rw [kind,off] at fit
  change r.off + 16 ≤ b.size at fit
  refine ⟨?_,?_,?_⟩
  · intro p d y ne had ay mark u seen
    rw [← sim.kept p d y had ay mark u seen]
    have sep := sim.separate p r.loc d b y x ne had hit ay at_
    simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
    simp only [Contains] at seen
    refine frame u (fun inner => ?_) ((block_clear sim had ay).2 u seen.1 seen.2)
    simp only [Contains] at inner
    omega
  · intro p d y had ay g gm
    by_cases big : g.kind = .mpz
    · rw [big]; trivial
    obtain ⟨_,dark⟩ := block_clear sim had ay
    have small := (sim.inside p d had).1 g gm
    refine shown_move (fun i lt => frame _ ?_ (dark _ (by omega) (by omega))) (sim.holds p d y had ay g gm)
    simp only [Contains]
    by_cases eq : p = r.loc
    · subst eq
      cases Option.some.inj (hit.symm.trans had)
      cases Option.some.inj (at_.symm.trans ay)
      have ne : f ≠ g := fun h => big (h ▸ kind)
      have pw := (sim.inside _ b hit).2
      have sep : f.clear g.off g.kind.size ∨ g.clear f.off f.kind.size := pair_of pw mem gm ne
      rw [clear_iff,clear_iff,kind,off] at sep
      change (r.off + 16 ≤ g.off ∨ g.off + g.kind.size ≤ r.off) ∨ g.off + g.kind.size ≤ r.off ∨ r.off + 16 ≤ g.off at sep
      omega
    · have sep := sim.separate p r.loc d b y x eq had hit ay at_
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
      omega
  · intro u inRegion outside
    rw [← sim.frame u inRegion outside]
    obtain ⟨p,pm,seen⟩ := inRegion
    refine frame u (fun inner => ?_) ((sim.clear p (by simp [spans,pm])).2 u seen)
    simp only [Contains] at inner seen
    cases loc : r.loc with
    | glob i =>
      rw [loc] at hit at_
      cases Option.some.inj at_
      exact outside i b hit ⟨by simp only; omega,by simp only; omega⟩
    | slot n =>
      rw [loc] at hit at_
      obtain ⟨y,here,live⟩ := sim.slots n b hit
      cases Option.some.inj (here.symm.trans at_)
      have sep := sim.away _ (List.mem_append.mpr (.inl live)) p pm
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
      omega
    | obj n =>
      rw [loc] at hit at_
      obtain ⟨y,here,live⟩ := sim.objs n b hit
      cases Option.some.inj (here.symm.trans at_)
      have sep := sim.away _ (List.mem_append.mpr (.inr live)) p pm
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
      omega

theorem reads {c : Blocks} {s : State} (sim : Sim w c s) {r : Ref} {z : Int} {a : Nat} {k : Heap}
    (run : c.number r = .ok z) (rel : PtrRel w.l r a) {value : RuntimeMixed.Heap}
    (named : ∀ p b a, c.at p = some b → address w.l p = some a →
      ∀ f ∈ b.fields, f.kind = .mpz → f.value = .big (value (a + f.off)))
    (ints : Integers w.l k w.room (Live w.l c) value)
    (frame : ∀ x, ¬ Contains ⟨a,0⟩ x → w.l.arena x = false → k x = s.heap x) : Sim w c {s with heap := k} := by
  have none : ∀ x, w.l.arena x = false → k x = s.heap x := fun x => frame x (by simp only [Contains]; omega)
  obtain ⟨_,holds,outer⟩ := lawful_keeps sim run rel (fun x _ => none x)
  refine { sim with holds := holds, numbers := ⟨value,named,ints⟩, frame := outer, kept := ?_ }
  intro p b y had ay mark x seen
  rw [← sim.kept p b y had ay mark x seen]
  exact none x ((block_clear sim had ay).2 x seen.1 seen.2)

theorem renumbers {c d : Blocks} {s : State} (sim : Sim w c s) {r : Ref} {z y : Int} {a : Nat} {k : Heap}
    (run : c.number r = .ok z) (rel : PtrRel w.l r a) (set : c.set .mpz (.big y) r = .ok d)
    {value : RuntimeMixed.Heap}
    (named : ∀ p b a, c.at p = some b → address w.l p = some a →
      ∀ f ∈ b.fields, f.kind = .mpz → f.value = .big (value (a + f.off)))
    (ints : Integers w.l k w.room (Live w.l c) (RuntimeMixed.put value a y))
    (frame : ∀ x, ¬ Contains ⟨a,16⟩ x → w.l.arena x = false → k x = s.heap x) : Sim w d {s with heap := k} := by
  obtain ⟨unmoved,holds,outer⟩ := lawful_keeps sim run rel frame
  obtain ⟨b,f,hit,mem,off,kind,val,_⟩ := get_ok (number_ok run)
  obtain ⟨b₁,hit₁,even,fit,rfl⟩ := set_ok set
  cases Option.some.inj (hit.symm.trans hit₁)
  obtain ⟨x,at_,rfl⟩ := rel
  generalize new : b.lay r.off Kind.mpz.size [⟨r.off,.mpz,.big y⟩] = b'
  have size : b'.size = b.size := by rw [← new]; rfl
  have align : b'.align = b.align := by rw [← new]; rfl
  have fields : ∀ g ∈ b'.fields, g = ⟨r.off,.mpz,.big y⟩ ∨ (g ∈ b.fields ∧ g.clear r.off 16 = true) := by
    intro g gm
    rw [← new] at gm
    simp only [Area.lay,List.singleton_append,List.mem_cons,List.mem_filter] at gm
    exact gm
  have old : ∀ {q z}, (c.put b' r.loc).at q = some z → ∃ u, c.at q = some u ∧ u.size = z.size ∧
      u.align = z.align ∧ (q ≠ r.loc → u = z) ∧ (q = r.loc → z = b' ∧ u = b) := by
    intro q z now
    rw [put_at hit] at now
    split at now
    · rename_i eq
      subst eq
      cases Option.some.inj now
      exact ⟨b,hit,size.symm,align.symm,fun ne => absurd rfl ne,fun _ => ⟨rfl,rfl⟩⟩
    · rename_i ne
      exact ⟨z,now,rfl,rfl,fun _ => rfl,fun eq => absurd eq ne⟩
  -- Every field is the new integer or an old field somewhere else.
  have kept : ∀ {q z u}, (c.put b' r.loc).at q = some z → address w.l q = some u → ∀ g ∈ z.fields,
      (q = r.loc ∧ u = x ∧ g = ⟨r.off,.mpz,.big y⟩) ∨
      ∃ e, c.at q = some e ∧ g ∈ e.fields ∧ (g.kind = .mpz → u + g.off ≠ x + r.off) := by
    intro q z u now az g gm
    obtain ⟨e,had,_,_,other,same⟩ := old now
    by_cases eq : q = r.loc
    · obtain ⟨rfl,rfl⟩ := same eq
      subst eq
      cases Option.some.inj (at_.symm.trans az)
      rcases fields g gm with rfl | ⟨gm,free⟩
      · exact .inl ⟨rfl,rfl,rfl⟩
      · refine .inr ⟨e,had,gm,fun big => ?_⟩
        rw [clear_iff,big] at free
        change g.off + 16 ≤ r.off ∨ _ at free
        omega
    · cases other eq
      refine .inr ⟨z,had,gm,fun big => ?_⟩
      have sep := sim.separate q r.loc z b u x eq had hit az at_
      have small := (sim.inside q z had).1 g gm
      rw [big] at small
      change g.off + 16 ≤ _ at small
      change r.off + 16 ≤ _ at fit
      simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
      omega
  have live : ∀ u, Live w.l (c.put b' r.loc) u → Live w.l c u := by
    rintro u ⟨q,z,g,v,now,gm,big,az,rfl⟩
    rcases kept now az g gm with ⟨rfl,rfl,rfl⟩ | ⟨e,had,em,_⟩
    · exact ⟨r.loc,b,f,v,hit,mem,kind,at_,by simp only [off]⟩
    · exact ⟨q,e,g,v,had,em,big,az,rfl⟩
  have slots : (c.put b' r.loc).slots.length = c.slots.length := by cases r.loc <;> simp [Blocks.put]
  have objs : (c.put b' r.loc).objs.length = c.objs.length := by cases r.loc <;> simp [Blocks.put]
  refine {
    count := sim.count.trans slots.symm, short := slots ▸ sim.short, asks := sim.asks.trans objs.symm
    grown := sim.grown, slots := ?_, objs := ?_, born := sim.born, made := ?_
    positive := sim.positive, placed := sim.placed, granted := sim.granted, away := sim.away, clear := sim.clear
    aligned := ?_, globals := ?_, separate := ?_, inside := ?_, holds := ?_, numbers := ?_, frame := ?_, kept := ?_ }
  · intro n u now
    obtain ⟨e,had,eq,_⟩ := old now
    exact eq ▸ sim.slots n e had
  · intro n u now
    obtain ⟨e,had,eq,_⟩ := old now
    exact eq ▸ sim.objs n e had
  · intro q qm
    obtain ⟨e,had,here,eq⟩ := sim.made q qm
    by_cases same : .obj q.1 = r.loc
    · rw [same] at had
      cases Option.some.inj (had.symm.trans hit)
      exact ⟨b',by rw [put_at hit,if_pos same],here,eq.trans size.symm⟩
    · exact ⟨e,by rw [put_at hit,if_neg same]; exact had,here,eq⟩
  · intro q u v now av
    obtain ⟨e,had,_,eq,_⟩ := old now
    exact eq ▸ sim.aligned q e v had av
  · intro i u now
    obtain ⟨e,had,eq,_⟩ := old now
    exact eq ▸ sim.globals i e had
  · intro p q u v m n ne hu hv am an
    obtain ⟨u',ou,eu,_⟩ := old hu
    obtain ⟨v',ov,ev,_⟩ := old hv
    rw [← eu,← ev]
    exact sim.separate p q u' v' m n ne ou ov am an
  · intro q u now
    obtain ⟨e,had,_,_,other,same⟩ := old now
    by_cases eq : q = r.loc
    · obtain ⟨rfl,rfl⟩ := same eq
      obtain ⟨ins,pw⟩ := sim.inside q e had
      constructor
      · intro g gm
        rw [size]
        rcases fields g gm with rfl | ⟨gm,_⟩
        · exact fit
        · exact ins g gm
      · rw [← new]
        simp only [Area.lay,List.singleton_append]
        rw [List.pairwise_cons]
        refine ⟨fun g gm => ?_,pw.sublist List.filter_sublist⟩
        have free := clear_iff.mp (List.mem_filter.mp gm).2
        rw [clear_iff]
        simp only
        omega
    · cases other eq
      exact sim.inside q u had
  · intro q u v now av g gm
    rcases kept now av g gm with ⟨_,_,rfl⟩ | ⟨e,had,em,_⟩
    · trivial
    · exact holds q e v had av g em
  · refine ⟨RuntimeMixed.put value (x+r.off) y,?_,integers_stable ints live (fun _ _ _ _ => rfl) (fun _ _ => rfl)⟩
    intro q u v now av g gm big
    rcases kept now av g gm with ⟨_,rfl,rfl⟩ | ⟨e,had,em,ne⟩
    · simp [RuntimeMixed.put]
    · rw [named q e v had av g em big]
      simp [RuntimeMixed.put,ne big]
  · intro u inRegion outside
    refine outer u inRegion fun i e he => ?_
    by_cases eq : (Place.glob i) = r.loc
    · rw [eq] at he
      cases Option.some.inj (hit.symm.trans he)
      have h := outside i b' (by rw [put_at hit,if_pos eq])
      rwa [size] at h
    · exact outside i e (by rw [put_at hit,if_neg eq]; exact he)
  · intro q u v now av mark y seen
    obtain ⟨e,had,_,_,other,same⟩ := old now
    by_cases eq : q = r.loc
    · obtain ⟨rfl,_⟩ := same eq
      rw [← new] at mark
      cases mark
    · cases other eq
      exact unmoved q u v eq had av mark y seen

/-! ### Calls to the environment -/

inductive ValRel (l : Space) : Val Ref → Val Nat → Prop
  | int (v : Word) : ValRel l (.int v) (.int v)
  | ptr {r : Ref} {a : Nat} (h : PtrRel l r a) : ValRel l (.ptr r) (.ptr a)

inductive ItemRel (l : Space) : Item Ref Piece → Item Nat (List (Option UInt8)) → Prop
  | val {v : Val Ref} {u : Val Nat} (h : ValRel l v u) : ItemRel l (.val v) (.val u)
  | raw {p : Piece} {bs : List (Option UInt8)} (h : RawRel l p bs) : ItemRel l (.raw p) (.raw bs)

inductive Items (l : Space) : List (Item Ref Piece) → List (Item Nat (List (Option UInt8))) → Prop
  | nil : Items l [] []
  | cons {x y xs ys} (h : ItemRel l x y) (t : Items l xs ys) : Items l (x::xs) (y::ys)

/-- Equal results, related memories and no lost slot. -/
def Out (w : Setup) (n : Nat) (x : Option (Val Ref) × Blocks) (y : Option (Val Nat) × State) : Prop :=
  Option.Rel (ValRel w.l) x.1 y.1 ∧ Sim w x.2 y.2 ∧ n ≤ y.2.next

theorem bind_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a,rfl,h⟩

theorem bind_quiet {α β : Type} {x : Res α} {f : α → Res β} (h : x ≠ .error .aborted)
    (k : ∀ a, f a ≠ .error .aborted) : (x >>= f) ≠ .error .aborted := by
  cases x with
  | error e => intro no; cases no; exact h rfl
  | ok a => exact k a

theorem ran {α β : Type} {r : α → β → Prop} {x : Res α} {y : Res β} (quiet : x ≠ .error .aborted)
    (h : ∀ a, x = .ok a → Matches w r (.ok a) y) : Matches w r x y := by
  cases x with
  | error e =>
    cases e with
    | aborted => exact absurd rfl quiet
    | _ => trivial
  | ok a => exact h a rfl

theorem set_align {c d : Blocks} {k : Kind} {v : Datum} {r : Ref} {a : Nat} {s : State} (sim : Sim w c s)
    (run : c.set k v r = .ok d) (rel : PtrRel w.l r a) : valid w.l s k.align a k.size = true := by
  obtain ⟨b,hit,even,fit,_⟩ := set_ok run
  obtain ⟨x,at_,rfl⟩ := rel
  exact valid_at sim hit at_ even fit

theorem frees {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} {r : Ref} {a : Nat} (rel : PtrRel w.l r a) :
    Matches w (Out w s.next) (c.extern w.cap w.l.known "free" [.val (.ptr r)])
      (SemanticsFlagMemory.extern w.l g s "free" [.val (.ptr a)]) := by
  change Matches w (Out w s.next) (c.free r) (do let (_,s) ← SemanticsFlagMemory.drop s a; .ok (none,s))
  refine ran (bind_quiet (drop_quiet _ _) fun _ => by simp) fun x run => ?_
  obtain ⟨⟨b,d⟩,got,eq⟩ := bind_ok run
  cases eq
  obtain ⟨t,ok,sim',_,next⟩ := drops sim got rel
  rw [ok]
  exact ⟨.none,sim',Nat.le_of_eq next.symm⟩

theorem mallocs {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} (n : Word) :
    Matches w (Out w s.next) (c.extern w.cap w.l.known "malloc" [.val (.int n)])
      (SemanticsFlagMemory.extern w.l g s "malloc" [.val (.int n)]) := by
  change Matches w (Out w s.next) (c.malloc w.cap n)
    (do let (a,s) ← SemanticsFlagMemory.grow w.l s n.toNat []; .ok (some (Val.ptr a),s))
  refine ran (bind_quiet (grow_quiet _ _ _ _) fun _ => by simp) fun x run => ?_
  obtain ⟨⟨r,d⟩,got,eq⟩ := bind_ok run
  cases eq
  rcases grows sim (p := ⟨0,[]⟩) (bs := []) got ⟨rfl,by simp,List.Pairwise.nil⟩ (Nat.zero_le _) with
    ⟨a,t,ok,rel,sim',next⟩ | ⟨e,ok,no⟩
  · rw [ok]
    exact ⟨.some (.ptr rel),sim',Nat.le_of_eq next.symm⟩
  · rw [ok]
    exact no

theorem reallocs {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} {r : Ref} {a : Nat} (rel : PtrRel w.l r a)
    (n : Word) : Matches w (Out w s.next) (c.extern w.cap w.l.known "realloc" [.val (.ptr r),.val (.int n)])
      (SemanticsFlagMemory.extern w.l g s "realloc" [.val (.ptr a),.val (.int n)]) := by
  change Matches w (Out w s.next) (c.realloc w.cap r n) (do
    let (q,t) ← SemanticsFlagMemory.drop s a
    let (b,s) ← SemanticsFlagMemory.grow w.l t n.toNat (SemanticsFlagMemory.grab s.heap a (min q.size n.toNat))
    .ok (some (Val.ptr b),s))
  refine ran (bind_quiet (drop_quiet _ _) fun _ => bind_quiet (grow_quiet _ _ _ _) fun _ => by simp) fun x run => ?_
  obtain ⟨⟨b,d⟩,got,run⟩ := bind_ok run
  obtain ⟨⟨q,d'⟩,made,eq⟩ := bind_ok run
  cases eq
  obtain ⟨t,ok,sim',heap,next⟩ := drops sim got rel
  obtain ⟨k,rfl,hit,_⟩ := drop_ok got
  obtain ⟨y,at_,eq⟩ := rel
  cases (show a = y from eq)
  rw [ok]
  change Matches w (Out w s.next) _ (SemanticsFlagMemory.grow w.l t n.toNat
    (SemanticsFlagMemory.grab s.heap (a+0) (min b.size n.toNat)) >>= _)
  rcases grows sim' made (piece_rel sim hit at_ 0 (min b.size n.toNat)) (Nat.min_le_right _ _) with
    ⟨a,u,ok,rel,sim'',next'⟩ | ⟨e,ok,no⟩
  · rw [ok]
    exact ⟨.some (.ptr rel),sim'',Nat.le_of_eq (next'.trans next).symm⟩
  · rw [ok]
    exact no

theorem lengths {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} {r : Ref} {a : Nat} (rel : PtrRel w.l r a) :
    Matches w (Out w s.next) (c.extern w.cap w.l.known "strlen" [.val (.ptr r)])
      (SemanticsFlagMemory.extern w.l g s "strlen" [.val (.ptr a)]) := by
  change Matches w (Out w s.next) (do let n ← c.strlen r; .ok (some (Val.int (BitVec.ofNat 64 n)),c))
    (do let n ← SemanticsFlagMemory.strlen w.l s a; .ok (some (Val.int (BitVec.ofNat 64 n)),s))
  refine ran (bind_quiet (strlen_quiet _ _) fun _ => by simp) fun x run => ?_
  obtain ⟨n,got,eq⟩ := bind_ok run
  cases eq
  rw [strlens sim got rel]
  exact ⟨.some (.int _),sim,Nat.le_refl _⟩

theorem copies {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} {d r : Ref} {b a : Nat}
    (to : PtrRel w.l d b) (rel : PtrRel w.l r a) (n : Word) :
    Matches w (Out w s.next) (c.extern w.cap w.l.known "__strcpy_chk" [.val (.ptr d),.val (.ptr r),.val (.int n)])
      (SemanticsFlagMemory.extern w.l g s "__strcpy_chk" [.val (.ptr b),.val (.ptr a),.val (.int n)]) := by
  change Matches w (Out w s.next) (c.strcpy d r n) (do
    let k ← SemanticsFlagMemory.strlen w.l s a
    if k < n.toNat ∧ valid w.l s 1 b (k+1) = true ∧ apart ⟨b,k+1⟩ ⟨a,k+1⟩ = true then
      .ok (some (Val.ptr b),{s with heap := put s.heap b (SemanticsFlagMemory.grab s.heap a (k+1))})
    else .error .undefined)
  refine ran (bind_quiet (strlen_quiet _ _) fun k => ?_) fun x run => ?_
  · cases decide (k < n.toNat) && !decide (d.loc = r.loc) with
    | false => simp
    | true => exact bind_quiet (grab_quiet _ _ _ _) fun _ => bind_quiet (lay_quiet _ _ _ _) fun _ => by simp
  obtain ⟨k,len,run⟩ := bind_ok run
  cases ok : decide (k < n.toNat) && !decide (d.loc = r.loc) with
  | false => rw [ok] at run; cases run
  | true =>
    rw [ok] at run
    obtain ⟨p,took,run⟩ := bind_ok (show (c.grab 1 (k+1) r >>= _) = _ from run)
    obtain ⟨c',laid,eq⟩ := bind_ok run
    cases eq
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at ok
    obtain ⟨_,raw,size⟩ := grabs sim took rel
    obtain ⟨room,sim'⟩ := lays sim laid to raw
    rw [size] at room
    have sep : apart ⟨b,k+1⟩ ⟨a,k+1⟩ = true := by
      unfold Blocks.lay at laid
      unfold Blocks.grab at took
      cases hd : c.at d.loc with
      | none => rw [hd] at laid; cases laid
      | some x =>
        cases hr : c.at r.loc with
        | none => rw [hr] at took; cases took
        | some y =>
          rw [hd] at laid
          rw [hr] at took
          simp only at laid took
          cases fd : x.even d 1 && decide (d.off + p.size ≤ x.size) with
          | false => rw [fd] at laid; cases laid
          | true =>
            cases fr : y.even r 1 && decide (r.off + (k+1) ≤ y.size) with
            | false => rw [fr] at took; cases took
            | true =>
              simp only [Bool.and_eq_true,decide_eq_true_eq] at fd fr
              obtain ⟨u,au,rfl⟩ := to
              obtain ⟨v,av,rfl⟩ := rel
              have := sim.separate d.loc r.loc x y u v ok.2 hd hr au av
              rw [size] at fd
              exact apart_sub this (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega)
    rw [strlens sim len rel]
    change Matches w (Out w s.next) _ (if _ then _ else _)
    rw [if_pos ⟨ok.1,room,sep⟩]
    exact ⟨.some (.ptr to),sim',Nat.le_refl _⟩

theorem sizes {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} {r : Ref} {a : Nat} (rel : PtrRel w.l r a)
    (x y z : Word) : Matches w (Out w s.next)
      (c.extern w.cap w.l.known "llvm.objectsize.i64.p0" [.val (.ptr r),.val (.int x),.val (.int y),.val (.int z)])
      (SemanticsFlagMemory.extern w.l g s "llvm.objectsize.i64.p0"
        [.val (.ptr a),.val (.int x),.val (.int y),.val (.int z)]) := by
  change Matches w (Out w s.next) (do let n ← c.objectsize w.l.known r; .ok (some (Val.int n),c))
    (.ok (some (Val.int (if w.l.known then remaining s a else BitVec.allOnes 64)),s))
  unfold Blocks.objectsize
  cases known : w.l.known with
  | false => exact ⟨.some (.int _),sim,Nat.le_refl _⟩
  | true =>
    obtain ⟨r,o⟩ := r
    cases r with
    | glob i => trivial
    | slot i => trivial
    | obj k =>
      simp only [cond_true,if_true]
      cases hit : c.at (.obj k) with
      | none => trivial
      | some b =>
        simp only
        by_cases lt : o < b.size
        · rw [if_pos lt]
          obtain ⟨v,at_,rfl⟩ := rel
          have at' : w.l.grant k = some v := at_
          have find := objects sim hit at' (fun q => within q.2 (v+o) 1)
            (by simp only [within,Bool.and_eq_true,decide_eq_true_eq]; omega) fun q _ yes sep => by
              simp only [within,Bool.and_eq_true,decide_eq_true_eq] at yes
              simp only [apart,Bool.or_eq_true,decide_eq_true_eq] at sep
              omega
          have eq : remaining s (v+o) = BitVec.ofNat 64 (b.size - o) := by
            unfold remaining
            rw [find]
            simp only
            congr 1
            omega
          rw [eq]
          exact ⟨.some (.int _),sim,Nat.le_refl _⟩
        · rw [if_neg lt]
          trivial

theorem gets_ui {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} (law : Lawful w.l g) {r : Ref} {a : Nat}
    (rel : PtrRel w.l r a) :
    Matches w (Out w s.next) (c.extern w.cap w.l.known "__gmpz_get_ui" [.val (.ptr r)])
      (SemanticsFlagMemory.extern w.l g s "__gmpz_get_ui" [.val (.ptr a)]) := by
  change Matches w (Out w s.next) (do let z ← c.number r; .ok (some (Val.int (RuntimeMixed.getUi z)),c))
    (do let (v,h) ← g.run "__gmpz_get_ui" [.ptr a] s.heap; .ok (v.map Val.int,{s with heap := h}))
  refine ran (bind_quiet (number_quiet _ _) fun _ => by simp) fun x run => ?_
  obtain ⟨z,got,eq⟩ := bind_ok run
  cases eq
  obtain ⟨value,eq,named,ints,live⟩ := number_live sim got rel
  rcases law value _ _ a _ _ _ (.get_ui a) s.heap w.room _ ints live with ⟨k,ok,ints',frame⟩ | ⟨ok,no⟩
  · rw [ok]
    exact ⟨eq ▸ .some (.int _),reads sim got rel named ints' frame,Nat.le_refl _⟩
  · rw [ok]
    exact ⟨.inl rfl,no⟩

theorem assigns {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} (law : Lawful w.l g) {r : Ref} {a : Nat}
    (rel : PtrRel w.l r a) (name : String) (n : Word) (y : Int)
    (rule : ∀ value, Contract value name [.ptr a,.int n] a 16 none (RuntimeMixed.put value a y)) :
    Matches w (Out w s.next) (c.assign r y)
      (do let (v,h) ← g.run name [.ptr a,.int n] s.heap; .ok (v.map Val.int,{s with heap := h})) := by
  refine ran (bind_quiet (number_quiet _ _) fun _ => bind_quiet (set_quiet _ _ _ _) fun _ => by simp) fun x run => ?_
  obtain ⟨z,got,run⟩ := bind_ok run
  obtain ⟨d,set,eq⟩ := bind_ok run
  cases eq
  obtain ⟨value,_,named,ints,live⟩ := number_live sim got rel
  rcases law value _ _ a _ _ _ (rule value) s.heap w.room _ ints live with ⟨k,ok,ints',frame⟩ | ⟨ok,no⟩
  · rw [ok]
    exact ⟨.none,renumbers sim got rel set named ints' frame,Nat.le_refl _⟩
  · rw [ok]
    exact ⟨.inl rfl,no⟩

theorem externs {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} (law : Lawful w.l g) (name : String)
    {xs : List (Item Ref Piece)} {ys : List (Item Nat (List (Option UInt8)))} (rel : Items w.l xs ys) :
    Matches w (Out w s.next) (c.extern w.cap w.l.known name xs) (SemanticsFlagMemory.extern w.l g s name ys) := by
  have other : ∀ (y : Res (Option (Val Nat) × State)), Matches w (Out w s.next) (.error .undefined) y :=
    fun _ => trivial
  cases rel with
  | nil => exact other _
  | cons h₁ t₁ =>
    cases h₁ with
    | raw => exact other _
    | val v₁ =>
      cases t₁ with
      | nil =>
        cases v₁ with
        | int n =>
          by_cases eq : name = "malloc"
          · subst eq; exact mallocs sim n
          · simp only [Blocks.extern,beq_eq_false_iff_ne.mpr eq,cond_false]; exact other _
        | ptr p =>
          by_cases eq : name = "free"
          · subst eq; exact frees sim p
          by_cases eq' : name = "strlen"
          · subst eq'; exact lengths sim p
          by_cases eq'' : name = "__gmpz_get_ui"
          · subst eq''; exact gets_ui sim law p
          simp only [Blocks.extern,beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr eq',
            beq_eq_false_iff_ne.mpr eq'',cond_false]
          exact other _
      | cons h₂ t₂ =>
        cases h₂ with
        | raw => cases v₁ <;> exact other _
        | val v₂ =>
          cases t₂ with
          | nil =>
            cases v₁ with
            | int => cases v₂ <;> exact other _
            | ptr p =>
              cases v₂ with
              | ptr => exact other _
              | int n =>
                by_cases eq : name = "realloc"
                · subst eq; exact reallocs sim p n
                by_cases eq' : name = "__gmpz_set_ui"
                · subst eq'; exact assigns sim law p _ n _ fun _ => .set_ui _ _
                by_cases eq'' : name = "__gmpz_set_si"
                · subst eq''; exact assigns sim law p _ n _ fun _ => .set_si _ _
                simp only [Blocks.extern,beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr eq',
                  beq_eq_false_iff_ne.mpr eq'',cond_false]
                exact other _
          | cons h₃ t₃ =>
            cases h₃ with
            | raw => cases v₁ <;> cases v₂ <;> exact other _
            | val v₃ =>
              cases t₃ with
              | nil =>
                cases v₁ with
                | int => cases v₂ <;> cases v₃ <;> exact other _
                | ptr p =>
                  cases v₂ with
                  | int => cases v₃ <;> exact other _
                  | ptr q =>
                    cases v₃ with
                    | ptr => exact other _
                    | int n =>
                      by_cases eq : name = "__strcpy_chk"
                      · subst eq; exact copies sim p q n
                      · simp only [Blocks.extern,beq_eq_false_iff_ne.mpr eq,cond_false]; exact other _
              | cons h₄ t₄ =>
                cases h₄ with
                | raw => cases v₁ <;> cases v₂ <;> cases v₃ <;> exact other _
                | val v₄ =>
                  cases t₄ with
                  | cons => cases v₁ <;> cases v₂ <;> cases v₃ <;> cases v₄ <;> exact other _
                  | nil =>
                    cases v₁ with
                    | int => cases v₂ <;> cases v₃ <;> cases v₄ <;> exact other _
                    | ptr p =>
                      cases v₂ with
                      | ptr => cases v₃ <;> cases v₄ <;> exact other _
                      | int x =>
                        cases v₃ with
                        | ptr => cases v₄ <;> exact other _
                        | int y =>
                          cases v₄ with
                          | ptr => exact other _
                          | int z =>
                            by_cases eq : name = "llvm.objectsize.i64.p0"
                            · subst eq; exact sizes sim p x y z
                            · simp only [Blocks.extern,beq_eq_false_iff_ne.mpr eq,cond_false]; exact other _

/-! ### Accesses of the program -/

theorem loads {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} (t : Ty) {r : Ref} {a : Nat}
    (rel : PtrRel w.l r a) :
    Matches w Eq ((blocks w.limit w.cap w.l.known).load t r c) ((flat w.l g).load t a s) := by
  refine ran (x := (c.get (.int t) r >>= _)) (bind_quiet (get_quiet _ _ _) fun d => by cases d <;> simp) fun x run => ?_
  obtain ⟨d,got,eq⟩ := bind_ok run
  obtain ⟨ok,shown⟩ := gets sim got rel
  change valid w.l s t.size a t.size = true at ok
  cases d with
  | word v =>
    cases eq
    obtain ⟨bs,here,value,small⟩ := shown
    change Matches w _ _ (if valid w.l s t.size a t.size = true then _ else _)
    rw [if_pos ok]
    simp only [here]
    rw [if_neg (fun h => by have := small h.1; omega)]
    exact value.symm
  | _ => cases eq

theorem stores {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} (t : Ty) {r : Ref} {a : Nat}
    (rel : PtrRel w.l r a) (v : Word) :
    Matches w (fun x y => Sim w x y ∧ s.next ≤ y.next)
      ((blocks w.limit w.cap w.l.known).store t r v c) ((flat w.l g).store t a v s) := by
  refine ran (x := c.set (.int t) (.word (t.norm v)) r) (set_quiet _ _ _ _) fun d run => ?_
  have back : ∀ x : Word, join (split t.size x.toNat) = x.toNat % 256^t.size := fun x => join_split _ _
  obtain ⟨ok,sim'⟩ := sets sim run rel (bs := split t.size (t.norm v).toNat) (split_length _ _) (by simp)
    fun h a got => ⟨_,got,by rw [back]; exact norm_size t v,fun one => by
      subst one
      rw [back]
      simp only [Ty.norm,Ty.size,BitVec.toNat_ofNat]
      omega⟩
  change valid w.l s t.size a t.size = true at ok
  change Matches w _ _ (if valid w.l s t.size a t.size = true then _ else _)
  rw [if_pos ok]
  exact ⟨sim',Nat.le_refl _⟩

theorem rooms {c : Blocks} {s : State} (sim : Sim w c s) {n al : Nat} (small : n ≤ 16) (div : 16 % al = 0) :
    Matches w (fun (x : Ref × Blocks) (y : Nat × State) => PtrRel w.l x.1 y.1 ∧ Sim w x.2 y.2 ∧ s.next ≤ y.2.next)
      (if c.slots.length < w.limit then
        .ok (⟨.slot c.slots.length,0⟩,{c with slots := c.slots ++ [some ⟨n,al,[],false⟩]})
      else .error .exhausted)
      (match w.l.slot s.next with
      | none => .error .exhausted
      | some a =>
        if fresh w.l s al ⟨a,n⟩ then
          .ok (a,{s with heap := put s.heap a (List.replicate n none)
                         live := (s.next,⟨a,n⟩)::s.live, next := s.next + 1})
        else .error .placement) := by
  by_cases lt : c.slots.length < w.limit
  case neg => rw [if_neg lt]; trivial
  rw [if_pos lt]
  cases at_ : w.l.slot s.next with
  | none =>
    refine ⟨.inl rfl,fun ⟨_,sb,hb,room⟩ => ?_⟩
    rw [room.slot _ (by rw [sim.count]; exact lt)] at at_
    cases at_
  | some a =>
    cases ok : fresh w.l s al ⟨a,n⟩ with
    | false =>
      simp only [ok]
      refine ⟨.inr rfl,fun yes => ?_⟩
      rw [slot_fresh sim yes lt at_ small div] at ok
      cases ok
    | true =>
      simp only [ok,if_true]
      refine ⟨⟨a,?_,rfl⟩,carves sim lt small at_ ok,Nat.le_succ _⟩
      change w.l.slot c.slots.length = some a
      rw [← sim.count]
      exact at_

theorem loadps {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} {r : Ref} {a : Nat} (rel : PtrRel w.l r a) :
    Matches w (PtrRel w.l) ((blocks w.limit w.cap w.l.known).loadp r c) ((flat w.l g).loadp a s) := by
  refine ran (x := (c.get .ptr r >>= _)) (bind_quiet (get_quiet _ _ _) fun d => by cases d <;> simp) fun x run => ?_
  obtain ⟨d,got,eq⟩ := bind_ok run
  obtain ⟨ok,shown⟩ := gets sim got rel
  change valid w.l s 8 a 8 = true at ok
  cases d with
  | ref q =>
    cases eq
    obtain ⟨b,bs,at_,here,value⟩ := shown
    change Matches w _ _ (if valid w.l s 8 a 8 = true then _ else _)
    rw [if_pos ok]
    simp only [here]
    exact ⟨b,at_,value⟩
  | _ => cases eq

theorem storeps {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} {r q : Ref} {a v : Nat}
    (rel : PtrRel w.l r a) (to : PtrRel w.l q v) :
    Matches w (fun x y => Sim w x y ∧ s.next ≤ y.next)
      ((blocks w.limit w.cap w.l.known).storep r q c) ((flat w.l g).storep a v s) := by
  simp only [blocks]
  cases hit : c.at q.loc with
  | none => trivial
  | some b =>
    simp only
    cases low : q.off == 0 || decide (q.off ≤ b.size) with
    | false => trivial
    | true =>
      simp only [cond_true]
      refine ran (set_quiet _ _ _ _) fun d run => ?_
      obtain ⟨x,at_,rfl⟩ := to
      obtain ⟨top,_⟩ := block_clear sim hit at_
      have small : x + q.off < 2^64 := by
        simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at low
        omega
      obtain ⟨ok,sim'⟩ := sets sim run rel (bs := split 8 (x + q.off)) (split_length _ _) (by simp)
        fun h a got => ⟨x,_,at_,got,by rw [join_split]; exact Nat.mod_eq_of_lt small⟩
      change valid w.l s 8 a 8 = true at ok
      change Matches w _ _ (if valid w.l s 8 a 8 = true then _ else _)
      rw [if_pos ok]
      exact ⟨sim',Nat.le_refl _⟩

theorem takes {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} (n : Nat) {r : Ref} {a : Nat}
    (rel : PtrRel w.l r a) :
    Matches w (RawRel w.l) ((blocks w.limit w.cap w.l.known).take n r c) ((flat w.l g).take n a s) := by
  refine ran (x := c.grab 8 n r) (grab_quiet _ _ _ _) fun p run => ?_
  obtain ⟨ok,raw,_⟩ := grabs sim run rel
  change Matches w _ _ (if valid w.l s 8 a n = true then _ else _)
  rw [if_pos ok]
  exact raw

theorem gives {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} (n : Nat) {p : Piece}
    {bs : List (Option UInt8)} (raw : RawRel w.l p bs) {r : Ref} {a : Nat} (rel : PtrRel w.l r a) :
    Matches w (fun x y => Sim w x y ∧ s.next ≤ y.next)
      ((blocks w.limit w.cap w.l.known).give n p r c) ((flat w.l g).give n bs a s) := by
  simp only [blocks]
  cases eq : p.size == n with
  | false => trivial
  | true =>
    simp only [cond_true]
    refine ran (lay_quiet _ _ _ _) fun d run => ?_
    obtain ⟨ok,sim'⟩ := lays sim run rel raw
    rw [beq_iff_eq] at eq
    rw [eq] at ok
    change Matches w _ _ (if valid w.l s 8 a n = true ∧ bs.length = n then _ else _)
    rw [if_pos ⟨ok,raw.len.trans eq⟩]
    exact ⟨sim',Nat.le_refl _⟩

theorem shifts {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} {r : Ref} {a : Nat} (rel : PtrRel w.l r a)
    (v : Word) :
    Matches w (PtrRel w.l) ((blocks w.limit w.cap w.l.known).shift r v c) ((flat w.l g).shift a v s) := by
  simp only [blocks]
  cases hit : c.at r.loc with
  | none => trivial
  | some b =>
    simp only
    cases ok : decide (v.toNat < 2^63) && decide (r.off + v.toNat ≤ b.size) with
    | false => trivial
    | true =>
      simp only [cond_true]
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨x,at_,rfl⟩ := rel
      obtain ⟨q,mem,inside⟩ := inside_live sim hit at_
      have sign : v.toInt = (v.toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]
        rw [if_pos (by omega)]
      have sum : (((x + r.off : Nat) : Int) + v.toInt).toNat = x + r.off + v.toNat := by rw [sign]; omega
      have both : (spans w.l s).any (fun q => within q (x + r.off) 0 && within q (x + r.off + v.toNat) 0) = true := by
        rw [List.any_eq_true]
        refine ⟨q,mem,?_⟩
        simp only [within,Bool.and_eq_true,decide_eq_true_eq] at inside ⊢
        omega
      have pos : 0 ≤ ((x + r.off : Nat) : Int) + v.toInt := by rw [sign]; omega
      simp only [flat]
      rw [sum,if_pos ⟨pos,both⟩]
      exact ⟨x,at_,Nat.add_assoc _ _ _⟩

theorem aligneds {c : Blocks} {s : State} (sim : Sim w c s) {g : Gmp} (n : Nat) {r : Ref} {a : Nat}
    (rel : PtrRel w.l r a) :
    Matches w (fun _ _ => True) ((blocks w.limit w.cap w.l.known).aligned n r c) ((flat w.l g).aligned n a s) := by
  simp only [blocks]
  cases hit : c.at r.loc with
  | none => trivial
  | some b =>
    simp only
    cases even : b.even r n with
    | false => trivial
    | true =>
      obtain ⟨x,at_,rfl⟩ := rel
      change Matches w _ (.ok ()) (if (x + r.off) % n = 0 then _ else _)
      rw [if_pos (even_mod even (sim.aligned _ _ _ hit at_))]
      exact True.intro

/-! ### Registers -/

structure FileRel (l : Space) (e : Regfile Ref Piece) (k : Regfile Nat (List (Option UInt8))) : Prop where
  vals : ∀ n, Option.Rel (ValRel l) (e.vals n) (k.vals n)
  raws : ∀ n, Option.Rel (RawRel l) (e.raws n) (k.raws n)

theorem FileRel.set {l : Space} {e : Regfile Ref Piece} {k : Regfile Nat (List (Option UInt8))}
    (h : FileRel l e k) (d : Nat) {v : Val Ref} {u : Val Nat} (r : ValRel l v u) :
    FileRel l (e.set d v) (k.set d u) where
  vals n := by
    simp only [Regfile.set,Env.set]
    cases n.beq d with
    | true => exact .some r
    | false => exact h.vals n
  raws := h.raws

theorem needs {α β : Type} {r : α → β → Prop} {x : Option α} {y : Option β} (h : Option.Rel r x y) :
    Matches w r (need x) (need y) := by
  cases h with
  | none => trivial
  | some h => exact h

section Registers
variable {e : Env Ref} {k : Env Nat} {g : Gmp}

theorem operands (h : ∀ n, Option.Rel (ValRel w.l) (e n) (k n)) (x : Operand) :
    Matches w (ValRel w.l) (operand (blocks w.limit w.cap w.l.known).toMemory e x) (operand (flat w.l g).toMemory k x) := by
  cases x with
  | reg n => exact needs (h n)
  | lit v => exact .int v
  | cell i => exact .ptr ⟨_,rfl,rfl⟩

theorem integers (h : ∀ n, Option.Rel (ValRel w.l) (e n) (k n)) (x : Operand) :
    Matches w Eq (integer (blocks w.limit w.cap w.l.known).toMemory e x) (integer (flat w.l g).toMemory k x) :=
  (operands h x).bind fun _ _ r => by
    cases r with
    | int => rfl
    | ptr => trivial

theorem pointers (h : ∀ n, Option.Rel (ValRel w.l) (e n) (k n)) (x : Operand) :
    Matches w (PtrRel w.l) (pointer (blocks w.limit w.cap w.l.known).toMemory e x) (pointer (flat w.l g).toMemory k x) :=
  (operands h x).bind fun _ _ r => by
    cases r with
    | int => trivial
    | ptr p => exact p

theorem arguments_same (h : ∀ n, Option.Rel (ValRel w.l) (e n) (k n)) (xs : List (Ty × Operand)) :
    Matches w Eq (arguments (blocks w.limit w.cap w.l.known).toMemory e xs) (arguments (flat w.l g).toMemory k xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    refine (integers h x.2).bind fun a b eq => ?_
    subst eq
    exact ih.bind fun _ _ eq => by subst eq; rfl
end Registers

theorem givens {g : Gmp} {e : Regfile Ref Piece} {k : Regfile Nat (List (Option UInt8))} (h : FileRel w.l e k)
    (xs : List Arg) :
    Matches w (Items w.l) (given (blocks w.limit w.cap w.l.known) e xs) (given (flat w.l g) k xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases x with
    | int t x =>
      refine (integers h.vals x).bind fun a b eq => ?_
      subst eq
      exact ih.bind fun _ _ r => .cons (.val (.int _)) r
    | ptr x => exact (pointers h.vals x).bind fun a b p => ih.bind fun _ _ r => .cons (.val (.ptr p)) r
    | raw n => exact (needs (h.raws n)).bind fun a b p => ih.bind fun _ _ r => .cons (.raw p) r

theorem keeps {e : Regfile Ref Piece} {k : Regfile Nat (List (Option UInt8))} (h : FileRel w.l e k) (want : Want)
    {x : Option (Val Ref)} {y : Option (Val Nat)} (r : Option.Rel (ValRel w.l) x y) :
    Matches w (FileRel w.l) (keep e want x) (keep k want y) := by
  cases r with
  | none => cases want <;> first | exact h | trivial
  | some r =>
    cases r with
    | int v => cases want <;> first | exact h.set _ (.int _) | trivial
    | ptr p => cases want <;> first | exact h.set _ (.ptr p) | trivial

/-! ### Programs -/

def Agrees (w : Setup) (f : Target Blocks Ref Piece) (g : Target State Nat (List (Option UInt8))) : Prop :=
  ∀ name xs ys c s, Items w.l xs ys → Sim w c s → Matches w (Out w s.next) (f name xs c) (g name ys s)

theorem words_items (l : Space) (xs : List Word) :
    Items l (xs.map fun x => .val (.int x)) (xs.map fun x => .val (.int x)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (.val (.int x)) ih

/-- The old instructions keep their meaning in both new memories. -/
theorem ones {g : Gmp} {f : Target Blocks Ref Piece} {q : Target State Nat (List (Option UInt8))}
    (nested : Agrees w f q) {e : Env Ref} {k : Env Nat} (env : ∀ n, Option.Rel (ValRel w.l) (e n) (k n))
    {c : Blocks} {s : State} (sim : Sim w c s) (i : Instr) :
    Matches w (fun x y => (∀ n, Option.Rel (ValRel w.l) (x.1 n) (y.1 n)) ∧ Sim w x.2 y.2 ∧ s.next ≤ y.2.next)
      (one (blocks w.limit w.cap w.l.known).toMemory (plain f) e c i) (one (flat w.l g).toMemory (plain q) k s i) := by
  have set : ∀ (d : Nat) {v : Val Ref} {u : Val Nat}, ValRel w.l v u →
      ∀ n, Option.Rel (ValRel w.l) (e.set d v n) (k.set d u n) := by
    intro d v u r n
    simp only [Env.set]
    cases n.beq d with
    | true => exact .some r
    | false => exact env n
  cases i with
  | alloca d t =>
    exact Matches.bind (rooms sim (by cases t <;> decide) (by cases t <;> decide))
      fun a b h => ⟨set _ (.ptr h.1),h.2.1,h.2.2⟩
  | load d t x =>
    refine (pointers env x).bind fun p a rel => ?_
    refine (loads sim t rel).bind fun v u eq => ?_
    exact ⟨set _ (eq ▸ .int v),sim,Nat.le_refl _⟩
  | store t v x =>
    refine (integers env v).bind fun a b eq => ?_
    subst eq
    refine (pointers env x).bind fun p r rel => ?_
    exact (stores sim t rel a).bind fun _ _ h => ⟨env,h.1,h.2⟩
  | bin d op t a b =>
    refine (integers env a).bind fun x y eq => ?_
    subst eq
    refine (integers env b).bind fun u v eq => ?_
    subst eq
    refine (same_value (op.apply t x u)).bind fun v z eq => ?_
    subst eq
    exact ⟨set _ (.int _),sim,Nat.le_refl _⟩
  | cmp d op t a b =>
    refine (integers env a).bind fun x y eq => ?_
    subst eq
    refine (integers env b).bind fun u v eq => ?_
    subst eq
    exact ⟨set _ (.int _),sim,Nat.le_refl _⟩
  | zext d t u a | trunc d t u a =>
    refine (integers env a).bind fun x y eq => ?_
    subst eq
    exact ⟨set _ (.int _),sim,Nat.le_refl _⟩
  | call d t name args =>
    refine (arguments_same env args).bind fun xs ys eq => ?_
    subst eq
    refine Matches.bind (r := fun x y => x.1 = y.1 ∧ Sim w x.2 y.2 ∧ s.next ≤ y.2.next) ?_
      fun x y h => ⟨set _ (h.1 ▸ .int _),h.2.1,h.2.2⟩
    refine (nested name _ _ c s (words_items _ xs) sim).bind fun x y h => ?_
    obtain ⟨x,c'⟩ := x
    obtain ⟨y,s'⟩ := y
    obtain ⟨r,rest⟩ := h
    cases r with
    | none => trivial
    | some r =>
      cases r with
      | int v => exact ⟨rfl,rest⟩
      | ptr => trivial

theorem instruction {g : Gmp} {f : Target Blocks Ref Piece} {q : Target State Nat (List (Option UInt8))}
    (nested : Agrees w f q) {e : Regfile Ref Piece} {k : Regfile Nat (List (Option UInt8))} (env : FileRel w.l e k)
    {c : Blocks} {s : State} (sim : Sim w c s) (i : Op) :
    Matches w (fun x y => FileRel w.l x.1 y.1 ∧ Sim w x.2 y.2 ∧ s.next ≤ y.2.next)
      (step (blocks w.limit w.cap w.l.known) f e c i) (step (flat w.l g) q k s i) := by
  cases i with
  | base i => exact (ones nested env.vals sim i).bind fun x y h => ⟨⟨h.1,env.raws⟩,h.2⟩
  | room d n a =>
    refine Matches.bind (r := fun x y => PtrRel w.l x.1 y.1 ∧ Sim w x.2 y.2 ∧ s.next ≤ y.2.next) ?_
      fun x y h => ⟨env.set _ (.ptr h.1),h.2⟩
    simp only [blocks]
    cases ok : decide (c.slots.length < w.limit) && decide (n ≤ Blocks.slotLimit) && (a == 8 || a == 16) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
      have base := rooms sim (n := n) (al := a) ok.1.2 (by rcases ok.2 with rfl | rfl <;> rfl)
      rw [if_pos ok.1.1] at base
      exact base
  | aligned n x =>
    refine (pointers env.vals x).bind fun p a rel => ?_
    exact (aligneds sim n rel).bind fun _ _ _ => ⟨env,sim,Nat.le_refl _⟩
  | loadp d x =>
    refine (pointers env.vals x).bind fun p a rel => ?_
    exact (loadps sim rel).bind fun _ _ h => ⟨env.set _ (.ptr h),sim,Nat.le_refl _⟩
  | storep v x =>
    refine (pointers env.vals v).bind fun p a to => ?_
    refine (pointers env.vals x).bind fun q b rel => ?_
    exact (storeps sim rel to).bind fun _ _ h => ⟨env,h.1,h.2⟩
  | take d n x =>
    refine (pointers env.vals x).bind fun p a rel => ?_
    refine (takes sim n rel).bind fun u v h => ?_
    refine ⟨⟨env.vals,fun j => ?_⟩,sim,Nat.le_refl _⟩
    simp only
    cases j.beq d with
    | true => exact .some h
    | false => exact env.raws j
  | give n v x =>
    refine (needs (env.raws v)).bind fun u bs raw => ?_
    refine (pointers env.vals x).bind fun p a rel => ?_
    exact (gives sim n raw rel).bind fun _ _ h => ⟨env,h.1,h.2⟩
  | shift d x i =>
    refine (pointers env.vals x).bind fun p a rel => ?_
    refine (integers env.vals i).bind fun v u eq => ?_
    subst eq
    exact (shifts sim rel v).bind fun _ _ h => ⟨env.set _ (.ptr h),sim,Nat.le_refl _⟩
  | sext d t u a =>
    refine (integers env.vals a).bind fun x y eq => ?_
    subst eq
    exact ⟨env.set _ (.int _),sim,Nat.le_refl _⟩
  | add d t a b =>
    refine (integers env.vals a).bind fun x y eq => ?_
    subst eq
    refine (integers env.vals b).bind fun u v eq => ?_
    subst eq
    exact ⟨env.set _ (.int _),sim,Nat.le_refl _⟩
  | call want name args =>
    refine (givens env args).bind fun xs ys items => ?_
    refine (nested name xs ys c s items sim).bind fun x y h => ?_
    exact (keeps env want h.1).bind fun _ _ r => ⟨r,h.2⟩

theorem sequence {g : Gmp} {f : Target Blocks Ref Piece} {q : Target State Nat (List (Option UInt8))}
    (nested : Agrees w f q) (is : List Op) {e : Regfile Ref Piece} {k : Regfile Nat (List (Option UInt8))}
    (env : FileRel w.l e k) {c : Blocks} {s : State} (sim : Sim w c s) :
    Matches w (fun x y => FileRel w.l x.1 y.1 ∧ Sim w x.2 y.2 ∧ s.next ≤ y.2.next)
      (along (blocks w.limit w.cap w.l.known) f is e c) (along (flat w.l g) q is k s) := by
  induction is generalizing e k c s with
  | nil => exact ⟨env,sim,Nat.le_refl _⟩
  | cons i is ih =>
    refine (instruction nested env sim i).bind fun x y h => ?_
    exact (ih h.1 h.2.1).mono fun u v r => ⟨r.1,r.2.1,Nat.le_trans h.2.2 r.2.2⟩

theorem travels {g : Gmp} {f : Target Blocks Ref Piece} {q : Target State Nat (List (Option UInt8))}
    (nested : Agrees w f q) (body : Proc) (n label : Nat) {e : Regfile Ref Piece}
    {k : Regfile Nat (List (Option UInt8))} (env : FileRel w.l e k) {c : Blocks} {s : State} (sim : Sim w c s) :
    Matches w (Out w s.next) (travel (blocks w.limit w.cap w.l.known) f body n label e c)
      (travel (flat w.l g) q body n label k s) := by
  induction n generalizing label e k c s with
  | zero => trivial
  | succ n ih =>
    simp only [travel]
    cases body.parts.find? (fun b => b.label == label) with
    | none => trivial
    | some b =>
      refine (sequence nested b.code env sim).bind fun x y h => ?_
      obtain ⟨env',sim',le⟩ := h
      have again : ∀ label, Matches w (Out w s.next)
          (travel (blocks w.limit w.cap w.l.known) f body n label x.1 x.2) (travel (flat w.l g) q body n label y.1 y.2) :=
        fun label => (ih label env' sim').mono fun u v r => ⟨r.1,r.2.1,Nat.le_trans le r.2.2⟩
      cases b.exit with
      | base t =>
        cases t with
        | jump j => exact again j
        | branch z yes no =>
          refine (integers env'.vals z).bind fun u v eq => ?_
          subst eq
          exact again _
        | ret t v =>
          refine (integers env'.vals v).bind fun u v eq => ?_
          subst eq
          exact ⟨.some (.int _),sim',le⟩
        | abort => exact .inl rfl
      | void => exact ⟨.none,sim',le⟩
      | retp v => exact (pointers env'.vals v).bind fun u v p => ⟨.some (.ptr p),sim',le⟩

theorem items_get {l : Space} {xs : List (Item Ref Piece)} {ys : List (Item Nat (List (Option UInt8)))}
    (h : Items l xs ys) (n : Nat) : Option.Rel (ItemRel l) xs[n]? ys[n]? := by
  induction h generalizing n with
  | nil => exact .none
  | cons h _ ih =>
    cases n with
    | zero => exact .some h
    | succ n => simpa using ih n

theorem items_length {l : Space} {xs : List (Item Ref Piece)} {ys : List (Item Nat (List (Option UInt8)))}
    (h : Items l xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem entries {l : Space} {xs : List (Item Ref Piece)} {ys : List (Item Nat (List (Option UInt8)))}
    (h : Items l xs ys) : FileRel l (entry xs) (entry ys) := by
  constructor <;> intro n <;> simp only [entry] <;> have r := items_get h n
  all_goals
    cases hx : xs[n]? with
    | none => rw [hx] at r; cases hy : ys[n]? with
      | none => exact .none
      | some => rw [hy] at r; cases r
    | some x => rw [hx] at r; cases hy : ys[n]? with
      | none => rw [hy] at r; cases r
      | some y =>
        rw [hy] at r
        cases r with
        | some r =>
          cases r with
          | val v => first | exact .some v | exact .none
          | raw v => first | exact .some v | exact .none

/-- Every run on named blocks that returns or aborts is a run of the byte
memory, for every layout, prior heap, stack placement, allocator reply and
lawful GMP. The byte run can also stop for lack of memory. It cannot when
`Setup.room` holds. -/
theorem simulation {g : Gmp} (law : Lawful w.l g) (p : List Proc) (steps n : Nat) :
    Agrees w (execute (blocks w.limit w.cap w.l.known) p steps n) (execute (flat w.l g) p steps n) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _; trivial
  | succ n ih =>
    intro name xs ys c s items sim
    simp only [execute]
    cases p.find? (fun f => f.name == name) with
    | none => exact externs sim law name items
    | some f =>
      simp only [← items_length items]
      by_cases arity : f.params = xs.length
      case neg => rw [if_neg arity,if_neg arity]; trivial
      rw [if_pos arity,if_pos arity]
      cases f.parts.head? with
      | none => trivial
      | some b =>
        refine (travels ih f steps b.label (entries items) sim).bind fun x y h => ?_
        have start : (blocks w.limit w.cap w.l.known).mark c = (flat w.l g).mark s := sim.count.symm
        refine ⟨h.1,?_,h.2.2⟩
        rw [start]
        exact releases (limit := w.limit) (cap := w.cap) (known := w.l.known) (g := g) h.2.1 s.next h.2.2

#print axioms Matches.bind
#print axioms Matches.mono
#print axioms same_value
#print axioms undefined
#print axioms fetch_move
#print axioms put_inside
#print axioms grab_length
#print axioms grab_at
#print axioms shown_move
#print axioms apart_symm
#print axioms outside
#print axioms mpz_stable
#print axioms integers_stable
#print axioms put_at
#print axioms join_append
#print axioms at_slot
#print axioms at_obj
#print axioms at_drop
#print axioms inside_live
#print axioms block_clear
#print axioms clear_iff
#print axioms rewrites
#print axioms less
#print axioms adds
#print axioms fresh_iff
#print axioms apart_sub
#print axioms heap_home
#print axioms slot_fresh
#print axioms carves
#print axioms at_release
#print axioms releases
#print axioms even_mod
#print axioms valid_at
#print axioms get_ok
#print axioms get_quiet
#print axioms gets
#print axioms steps
#print axioms single
#print axioms set_ok
#print axioms set_quiet
#print axioms sets
#print axioms piece_rel
#print axioms grabs
#print axioms grab_quiet
#print axioms lays
#print axioms lay_quiet
#print axioms objects
#print axioms object_at
#print axioms drop_ok
#print axioms drop_quiet
#print axioms drops
#print axioms heap_fresh
#print axioms grow_ok
#print axioms grow_quiet
#print axioms grows
#print axioms length_rel
#print axioms strlens
#print axioms strlen_quiet
#print axioms number_ok
#print axioms number_quiet
#print axioms number_live
#print axioms pair_of
#print axioms lawful_keeps
#print axioms reads
#print axioms renumbers
#print axioms bind_ok
#print axioms bind_quiet
#print axioms ran
#print axioms set_align
#print axioms frees
#print axioms mallocs
#print axioms reallocs
#print axioms lengths
#print axioms copies
#print axioms sizes
#print axioms gets_ui
#print axioms assigns
#print axioms externs
#print axioms loads
#print axioms stores
#print axioms rooms
#print axioms loadps
#print axioms storeps
#print axioms takes
#print axioms gives
#print axioms shifts
#print axioms aligneds
#print axioms FileRel.set
#print axioms needs
#print axioms operands
#print axioms integers
#print axioms pointers
#print axioms arguments_same
#print axioms givens
#print axioms keeps
#print axioms words_items
#print axioms ones
#print axioms instruction
#print axioms sequence
#print axioms travels
#print axioms items_get
#print axioms items_length
#print axioms entries
#print axioms simulation
end NiuePay.SemanticsFlagSimulation
