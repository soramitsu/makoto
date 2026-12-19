import ProjectionRows

/-! The two slice parameters are arbitrary nonempty sequences. The helper
must work at length one. The caller must respect the two range checks and
its postcondition must hold for all allowed copy-outs. -/
namespace Makoto.S1.Projection

set_option maxHeartbeats 1400000

theorem Endpoints.length {ρ : Env} {k a b : Nat} (h : Endpoints ρ k a b) :
    (part ρ k).length = b - a := by
  obtain ⟨l,_,u,_,le,hi⟩ := h
  simp [part,V2.list_slice,l,u]
  omega

theorem splice_size {xs ys : Bytes} {lo hi : Int} (l : 0 ≤ lo) (ord : lo ≤ hi)
    (u : hi ≤ xs.length) (size : (ys.length : Int) = hi - lo) :
    (V2.list_splice xs lo hi ys).length = xs.length := by
  simp [V2.list_splice]
  omega

theorem Ranges.Final.length {r : Ranges} {ρ : Env} (h : r.Final ρ) :
    (ρ.lists 7).length = r.n := by
  obtain ⟨⟨⟨⟨size,_⟩,a⟩,b⟩,_,_,_,_,x,y,z⟩ := h
  obtain ⟨_,l,_,_,ord,u⟩ := a
  obtain ⟨_,l',_,_,ord',u'⟩ := b
  have first := splice_size l.1 ord u x
  rw [z,joined,splice_size l'.1 ord' (by rwa [first]) y,first,size]

theorem Ranges.sufficient {r : Ranges} (h : r.Safe) : r.Checks := by
  obtain ⟨i,j,a,b,c,d,sep,size⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ input => by rw [i]; exact input.2.2.1
  · exact fun _ stored => by rw [j]; exact stored.1.2.2.2
  · exact fun _ _ => by omega
  · intro ρ h
    rw [h.1]
    omega
  · exact fun _ _ => by omega
  · intro ρ h
    rw [h.1.1]
    omega
  · rintro ρ ⟨⟨_,lo,_,hi,_⟩,lo',_,hi',_⟩
    simp only [Nat.reduceAdd] at hi hi'
    omega
  · intro ρ h
    rw [h.1.2.length]
    omega
  · intro ρ h
    rw [h.2.length]
    omega
  · exact fun ρ h => by rw [h.length,size]

theorem zero_bytes (n : Nat) : BytesOK (List.replicate n 0) := by
  intro j l h
  simp [Makoto.Seq.get,l,List.getD_eq_getElem?_getD,List.getElem?_replicate,Word]
  split <;> simp

def Ranges.witness (r : Ranges) : Env :=
  let ρ : Env :=
    { ints := fun i => [0,r.lo₁,r.hi₁,r.lo₂,r.hi₂][i]?.getD 0
      lists := fun i => List.replicate
        (if i = 5 then r.hi₁ - r.lo₁ else if i = 6 then r.hi₂ - r.lo₂ else r.n) 0 }
  {ρ with lists := fun i => if i = 7 then joined ρ else ρ.lists i}

theorem Ranges.example_init (r : Ranges) : r.Init r.witness :=
  ⟨List.length_replicate,zero_bytes _⟩

private theorem end_points {k a b : Nat} {ρ : Env}
    (lo : ρ.ints k = ↑a) (hi : ρ.ints (k+1) = ↑b)
    (ord : a ≤ b) (bound : b ≤ (ρ.lists 0).length) (small : b < 2^64) :
    Endpoints ρ k a b := by
  unfold Endpoints Word
  omega

private theorem slice_zeros {n : Nat} (small : n ≤ 65535) : Slice (List.replicate n 0) := by
  refine ⟨?_,zero_bytes _⟩
  rw [List.length_replicate]
  unfold Word
  omega

theorem Ranges.example_final {r : Ranges} (bounded : r.Bounded) (ready : r.Ready r.witness) :
    r.Final r.witness := by
  have a := ready.1.2
  have b := ready.2
  have n := ready.1.1.1
  have s := bounded.2.2.2.2.1
  have first : (r.witness.lists 5).length = r.hi₁ - r.lo₁ := List.length_replicate
  have second : (r.witness.lists 6).length = r.hi₂ - r.lo₂ := List.length_replicate
  have lengths := And.intro a.length b.length
  simp only [Endpoints,Nat.reduceAdd] at a b
  refine ⟨ready,slice_zeros (n := r.hi₁ - r.lo₁) (by omega),by omega,
    slice_zeros (n := r.hi₂ - r.lo₂) (by omega),by omega,by omega,by omega,rfl⟩

private def one (x : Nat) : Env :=
  { lists := fun i => if i = 3 then [↑x] else [0] }

private theorem one_input (x : Nat) : Inputs (one x) :=
  ⟨slice_zeros (n := 1) (by decide),slice_zeros (n := 1) (by decide),by simp [one],by simp [one]⟩

theorem singleton_byte {x : Int} (bound : Word 8 x) : BytesOK [x] := by
  intro j l u
  have eq : j = 0 := by simp at u; omega
  subst j
  exact bound

private theorem one_stored {r : Ranges} (i : r.i = 0) (bound : r.x < 2^8) :
    r.Stored (one r.x) := by
  refine ⟨one_input _,by simp [one,i],by simp [one,Word],by simp [one],rfl,by simp [one,Word],
    singleton_byte (x := ↑r.x) ?_⟩
  unfold Word
  omega

theorem Ranges.necessary {r : Ranges} (bounds : r.Bounded) (h : r.Checks) : r.Safe := by
  obtain ⟨a,b,l,u,m,v,d,p,q,z⟩ := h
  have i : r.i = 0 := by
    have small : (r.i : Int) < 1 := a _ (one_input r.x)
    omega
  have j : r.j = 0 := by
    have small : (r.j : Int) < 1 := b _ (one_stored i bounds.2.2.1)
    omega
  have init := r.example_init
  have l₁ := l _ init
  have u₁ := u _ init
  have n := init.1
  have size := bounds.2.2.2.2.1
  have first : r.First r.witness :=
    ⟨init,end_points (by rfl) (by rfl) (by omega) (by omega) (by omega)⟩
  have l₂ := m _ first
  have u₂ := v _ first
  have ready : r.Ready r.witness :=
    ⟨first,end_points (by rfl) (by rfl) (by omega) (by omega) (by omega)⟩
  have sep := d _ ready
  have x := p _ ready
  have y := q _ ready
  rw [ready.1.2.length] at x
  rw [ready.2.length] at y
  have endpoints := And.intro ready.1.2 ready.2
  simp only [Endpoints,Nat.reduceAdd] at endpoints
  have final := example_final bounds ready
  have total := z _ final
  rw [final.length] at total
  unfold Safe
  omega

theorem Ranges.iff_safe {r : Ranges} (bounds : r.Bounded) : Valid r.goals ↔ r.Safe :=
  r.iff_checks.trans ⟨necessary bounds,sufficient⟩

theorem Shape.iff_safe {s : Shape} (bounds : s.Bounded) : Valid s.goals ↔ s.Safe := by
  cases s with
  | fields => exact Fields.iff_safe bounds
  | ranges => exact Ranges.iff_safe bounds

end Makoto.S1.Projection
