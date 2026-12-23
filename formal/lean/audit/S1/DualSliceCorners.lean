import DualSliceSyntax

/-! Each product extremum is attained by a legal pair of endpoints.
For the strict order check the highest start and lowest finish must
hold together. The two sets of three arguments are independent. -/
namespace Makoto.S1.DualSlice
open SignedSlice (Bounds)

def attained (a b : Bounds) (v : Int) :=
  ∃ i j, a.Has i ∧ b.Has j ∧ i * j = v

private theorem min_ok {a b : Bounds} {s t : Int} (h : attained a b s) (k : attained a b t) :
    attained a b (min s t) := by
  rcases Int.le_total s t with l | r
  · rwa [show min s t = s by omega]
  rwa [show min s t = t by omega]

private theorem max_ok {a b : Bounds} {s t : Int} (h : attained a b s) (k : attained a b t) :
    attained a b (max s t) := by
  rcases Int.le_total s t with l | r
  · rwa [show max s t = t by omega]
  rwa [show max s t = s by omega]

theorem endpoints {a : Bounds} (h : a.Ordered) : a.Has a.lo ∧ a.Has a.hi :=
  ⟨⟨h.1,Int.le_refl _,h.2.2⟩,⟨h.2.1,h.2.2,Int.le_refl _⟩⟩

theorem attained_extrema {a b : Bounds} (ha : a.Ordered) (hb : b.Ordered) :
    attained a b (bottom a b) ∧ attained a b (top a b) := by
  obtain ⟨a₁,a₂⟩ := endpoints ha
  obtain ⟨b₁,b₂⟩ := endpoints hb
  have prod : ∀ {i j}, a.Has i → b.Has j → attained a b (i*j) :=
    fun {i j} l r => ⟨i,j,l,r,rfl⟩
  exact ⟨min_ok (min_ok (prod a₁ b₁) (prod a₁ b₂)) (min_ok (prod a₂ b₁) (prod a₂ b₂)),
    max_ok (max_ok (prod a₁ b₁) (prod a₁ b₂)) (max_ok (prod a₂ b₁) (prod a₂ b₂))⟩

theorem Shape.corners_iff {q : Shape} (b : q.Bounded) : q.Safe ↔ q.Corners := by
  refine ⟨?_,corners_safe b⟩
  intro safe
  obtain ⟨_,_,_,u,a,d,v,e,f⟩ := b
  obtain ⟨⟨i,j,i₁,j₁,min₁⟩,⟨m,n,m₁,n₁,max₁⟩⟩ := attained_extrema a d
  obtain ⟨⟨k,l,k₁,l₁,min₂⟩,⟨r,s,r₁,s₁,max₂⟩⟩ := attained_extrema e f
  have outside := safe.2 _ _ _ _ _ _ ⟨(endpoints u).1,i₁,j₁,(endpoints v).2,r₁,s₁⟩
  have inside := safe.2 _ _ _ _ _ _ ⟨(endpoints u).2,m₁,n₁,(endpoints v).1,k₁,l₁⟩
  unfold Fits at outside inside
  rw [min₁,max₂] at outside
  rw [max₁,min₂] at inside
  obtain ⟨l,_,h,_,first,_,last⟩ := outside
  obtain ⟨hi,_,lo,_,_,ord,_⟩ := inside
  exact ⟨safe.1,l,hi,lo,h,first,ord,last⟩

end Makoto.S1.DualSlice
