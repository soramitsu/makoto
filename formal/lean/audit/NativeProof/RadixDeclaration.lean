import audit.NativeProof.RadixMatch

namespace NativeProof.RadixSyntax
open NativeProof.Radix

/-- Semantics of an admitted recursive declaration on its own parameters.
The caller supplies its defining equation, not a radix recurrence. -/
def argument (ρ : Env) (x : Nat × ArgSort) : V := match x with
  | (id,.int) => .z (ρ.ints id) | (id,.list) => .ls (ρ.seqs id) | (_,.prop) => .p False

def Publishes (w : World) (f : Head) (ps : List (Nat × ArgSort)) (body : E) : Prop :=
  ∀ ρ : Env, w.call f (ps.map (argument ρ)) = eval w ρ body

private def pick (id : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (x,v)::rest => if x=id then v else pick id rest

private def bind (intArgs : List (Nat × Int)) (s : List Int := []) : Env :=
  ⟨fun id => pick id intArgs, fun _ => s⟩

theorem power_decl (w : World) (f : Head) (b n : Nat) (t : E) (fresh : b ≠ n)
    (admitted : recognize f [(b,.int),(n,.int)] .int t = some .power)
    (eqn : Publishes w f [(b,.int),(n,.int)] t) (base : Int) (positive : 0 < base) (k : Nat) :
    powerCall w f base k = base^k := by
  have law (k : Nat) : powerCall w f base k = if (k:Int)=0 then 1 else base*powerCall w f base ((k:Int)-1) := by
    let ρ := bind [(b,base),(n,k)]
    have h := (congrArg V.int (eqn ρ)).trans (power_eq w ρ f b n t admitted)
    simpa [ρ,bind,pick,argument,powerCall,positive,fresh] using h
  induction k with
  | zero => simpa using law 0
  | succ j ih =>
    rw [law]
    simp [show (j:Int)+1 ≠ 0 by omega,ih,Int.pow_succ']

def WidthLaw (r : Int) (fn_ : Int → Int) := ∀ x, 0 ≤ x →
  fn_ x = if x<r then 1 else 1+fn_ (x/r)

theorem width_decl (w : World) (f : Head) (v : Nat) (t : E) (r : Int)
    (admitted : recognize f [(v,.int)] .int t = some (.width r))
    (eqn : Publishes w f [(v,.int)] t) : 2 ≤ r ∧ r ≤ 65536 ∧ WidthLaw r (widthCall w f) := by
  obtain ⟨low,hi,_⟩ := width_eq w (bind []) f v t r admitted
  refine ⟨low,hi,?_⟩
  intro x nonneg
  let ρ := bind [(v,x)]
  have h := (congrArg V.int (eqn ρ)).trans (width_eq w ρ f v t r admitted).2.2
  simpa [ρ,bind,pick,argument,widthCall,nonneg] using h

def Domain (s : List Int) := ∀ j, 0 ≤ j → j < Makoto.Seq.len s →
  0 ≤ Makoto.Seq.get s j ∧ Makoto.Seq.get s j ≤ 255

def ShortLaw (r : Int) (enc : List Int → Int → Int → Prop) :=
  ∀ s i v, enc s i v ↔ Domain s ∧ 0 ≤ v ∧ 0 ≤ i ∧ i < Makoto.Seq.len s ∧
    (if v < r then Makoto.Seq.get s i = v else Makoto.Seq.get s i = r+v%r ∧ enc s (i+1) (v/r))

theorem short_decl (w : World) (f : Head) (s i v : Nat) (t : E) (r : Int) (fresh : i ≠ v)
    (admitted : recognize f [(s,.list),(i,.int),(v,.int)] .prop t = some (.shortest r))
    (eqn : Publishes w f [(s,.list),(i,.int),(v,.int)] t) : 2 ≤ r ∧ r ≤ 65536 ∧ ShortLaw r (shortCall w f) := by
  obtain ⟨lo,hi,_⟩ := short_eq w (bind []) f s i v t r admitted
  refine ⟨lo,hi,?_⟩
  intro seq at_ value
  let ρ := bind [(i,at_),(v,value)] seq
  have h := (congrArg V.holds (eqn ρ)).to_iff.trans (short_eq w ρ f s i v t r admitted).2.2
  simpa [Domain,ρ,bind,pick,fresh,argument,shortCall] using h

theorem marked_decl (w : World) (f : Head) (s i n b m v : Nat) (t : E)
    (fresh : [i,n,b,m,v].Nodup)
    (admitted : recognize f [(s,.list),(i,.int),(n,.int),(b,.int),(m,.int),(v,.int)] .prop t = some .marked)
    (eqn : Publishes w f [(s,.list),(i,.int),(n,.int),(b,.int),(m,.int),(v,.int)] t)
    (seq : List Int) (at_ count base marker value : Int)
    (ok : markCall w f seq at_ count base marker value) :
    0 ≤ count ∧ Marked base marker (Makoto.Seq.get seq) at_ value count.toNat := by
  have distinct := fresh
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,not_false_eq_true,and_true] at distinct
  obtain ⟨⟨a₁,a₂,a₃,a₄⟩,⟨b₁,b₂,b₃⟩,⟨c₁,c₂⟩,d⟩ := distinct
  have law (at_ count value : Int) (ok : markCall w f seq at_ count base marker value) :
      0 ≤ count ∧ (count=0 ∨ Makoto.Seq.get seq at_ = marker + value%base ∧
      markCall w f seq (at_+1) (count-1) base marker (value/base)) := by
    let ρ := bind [(i,at_),(n,count),(b,base),(m,marker),(v,value)] seq
    have eq := congrArg V.holds (eqn ρ)
    have envs := marked_eq w ρ f s i n b m v t admitted
    simp [ρ,bind,pick,argument,markCall,a₁,a₂,a₃,a₄,b₁,b₂,b₃,c₁,c₂,d] at eq envs
    exact envs (eq.mp ok)
  have nonneg := (law _ _ _ ok).1
  refine ⟨nonneg,?_⟩
  generalize tag : count.toNat = fuel
  induction fuel generalizing count at_ value with
  | zero => exact .nil
  | succ k ih =>
    rcases (law _ _ _ ok).2 with zero | ⟨read,tail⟩
    · omega
    · exact .cons read (ih _ _ _ tail (by omega) (by omega))

theorem decoded_word (r : Int) (hr : 2 ≤ r) (width : Int → Int) (enc : List Int → Int → Int → Prop)
    (widthEq : WidthLaw r width) (encEq : ShortLaw r enc) (s : List Int) (i v : Int) (ok : enc s i v) :
    ∃ k : Nat, width v = k ∧ Word r (Makoto.Seq.get s) i v k := by
  generalize hv : v.toNat = n
  induction n using Nat.strongRecOn generalizing i v with
  | ind n ih =>
    obtain ⟨_,lo,_,_,digit⟩ := (encEq s i v).mp ok
    by_cases small : v < r
    · exact ⟨1,by simp [widthEq v lo,small],.last lo small (by simpa [small] using digit)⟩
    · simp [small] at digit
      have less := Int.ediv_lt_self_of_pos_of_ne_one (y := r) (by omega : 0 < v) (by omega)
      have positive := Int.ediv_nonneg lo (by omega : 0 ≤ r)
      obtain ⟨k,w,child⟩ := ih (v/r).toNat (by omega) (i+1) (v/r) digit.2 rfl
      exact ⟨k+1,by rw [widthEq v lo]; simp [small,w,Int.add_comm], .more (by omega) digit.1 child⟩

theorem encode_word (r : Int) (hr : 2 ≤ r) (width : Int → Int) (enc : List Int → Int → Int → Prop)
    (widthEq : WidthLaw r width) (encEq : ShortLaw r enc) (s : List Int) (i v : Int) (n : Nat)
    (word : Word r (Makoto.Seq.get s) i v n) (bytes : Domain s) (lo : 0 ≤ i) (bound : i+n ≤ Makoto.Seq.len s) :
    enc s i v ∧ width v = n := by
  induction word with
  | @last i v nonneg small digit =>
    exact ⟨(encEq ..).mpr ⟨bytes,nonneg,lo,by omega,by simpa [small] using digit⟩,by simp [widthEq v nonneg,small]⟩
  | @more i v n large digit tail ih =>
    obtain ⟨child,w⟩ := ih (by omega) (by omega)
    have low : 0 ≤ v := by omega
    have small : ¬v < r := by omega
    exact ⟨(encEq ..).mpr ⟨bytes,low,lo,by omega,by simpa [small] using And.intro digit child⟩,
      by rw [widthEq v low]; simp [small,w,Int.add_comm]⟩

/-- Successful schema selections from three independently named declarations.
Each stores the original defining equation and the actual classifier result. -/
structure SelectedWidth (w : World) (r : Int) where
  f : Head
  v : Nat
  body : E
  result : recognize f [(v,.int)] .int body = some (.width r)
  interpretation : Publishes w f [(v,.int)] body

structure SelectedShortest (w : World) (r : Int) where
  f : Head
  s : Nat
  i : Nat
  v : Nat
  fresh : i ≠ v
  body : E
  result : recognize f [(s,.list),(i,.int),(v,.int)] .prop body = some (.shortest r)
  interpretation : Publishes w f [(s,.list),(i,.int),(v,.int)] body

structure SelectedMarked (w : World) where
  f : Head
  s : Nat
  i : Nat
  n : Nat
  b : Nat
  m : Nat
  v : Nat
  fresh : [i,n,b,m,v].Nodup
  body : E
  result : recognize f [(s,.list),(i,.int),(n,.int),(b,.int),(m,.int),(v,.int)] .prop body = some .marked
  interpretation : Publishes w f [(s,.list),(i,.int),(n,.int),(b,.int),(m,.int),(v,.int)] body

theorem projected (w : World) (r : Int) (len : SelectedWidth w r) (enc : SelectedShortest w r)
    (marked : SelectedMarked w) (s : List Int) (i v low k marker : Int) (hm : r ≤ marker)
    (word : shortCall w enc.f s i v) (earlier : markCall w marked.f s i k r marker low) :
    k < widthCall w len.f v ∧ (0 < k → 0 < Makoto.Seq.get s (i+k)) ∧
      (0 < k → v < 2*r^k.toNat → Makoto.Seq.get s (i+k) = 1) := by
  obtain ⟨hr,_,widthEq⟩ := width_decl w len.f len.v len.body r len.result len.interpretation
  obtain ⟨_,_,encEq⟩ := short_decl w enc.f enc.s enc.i enc.v enc.body r enc.fresh enc.result enc.interpretation
  obtain ⟨n,size,canonical⟩ := decoded_word r hr _ _ widthEq encEq s i v word
  obtain ⟨nonneg,marks⟩ := marked_decl w marked.f marked.s marked.i marked.n marked.b marked.m marked.v
    marked.body marked.fresh marked.result marked.interpretation s i k r marker low earlier
  obtain ⟨short,positive,one⟩ := observed hr hm canonical marks
  have kk : (↑k.toNat : Int) = k := by omega
  exact ⟨by omega,fun h => by simpa only [kk] using positive (by omega),
    fun h bound => by simpa only [kk] using one (by omega) bound⟩

theorem reconstructed (w : World) (r : Int) (len : SelectedWidth w r) (enc : SelectedShortest w r)
    (marked : SelectedMarked w) (old fresh : List Int) (i v : Int) (k : Nat)
    (earlier : markCall w marked.f old i k r r v)
    (same : ∀ j : Nat, j < k → Makoto.Seq.get old (i+j) = Makoto.Seq.get fresh (i+j))
    (final : Makoto.Seq.get fresh (i+k) = v/r^k) (nonneg : 0 ≤ v)
    (small : v/r^k < r) (minimal : 0 < k → 0 < v/r^k)
    (domain : Domain fresh) (start : 0 ≤ i) (bound : i+k < Makoto.Seq.len fresh) :
    shortCall w enc.f fresh i v ∧ widthCall w len.f v = k+1 := by
  obtain ⟨hr,_,widthEq⟩ := width_decl w len.f len.v len.body r len.result len.interpretation
  obtain ⟨_,_,encEq⟩ := short_decl w enc.f enc.s enc.i enc.v enc.body r enc.fresh enc.result enc.interpretation
  obtain ⟨_,marks⟩ := marked_decl w marked.f marked.s marked.i marked.n marked.b marked.m marked.v
    marked.body marked.fresh marked.result marked.interpretation old i k r r v earlier
  have canon := complete hr (marked_congr (by simpa using marks) same) nonneg final small minimal
  simpa only [Int.natCast_add,Int.natCast_one] using
    encode_word r hr _ _ widthEq encEq fresh i v (k+1) canon domain start (by omega)

end NativeProof.RadixSyntax
