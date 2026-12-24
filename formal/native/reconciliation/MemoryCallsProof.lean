import MemoryCallsBytes

/-! Compute the addresses, data, destination writes and writeback from
the six families of wires established by MemoryCallsBound.tables. -/
namespace NiuePay.MemoryCalls
open RetailDecode (Registers Memory Effect Transfer cut putX putV xreg vec)
open SailMemory (Plan Offset gather)
open SailControl (trunc)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def next (r : Registers) (p : Plan) (off : Offset) :=
  cut (r p.n + off.value r) 64

def start (r : Registers) (p : Plan) (off : Offset) :=
  if p.post then r p.n else next r p off

private theorem baseEq (r : Registers) (p : Plan) :
    (base p).eval r = cut (r p.n) 64 := by
  unfold base
  split
  · simp [Addr.eval, *]
  · simp [Addr.eval,xreg, *]

private theorem masked (r : Registers) (p : Plan) (off : Offset) :
    (Addr.add (base p) (displacement off)).eval r = next r p off := by
  rw [Addr.eval,baseEq,next]
  cases off <;> simp only [displacement,Offset.value,trunc,Nat.mod_mod,← Nat.add_mod]

theorem adjustedEq (c : Bool) (r : Registers) (p : Plan) (off : Offset) :
    (adjusted c p off).eval r = next r p off := by
  cases c
  · exact masked r p off
  · change cut ((Addr.add (base p) (displacement off)).eval r) 64 = _
    rw [masked]
    simp [next,trunc]

private theorem firstEq (c : Bool) (r : Registers) (p : Plan) (off : Offset) :
    (first c p off).eval r = cut (start r p off) 64 := by
  unfold first start
  split
  · exact baseEq r p
  · rw [adjustedEq]
    simp [next,trunc]

private theorem routeEq (r : Registers) (m : Memory) (p : Plan) (joint big : Bool)
    (a b : Addr) (h : a.eval r = b.eval r) :
    (routes p a joint big).mapM (Route.call r m) =
    (routes p b joint big).mapM (Route.call r m) := by
  cases pair : p.pair <;> cases joint <;>
    simp [routes,pair,Route.call,Addr.eval,h]

/-- Both choices of pair packing agree between the two projections, for
any stable reply map. Only the little-endian choice is used for retail. -/
theorem both (r : Registers) (m : Memory) (p : Plan) (off : Offset) (lse big : Bool) :
    ((choices true p off).pick lse big).run r m =
    ((choices false p off).pick lse big).run r m := by
  rw [pick,pick]
  have h := routeEq r m p (joint p lse) big (first true p off) (first false p off)
    (by rw [firstEq,firstEq])
  cases wb : p.writeback <;> simp only [wire,Wire.run,h,wb,if_true,Bool.false_eq_true,if_false,adjustedEq]

def word (r : Registers) (p : Plan) :=
  let x := (src p p.d).read r
  if p.pair then join x ((src p p.second).read r) (p.size*8) else x

def dest (p : Plan) (v : Nat) : Writes :=
  let put := if p.simd then putV else putX
  if p.store then [] else put p.d (cut v (p.size*8)) ++
    if p.pair then put p.second (v >>> (p.size*8)) else []

def writeback (r : Registers) (p : Plan) (off : Offset) : Writes :=
  if p.writeback then [(p.n,next r p off)] else []

structure Issued (r : Registers) (m : Memory) (p : Plan) (off : Offset) (t : Transfer) : Prop where
  addr : t.address = start r p off
  size : t.bytes = width p
  store : t.store = p.store
  nowrap : t.address + t.bytes ≤ 2^64
  supplied : p.store = true → t.value = word r p
  loaded : p.store = false → gather m t.address t.bytes = some t.value

variable {r : Registers} {m : Memory} {p : Plan} {off : Offset} {t : Transfer}

theorem issued {pc : Nat} {e : Effect} (offset : p.offset = some off)
    (ok : SailMemory.issue r m pc p = some e) :
    ∃ t, e.data = some t ∧ Issued r m p off t ∧
      e.next = cut (pc+4) 64 ∧ e.writes = writeback r p off ++ dest p t.value := by
  simp only [SailMemory.issue,offset,Option.map_some,bind,Option.bind_some] at ok
  obtain ⟨u,g,rest⟩ := Option.bind_eq_some_iff.mp ok
  have nowrap : start r p off + width p ≤ 2^64 := by
    simpa [guard,failure,start,width,next] using g
  split at rest
  · rename_i st
    cases rest
    refine ⟨_,rfl,⟨rfl,rfl,rfl,nowrap,?_,by simp [st]⟩,rfl,by simp [writeback,dest,next,st]⟩
    intro _
    cases pair : p.pair <;> simp [word,join,src,Source.read,pair] <;> rfl
  · rename_i ld
    obtain ⟨v,data,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    exact ⟨_,rfl,⟨rfl,rfl,rfl,nowrap,fun z => False.elim (ld z),fun _ => data⟩,rfl,by simp [writeback,dest,next,ld]⟩

private theorem sizeInfo (ok : supported p = true) :
    0 < p.size ∧ p.size * 8 ≤ regWidth p ∧ (p.writeback = true → p.n = 31) := by
  simp [supported] at ok
  unfold regWidth
  obtain ⟨a,b⟩ := ok
  refine ⟨?_,?_,?_⟩
  · rcases a with (h|h)|h <;> simp_all
  · split
    · exact Nat.le_refl _
    · rcases a with (h|h)|h <;> simp_all
  · intro wb
    simp [wb] at b
    exact b.1

private theorem safe (ok : supported p = true) (flow : Issued r m p off t) :
    t.address < 2^64 ∧ (p.pair = true → t.address+p.size < 2^64) := by
  have pos := (sizeInfo ok).1
  have bound := flow.nowrap
  rw [flow.size,width] at bound
  cases pair : p.pair <;> simp [pair] at bound ⊢ <;> omega

private theorem address (c : Bool) (ok : supported p = true) (flow : Issued r m p off t) :
    (first c p off).eval r = t.address := by
  rw [firstEq,← flow.addr,trunc,Nat.mod_eq_of_lt (safe ok flow).1]

private theorem payload (st : p.store = true) (pair : p.pair = true)
    (flow : Issued r m p off t) :
    cut t.value (p.size*8) = (src p p.d).read r ∧
    t.value >>> (p.size*8) = (src p p.second).read r := by
  rw [flow.supplied st,word,if_pos pair]
  exact halves _ _ _ (by simp only [src,Source.read,trunc]; exact Nat.mod_lt _ (Nat.two_pow_pos _))

theorem accesses (c lse : Bool) (ok : supported p = true) (flow : Issued r m p off t) :
    (routes p (first c p off) (joint p lse) false).mapM (Route.call r m) =
      some (packets p (joint p lse) t) := by
  have a := address c ok flow
  have left : (Addr.plus (first c p off) 0).eval r = t.address := by
    rw [Addr.eval,a,Nat.add_zero,trunc,Nat.mod_eq_of_lt (safe ok flow).1]
  have n := flow.size
  cases pair : p.pair
  · simp only [width,pair,Bool.false_eq_true,if_false] at n
    cases st : p.store
    · have got := flow.loaded st
      rw [n] at got
      simp [routes,joint,packets,pair,flow.store,st,n,Route.call,a,got]
    · have eq := flow.supplied st
      simp [routes,joint,packets,pair,flow.store,st,n,Route.call,a,eq,word,Payload.eval]
  · simp only [width,pair,if_true] at n
    have right : (Addr.plus (first c p off) p.size).eval r = t.address+p.size := by
      rw [Addr.eval,a,trunc,Nat.mod_eq_of_lt ((safe ok flow).2 pair)]
    cases st : p.store
    · have got := flow.loaded st
      rw [n] at got
      obtain ⟨low,high,_⟩ := splitLoad got
      cases joint p lse <;>
        simp [routes,packets,pair,flow.store,st,n,Route.call,a,left,right,got,low,high]
    · obtain ⟨low,high⟩ := payload st pair flow
      cases joint p lse
      · simp [routes,packets,pair,flow.store,st,Route.call,left,right,low,high,Payload.eval]
      · simp [routes,packets,pair,flow.store,st,n,Route.call,a,flow.supplied st,Payload.eval,word,
          join,src,Source.read]
        rfl

private theorem enough (x n w : Nat) (small : x < 2^n) (le : n ≤ w) :
    cut x w = x := by
  rw [trunc,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) le))]

theorem destinations (combined : Bool) (ok : supported p = true)
    (flow : Issued r m p off t) :
    (List.flatten <$> (if p.store then [] else reads p combined false).mapM
        (Sink.emit (packets p combined t))) = some (dest p t.value) := by
  cases st : p.store
  case true => simp [dest,st]
  case false =>
    have got := flow.loaded st
    rw [flow.size] at got
    have pos := (sizeInfo ok).1
    have le := (sizeInfo ok).2.1
    cases pair : p.pair
    · simp only [width,pair,Bool.false_eq_true,if_false] at got
      have small := fits got
      have reg := enough _ _ _ small le
      have real := enough _ _ _ small (Nat.le_refl _)
      cases eq : regWidth p == p.size*8 <;>
        simp [dest,st,reads,packets,pair,width,flow.size,eq,Sink.emit,Reply.eval,le,guard,real,reg]
    · simp only [width,pair,if_true] at got
      obtain ⟨_,_,hi⟩ := splitLoad got
      have lo : cut t.value (p.size*8) < 2^(p.size*8) := by
        rw [trunc]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have low := enough _ _ _ lo le
      have high := enough _ _ _ hi le
      have clamp := enough _ _ _ hi (Nat.le_refl _)
      cases combined
      · simp [dest,st,reads,packets,pair,Sink.emit,Reply.eval,low,high]
      · have top : p.size*8*2-1 < p.size*2*8 := by omega
        have mid : p.size*8-1 < p.size*2*8 := by omega
        have range : p.size*8 ≤ p.size*8*2-1 := by omega
        have endHi : p.size*8*2-1-p.size*8+1 = p.size*8 := by omega
        have endLo : p.size*8-1+1 = p.size*8 := by omega
        simp [dest,st,reads,packets,pair,width,flow.size,Sink.emit,Reply.eval,guard,
          low,high,clamp,top,mid,range,endHi,endLo]

theorem committed {pc : Nat} {e : Effect} (c lse : Bool) (ok : supported p = true)
    (offset : p.offset = some off) (step : SailMemory.issue r m pc p = some e) :
    ∃ t z, e.data = some t ∧
      ((choices c p off).pick lse false).run r m = some z ∧
      z.calls = packets p (joint p lse) t ∧ z.writes = e.writes ∧
      z.dest = dest p t.value ∧ z.base = writeback r p off ∧ e.next = cut (pc+4) 64 ∧
      install m z.calls = (if t.store then Trajectory.Flat.store m t else m) := by
  obtain ⟨x,data,flow,pcEq,writes⟩ := issued offset step
  let z : Trace := ⟨packets p (joint p lse) x,dest p x.value,writeback r p off⟩
  refine ⟨x,z,data,?_,rfl,writes.symm,rfl,rfl,pcEq,installed _ _ _ _ flow.size⟩
  rw [pick]
  simp only [wire,Wire.run,accesses c lse ok flow,bind,Option.bind_some]
  obtain ⟨ds,emits,good⟩ := Option.map_eq_some_iff.mp (destinations (joint p lse) ok flow)
  cases wb : p.writeback
  · simp [emits,z,writeback,wb,good]
  · have sp := (sizeInfo ok).2.2 wb
    simp [emits,z,writeback,wb,good,adjustedEq,sp]

#print axioms adjustedEq
#print axioms both
#print axioms issued
#print axioms accesses
#print axioms destinations
#print axioms committed
end NiuePay.MemoryCalls
