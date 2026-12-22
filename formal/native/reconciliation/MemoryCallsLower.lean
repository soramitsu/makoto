import MemoryCallsPartRows
import MemoryCallsBound

/-! Compose the observed outer routes with their inner MemSingle calls.
The low four address bits select a row. For all 64-bit addresses for
which the retail transfer succeeds, every part stays in bounds. -/
namespace NiuePay.MemoryCalls.Parts
open RetailDecode (Registers Memory)
open SailMemory (Plan gather)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def rows (c : Bool) := if c then Observed.generated else Observed.sail

theorem equivalent : Observed.generated = Observed.sail := by rfl

theorem complete (c : Bool) (k : Kind) (lse dev : Bool) :
    (rows c k lse dev).length = 16 ∧ (rows c k lse dev).all (covers 0 k.bytes) = true := by
  simp only [rows,equivalent,ite_self]
  cases k <;> cases lse <;> cases dev <;> exact ⟨rfl,rfl⟩

structure Env where
  c : Bool
  lse : Bool
  dev : Bool

def pieces (env : Env) (address n : Nat) (joint : Bool) : List Part :=
  ((rows env.c (kind n joint) env.lse env.dev)[address%16]?).getD []

def Valid (n : Nat) (joint : Bool) := (kind n joint).bytes = n

theorem covered (e : Env) (a : Nat) {n : Nat} {joint : Bool} (valid : Valid n joint) :
    covers 0 n (pieces e a n joint) = true := by
  obtain ⟨len,ok⟩ := complete e.c (kind n joint) e.lse e.dev
  unfold pieces
  have less : a%16 < (rows e.c (kind n joint) e.lse e.dev).length := by
    rw [len]; omega
  rw [List.getElem?_eq_getElem less,Option.getD_some]
  rw [show (kind n joint).bytes = n from valid] at ok
  exact List.all_eq_true.mp ok _ (List.getElem_mem _)

def calls (e : Env) (q : Packet) :=
  scatter q.address q.data (pieces e q.address q.bytes q.joint)

def send (e : Env) (m : Memory) (q : Packet) :=
  if q.store then (calls e q).foldl put m else m

def installAll (e : Env) (m : Memory) (qs : List Packet) := qs.foldl (send e) m

def Sound (m : Memory) (q : Packet) :=
  Valid q.bytes q.joint ∧ (q.store = false → gather m q.address q.bytes = some q.data)

theorem details (e : Env) (m : Memory) (q : Packet) (ok : Sound m q) :
    send e m q = applyCall m q ∧
    (∀ p ∈ calls e q, q.address ≤ p.address ∧ 0 < p.part.bytes ∧
       p.address+p.part.bytes ≤ q.address+q.bytes ∧
       (q.store = false → gather m p.address p.part.bytes = some p.data)) := by
  have h := covered e q.address ok.1
  constructor
  · cases s : q.store
    · simp [send,applyCall,s]
    · simp only [send,calls,s,if_true,applyCall,scatterEq m q.address q.data h,Nat.add_zero]
  · intro p member
    obtain ⟨lo,n,hi⟩ := confined q.address q.data h p member
    exact ⟨lo,n,hi,fun load => replies m q.address h (ok.2 load) p member⟩

theorem installEq (e : Env) (m initial : Memory) {qs : List Packet}
    (ok : ∀ q ∈ qs, Sound m q) : installAll e initial qs = install initial qs := by
  induction qs generalizing initial with
  | nil => rfl
  | cons q qs ih =>
    have one := ok q List.mem_cons_self
    have same : send e initial q = applyCall initial q := by
      cases s : q.store
      · simp [send,applyCall,s]
      · exact (details e initial q ⟨one.1,by simp [s]⟩).1
    rw [installAll,install,List.foldl_cons,List.foldl_cons,same]
    exact ih _ (fun u h => ok u (List.mem_cons_of_mem _ h))

def call (e : Env) (r : Registers) (m : Memory) (p : Route) : Option Packet := do
  let a := p.address.eval r
  match p.payload with
  | some v => return ⟨true,a,p.bytes,p.joint,v.eval r⟩
  | none => return ⟨false,a,p.bytes,p.joint,← collect m a (pieces e a p.bytes p.joint)⟩

def drive (e : Env) (r : Registers) (m : Memory) (w : Wire) : Option Trace := do
  let xs ← w.routes.mapM (call e r m)
  let ds ← w.dest.mapM (Sink.emit xs)
  let base := match w.sp with
    | some a => [(31,a.eval r)]
    | none => []
  return ⟨xs,ds.flatten,base⟩

private theorem one (e : Env) (r : Registers) (m : Memory) {u : Route} {q : Packet}
    (valid : Valid u.bytes u.joint) (ran : Route.call r m u = some q) :
    call e r m u = some q ∧ Sound m q := by
  cases payload : u.payload with
  | some v =>
    simp only [Route.call,payload,Option.pure_def,Option.some.injEq] at ran
    subst q
    exact ⟨by simp [call,payload],valid,by simp⟩
  | none =>
    simp only [Route.call,payload] at ran
    obtain ⟨v,got,ok⟩ := Option.bind_eq_some_iff.mp ran
    cases ok
    have cover := covered e (u.address.eval r) valid
    exact ⟨by simp [call,payload,collectEq m _ cover,got],valid,fun _ => got⟩

private theorem many (e : Env) (r : Registers) (m : Memory) {us : List Route} {qs : List Packet}
    (valid : ∀ p ∈ us, Valid p.bytes p.joint) (ran : us.mapM (Route.call r m) = some qs) :
    us.mapM (call e r m) = some qs ∧ ∀ q ∈ qs, Sound m q := by
  induction us generalizing qs with
  | nil => cases ran; simp
  | cons u us ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨q,f,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨tail,rest,ok⟩ := Option.bind_eq_some_iff.mp more
    cases ok
    obtain ⟨head,sound⟩ := one e r m (valid u List.mem_cons_self) f
    obtain ⟨next,all⟩ := ih (fun p h => valid p (List.mem_cons_of_mem _ h)) rest
    exact ⟨by simp [head,next],by simpa [sound] using all⟩

theorem validPlan (p : Plan) (a : Addr) (lse big : Bool) (sup : supported p = true) :
    ∀ u ∈ routes p a (joint p lse) big, Valid u.bytes u.joint := by
  simp [supported] at sup
  rcases sup.1 with (h|h)|h
  · cases pair : p.pair <;> cases simd : p.simd <;> cases lse <;>
      simp [routes,joint,pair,simd,Valid,kind,Kind.bytes,h]
  · simp [routes,h.1.1,h.1.2,Valid,kind,Kind.bytes]
  · cases pair : p.pair <;> simp [routes,joint,h.1,h.2,pair,Valid,kind,Kind.bytes]

theorem drove (e : Env) (r : Registers) (m : Memory) {w : Wire} {z : Trace}
    (valid : ∀ p ∈ w.routes, Valid p.bytes p.joint) (ran : w.run r m = some z) :
    drive e r m w = some z ∧ ∀ q ∈ z.calls, Sound m q := by
  obtain ⟨xs,ok,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨ds,out,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  obtain ⟨first,all⟩ := many e r m valid ok
  exact ⟨by simp [drive,first,out] <;> rfl,all⟩

#print axioms equivalent
#print axioms complete
#print axioms covered
#print axioms details
#print axioms installEq
#print axioms validPlan
#print axioms drove
end NiuePay.MemoryCalls.Parts
