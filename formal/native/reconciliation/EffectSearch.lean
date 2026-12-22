import EffectProgram

/-! The PNEXT search between LastActiveElement and predicate construction.
    A probe reads the fixed source mask at the current signed index. -/
namespace NiuePay.EffectSearch
open EffectProgram
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- A direct account of the short-circuit loop, recording every predicate
    request in order. The initial out-of-range case sends no request. -/
inductive Search (active : Int → Bool) (limit : Int) : Int → Int → List Int → Prop
  | stop {i} : limit ≤ i → Search active limit i i []
  | hit {i} : i < limit → active i = true → Search active limit i i [i]
  | miss {i j probes} : i < limit → active i = false →
    Search active limit (i+1) j probes → Search active limit i j (i::probes)

variable {p : Int → Bool} {a b x y : Int} {xs ys : List Int}

theorem unique (h : Search p b a x xs) (k : Search p b a y ys) :
    x = y ∧ xs = ys := by
  induction h generalizing y ys with
  | stop => cases k <;> simp_all <;> omega
  | hit => cases k <;> simp_all <;> omega
  | miss _ _ _ ih =>
    cases k with
    | stop => omega
    | hit => simp_all
    | miss _ _ t =>
      obtain ⟨rfl,rfl⟩ := ih t
      exact ⟨rfl,rfl⟩

theorem first (h : Search p b a x xs) :
    a ≤ x ∧ x ≤ max a b ∧ (x < b → p x = true) ∧
    ∀ i, a ≤ i → i < x → p i = false := by
  induction h with
  | stop => exact ⟨Int.le_refl _,by omega,by intro; omega,by intros; omega⟩
  | hit _ hit => exact ⟨Int.le_refl _,by omega,fun _ => hit,by intros; omega⟩
  | @miss i j _ _ miss _ ih =>
    obtain ⟨_,_,hit,earlier⟩ := ih
    refine ⟨by omega,by omega,hit,fun u _ _ => ?_⟩
    by_cases e : u=i
    · rwa [e]
    · exact earlier u (by omega) (by omega)

def interval (start : Int) (count : Nat) : List Int :=
  (List.range count).map (start + ↑·)

theorem interval_cons (i : Int) (n : Nat) :
    interval i (n+1) = i :: interval (i+1) n := by
  simp only [interval, List.range_succ_eq_map, List.map_cons, List.map_map,
    Int.natCast_zero, Int.add_zero]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  omega

theorem probes (h : Search p b a x xs) :
    xs = interval a ((x-a).toNat + if x < b then 1 else 0) := by
  induction h with
  | stop lt => simp [interval,show ¬ _ < _ from Int.not_lt.mpr lt]
  | hit lt _ => simp [interval,lt]
  | @miss i j t _ _ next ih =>
    have low := (first next).1
    rw [show (j-i).toNat + (if j < b then 1 else 0) =
          ((j-(i+1)).toNat + (if j < b then 1 else 0))+1 by omega,interval_cons,←ih]

/-- Local numbering of the extracted PNEXT loop. The reader compares all
    nodes, including the short-circuit choice on the back edge. -/
def e0 : Expr := (.atom 1)
def e1 : Expr := (.atom 2)
def e2 : Expr := (.app (.app (.atom 0) e0) e1)
def e3 : Expr := (.atom 5)
def e4 : Expr := (.atom 6)
def e5 : Expr := (.app (.app (.atom 4) e3) e4)
def e6 : Expr := (.app (.app (.atom 3) e5) e1)
def e7 : Expr := (.atom 8)
def e8 : Expr := (.atom 9)
def e9 : Expr := (.app (.app (.atom 7) e7) e8)
def e10 : Expr := (.atom 10)
def e11 : Expr := (.atom 12)
def e12 : Expr := (.app (.atom 11) e11)
def e13 : Expr := (.atom 13)
def e14 : Expr := (.choose e9 e12 e13)
def e15 : Expr := (.app (.app (.atom 0) e7) e1)
def e16 : Expr := (.choose e14 e15 e7)
def emitted : Stmt := (.loop 0 true e2 e6 [e2] (.cond e9 (.action 0 [e10,e7,e4]) .skip) [e16])

def e17 : Expr := (.atom 14)
def e18 : Expr := (.atom 15)
def e19 : Expr := (.app (.app (.atom 4) e3) e18)
def e20 : Expr := (.atom 17)
def e21 : Expr := (.app (.app (.atom 16) e20) e5)
def e22 : Expr := (.app (.atom 19) e19)
def e23 : Expr := (.app (.app (.atom 4) e4) e18)
def e24 : Expr := (.app (.app (.atom 20) e1) e23)
def e25 : Expr := (.app (.app (.app (.app (.atom 18) e22) e20) e23) e24)
def e26 : Expr := (.choose e21 e25 e22)
def e27 : Expr := (.atom 22)
def e28 : Expr := (.atom 23)
def e29 : Expr := (.app (.app (.app (.atom 21) e27) e28) e28)
def e30 : Expr := (.app (.app (.app (.atom 21) e27) e1) e1)
def e31 : Expr := (.atom 24)
def e32 : Expr := (.app (.app (.app (.atom 21) e27) e31) e31)
def e33 : Expr := (.atom 25)
def e34 : Expr := (.app (.app (.app (.atom 21) e27) e33) e33)
def e35 : Expr := (.atom 26)
def e36 : Expr := (.atom 27)

def suffixStmt : Stmt :=
  (.seq (.action 6 [e10,e26,e4]) (.seq (.action 5 [e34]) (.seq (.action 4 [e32])
    (.seq (.action 3 [e30]) (.seq (.action 2 [e29]) (.action 1 [e17,e19,e26]))))))

def pnext : Stmt :=
  (.seq (.action 10 []) (.seq (.action 9 [e36,e19]) (.seq (.action 8 [e17,e19])
    (.seq (.action 7 [e35,e4]) (.seq emitted suffixStmt)))))

abbrev Events := List (Nat × List Int)

/-- Replies from the three fixed reads and the SVE access gate, together
    with the mask probe and PredTest interpretations. -/
structure Inputs where
  vl : Int
  size : Int
  mask : Int
  last : Int
  probe : Int → Bool
  source : Int
  dest : Int
  operand : Int
  predTest : Int → Int → Int → Int
  enabled : Bool

structure Frame where
  current : Int
  index : Int
  reply : Bool
  trace : List Int
  events : Events
  flags : Int

inductive Value where
  | num (x : Int)
  | truth (b : Bool)
  | op (k : Nat)
  | left (k : Nat) (x : Int)
  | field (word index : Int)
  | lane (index width : Int)
  | offset (index : Int)
  | invalid

def atom (u : Inputs) (s : Frame) : Nat → Value
  | 1 => .num u.last
  | 2 => .num 1
  | 5 => .num u.vl
  | 6 => .num u.size
  | 8 => .num s.current
  | 9 => .num s.index
  | 10 => .num u.mask
  | 12 => .truth s.reply
  | 13 => .truth false
  | 14 => .num u.dest
  | 15 => .num 8
  | 17 => .num s.current
  | 22 => .num s.flags
  | 23 => .num 0
  | 24 => .num 2
  | 25 => .num 3
  | 26 => .num u.operand
  | 27 => .num u.source
  | k => .op k

def bit (n i : Int) := (n / (2 ^ i.toNat)) % 2

def applyValue : Value → Value → Value
  | .op 11, .truth b => .truth (!b)
  | .op 19, .num _ => .num 0
  | .op k, .num n => .left k n
  | .left 0 x, .num n => .num (x+n)
  | .left 3 x, .num n => .num (x-n)
  | .left 4 x, .num n => .num (x/n)
  | .left 7 x, .num n => .truth (x == n)
  | .left 16 x, .num n => .truth (decide (x < n))
  | .left 18 0, .num i => .offset i
  | .offset i, .num w => .lane i w
  | .lane i w, .num 1 => .num (2 ^ (i*w).toNat)
  | .left 20 x, .num _ => .num x
  | .left 21 x, .num i => .field x i
  | .field x i, .num j => if i==j then .num (bit x i) else .invalid
  | _, _ => .invalid

def send (u : Inputs) : Nat → List Value → Frame → Result Frame
  | 0, [.num m,.num i,.num w],s =>
    if m==u.mask && w==u.size then
      (.normal,{s with reply := u.probe i, trace := s.trace ++ [i]})
    else (.abort,s)
  | 1, [.num d,.num w,.num v],s => (.normal,{s with events := s.events ++ [(1,[d,w,v])]})
  | 6, [.num m,.num v,.num e],s =>
    (.normal,{s with flags := u.predTest m v e, events := s.events ++ [(6,[m,v,e])]})
  | 7, [.num v,.num e],s => (.normal,{s with events := s.events ++ [(7,[v,e])]})
  | 8, [.num d,.num w],s => (.normal,{s with events := s.events ++ [(8,[d,w])]})
  | 9, [.num v,.num w],s => (.normal,{s with events := s.events ++ [(9,[v,w])]})
  | 10, [],s =>
    (if u.enabled then .normal else .raised,{s with events := s.events ++ [(10,[])]})
  | k,[.num v],s =>
    if 2 ≤ k ∧ k ≤ 5 then (.normal,{s with events := s.events ++ [(k,[v])]})
    else (.abort,s)
  | _,_,s => (.abort,s)

def machine (u : Inputs) : Model Value Frame where
  atom := atom u
  app := applyValue
  number := fun | .num n => n | _ => 0
  truth := fun | .truth t => t | _ => false
  send := send u
  index := fun _ i s => {s with index := i}
  cells := fun | 0, [.num n], s => {s with current := n} | _,_,s => s
  close := fun _ s => s

def tick (u : Inputs) (r : Result Frame) (i : Int) : Result Frame :=
  let m := machine u
  resume r fun t =>
    resume (run m (.cond e9 (.action 0 [e10,e7,e4]) .skip) (m.index 0 i t)) fun z =>
      (.normal,m.cells 0 (values m z [e16]) z)

theorem skip_tick (u : Inputs) (s : Frame) (i : Int) (h : s.current ≠ i) :
    tick u (.normal,s) i = (.normal,{s with index := i}) := by
  simp [tick, run, values, eval, resume, machine, e16,e15,e14,e13,e12,e11,e9,e8,e7,
    atom, applyValue, h]

theorem probe_tick (u : Inputs) (s : Frame) (i : Int) (h : s.current = i) :
    tick u (.normal,s) i = (.normal,{s with
      index := i, trace := s.trace ++ [i],
      reply := u.probe i, current := if u.probe i then i else i+1}) := by
  cases e : u.probe i <;> simp [tick, run, values, eval, resume, machine, e1,e4,
    e16,e15,e14,e13,e12,e11,e10,e9,e8,e7, atom, applyValue, send, h,e]

theorem frozen (u : Inputs) (s : Frame) (i : Int) (n : Nat) (done : s.current < i) :
    ∃ z, (interval i n).foldl (tick u) (.normal,s) = (.normal,z) ∧
         z.current = s.current ∧ z.trace = s.trace ∧ z.events = s.events := by
  induction n generalizing s i with
  | zero => exact ⟨s,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [interval_cons,List.foldl_cons,skip_tick u _ _ (by omega)]
    exact ih _ _ (show s.current < i+1 by omega)

/-- The counter and limit here are independent arbitrary signed integers.
    The frame can contain an arbitrary old cursor, reply and trace. -/
theorem unfold_search (u : Inputs) (s : Frame) (i limit : Int) (n : Nat)
    (counter : s.current = i) (len : n = (limit-i).toNat) :
    ∃ z events, (interval i n).foldl (tick u) (.normal,s) = (.normal,z) ∧
      z.events = s.events ∧ z.trace = s.trace ++ events ∧ Search u.probe limit i z.current events := by
  induction n generalizing s i with
  | zero =>
    refine ⟨s,[],rfl,rfl,by simp,?_⟩
    rw [counter]
    exact .stop (by omega)
  | succ n ih =>
    have inRange : i < limit := by omega
    rw [interval_cons,List.foldl_cons,probe_tick _ _ _ counter]
    cases answer : u.probe i with
    | true =>
      let v : Frame := {s with
        index := i, trace := s.trace ++ [i], reply := true, current := i}
      obtain ⟨z,run,eq,obs,prior⟩ := frozen u v (i+1) n (show i < i+1 by omega)
      refine ⟨z,[i],run,prior,obs,?_⟩
      rw [eq]
      exact .hit inRange answer
    | false =>
      let v : Frame := {s with
        index := i, trace := s.trace ++ [i], reply := false, current := i+1}
      obtain ⟨z,events,run,prior,obs,rest⟩ := ih v (i+1) rfl (by omega)
      refine ⟨z,i::events,run,prior,?_,.miss inRange answer rest⟩
      simp [obs,v]

def start (u : Inputs) := u.last + 1
def limit (u : Inputs) := u.vl / u.size

theorem decode (u : Inputs) (s : Frame) :
    run (machine u) emitted s =
    (interval (start u) ((limit u - start u).toNat)).foldl (tick u)
      (.normal,{s with current := start u}) := by
  change resume ((indices true (start u) (limit u - 1)).foldl
    (tick u) (.normal,{s with current := start u})) (fun z => (.normal,z)) = _
  rw [show indices true (start u) (limit u - 1) =
      interval (start u) ((limit u - start u).toNat) by
    simp only [indices,interval,if_true]
    rw [show limit u - 1 - start u + 1 = limit u - start u by omega]]
  generalize List.foldl .. = r
  obtain ⟨status,z⟩ := r
  cases status <;> rfl

def observe (r : Result Frame) := (r.1,r.2.current,r.2.trace)

theorem total (u : Inputs) (s : Frame) :
    ∃ result events, Search u.probe (limit u) (start u) result events ∧
      observe (run (machine u) emitted s) = (.normal,result,s.trace ++ events) := by
  obtain ⟨z,events,eq,_,obs,h⟩ := unfold_search u {s with current := start u}
    (start u) (limit u) _ rfl rfl
  refine ⟨z.current,events,h,?_⟩
  rw [decode,eq]
  exact congrArg (fun t => (Status.normal,z.current,t)) obs

theorem exact_search (u : Inputs) (s : Frame) (result : Int) (events : List Int) :
    Search u.probe (limit u) (start u) result events ↔
      observe (run (machine u) emitted s) = (.normal,result,s.trace ++ events) := by
  obtain ⟨x,t,h,r⟩ := total u s
  constructor
  · intro source
    obtain ⟨rfl,rfl⟩ := unique h source
    exact r
  · intro dest
    rw [r] at dest
    obtain ⟨_,rest⟩ := Prod.mk.inj dest
    obtain ⟨e1,obs⟩ := Prod.mk.inj rest
    rw [←e1,←List.append_cancel_left obs]
    exact h

def exampleRun (a b hit : Int) : Status × Int × List Int :=
  let u : Inputs := ⟨b,1,91,a-1,(· == hit),0,0,0,fun _ _ _ => 0,true⟩
  observe (run (machine u) emitted ⟨41,-1,true,[],[],0⟩)

theorem controls :
    exampleRun (-2) 4 0 = (.normal,0,[-2,-1,0]) ∧
    exampleRun 4 4 4 = (.normal,4,[]) ∧
    exampleRun 6 4 6 = (.normal,6,[]) ∧
    exampleRun 2 5 5 = (.normal,5,[2,3,4]) ∧
    exampleRun 0 4 0 = (.normal,0,[0]) := by decide +kernel

def value (u : Inputs) (i : Int) :=
  if i < limit u then (2 : Int) ^ (i * (u.size / 8)).toNat else 0

def finishFlags (u : Inputs) (i : Int) :=
  u.predTest u.mask (value u i) u.size

def initialEvents (u : Inputs) : Events :=
  [(10,[]),(9,[u.source,u.vl/8]),(8,[u.dest,u.vl/8]),(7,[u.operand,u.size])]

def finalEvents (u : Inputs) (i : Int) : Events :=
  let f := finishFlags u i
  [(6,[u.mask,value u i,u.size]),(5,[bit f 3]),(4,[bit f 2]),
   (3,[bit f 1]),(2,[bit f 0]),(1,[u.dest,u.vl/8,value u i])]

theorem result_value (u : Inputs) (s : Frame) :
    eval (machine u) s e26 = .num (value u s.current) := by
  simp only [e26, eval]
  change (if decide (s.current < limit u) then
    Value.num (2^(s.current * (u.size/8)).toNat) else .num 0) = _
  simp [value]
  split <;> rfl

def written (u : Inputs) (s : Frame) : Frame :=
  {s with
    flags := finishFlags u s.current
    events := s.events ++ finalEvents u s.current}

theorem suffix (u : Inputs) (s : Frame) :
    run (machine u) suffixStmt s = (.normal,written u s) := by
  simp only [suffixStmt, run, values, List.map_cons, List.map_nil, result_value]
  simp [eval, atom, applyValue, resume, machine, send, e1,e4,e10,e17,e19,e18,e3,
    e27,e28,e29,e30,e31,e32,e33,e34, written,finalEvents,finishFlags]

theorem disabled (u : Inputs) (s : Frame) (h : u.enabled = false) :
    run (machine u) pnext s = (.raised,{s with events := s.events ++ [(10,[])]}) := by
  simp only [pnext,run,values,List.map_nil,machine,send,h,resume]
  rfl

def afterReads (u : Inputs) (s : Frame) : Frame :=
  {s with events := s.events ++ initialEvents u}

theorem enabled (u : Inputs) (s : Frame) (h : u.enabled = true) :
    run (machine u) pnext s = resume (run (machine u) emitted (afterReads u s))
      (fun z => (.normal,written u z)) := by
  have done : run (machine u) suffixStmt = fun z => (.normal,written u z) :=
    funext (suffix u)
  simp only [pnext,run,done,values,List.map_cons,List.map_nil]
  simp [eval, atom, applyValue, resume, machine, send, e3,e4,e17,e19,e18,e35,e36,
    h,initialEvents,afterReads]

theorem complete (u : Inputs) (s : Frame) (h : u.enabled = true) :
    ∃ (z : Frame) (events : List Int), run (machine u) pnext s = (.normal,z) ∧
      Search u.probe (limit u) (start u) z.current events ∧
      z.trace = s.trace ++ events ∧ z.flags = finishFlags u z.current ∧
      z.events = s.events ++ initialEvents u ++ finalEvents u z.current := by
  rw [enabled u s h,decode]
  obtain ⟨t,events,eq,prior,obs,path⟩ := unfold_search u
    {afterReads u s with current := start u} (start u) (limit u) _ rfl rfl
  rw [eq]
  exact ⟨written u t,events,rfl,path,obs,rfl,congrArg (· ++ finalEvents u t.current) prior⟩

#print axioms result_value
#print axioms suffix
#print axioms disabled
#print axioms enabled
#print axioms complete

/-! Concrete predicate register interpretation. The two input registers
    are read before the update, including when source and destination
    coincide. High predicate bits follow the retained-upper-bits choice. -/
def descending (active : Int → Bool) : Nat → Int
  | 0 => -1
  | n+1 => if active n then n else descending active n

theorem last_found (active : Int → Bool) (n : Nat) :
    let j := descending active n;
    -1 ≤ j ∧ j < n ∧ (0 ≤ j → active j = true) ∧
      ∀ i : Int, j < i → i < n → active i = false := by
  induction n with
  | zero =>
    simp only [descending]
    exact ⟨by omega,by omega,by intro;omega,by intros;omega⟩
  | succ n ih =>
    simp only [descending]
    split
    · rename_i hit
      exact ⟨by omega,by omega,fun _ => hit,by intros;omega⟩
    · rename_i miss
      obtain ⟨low,high,yes,no⟩ := ih
      refine ⟨low,by omega,yes,fun i _ _ => ?_⟩
      by_cases same : i = n
      · rw [same]
        exact (Bool.not_eq_true _).mp miss
      · exact no i (by omega) (by omega)

def lane (m e i : Int) := bit m (i * (e/8)) == 1
def count (vl e : Int) := (vl/8/(e/8)).toNat
def modulus (vl : Int) := (2:Int) ^ (vl/8).toNat

def flags (vl m v e : Int) : Int :=
  let n := count vl e
  let elems := interval 0 n
  let firstLane := elems.find? (lane m e)
  let lastLane := descending (lane m e) n
  let negative := firstLane.any (lane v e)
  let zero := !(elems.any (fun i => lane m e i && lane v e i))
  let carry := lastLane < 0 || !lane v e lastLane
  (if negative then 8 else 0) + (if zero then 4 else 0) + (if carry then 2 else 0)

structure Bank where
  vl : Int
  size : Int
  src : Int
  dst : Int
  reg : Int → Int
  enabled : Bool

def Bank.read (b : Bank) (r : Int) := b.reg r % modulus b.vl

def Bank.input (b : Bank) : Inputs :=
  ⟨b.vl,b.size,b.read b.src,descending (lane (b.read b.dst) b.size) (count b.vl b.size),
   lane (b.read b.src) b.size,b.src,b.dst,b.read b.dst,flags b.vl,b.enabled⟩

def Bank.update (b : Bank) (i reg : Int) : Int :=
  if reg == b.dst then value b.input i + modulus b.vl * (b.reg reg / modulus b.vl)
  else b.reg reg

def Width (e : Int) := e = 8 ∨ e = 16 ∨ e = 32 ∨ e = 64

theorem dimensions (vl e : Int) (w : Width e) (v : 8 ≤ vl) :
    (count vl e : Int) = vl/e ∧
    ∀ i : Int, 0 ≤ i → i < vl/e → 0 ≤ i*(e/8) ∧ i*(e/8) < vl/8 := by
  unfold count
  rcases w with rfl|rfl|rfl|rfl <;> refine ⟨by omega,fun i _ _ => ?_⟩ <;>
    simp <;> omega

theorem starting_lane (b : Bank) (w : Width b.size) (v : 8 ≤ b.vl) :
    0 ≤ start b.input ∧ start b.input ≤ limit b.input ∧
      ∀ i, start b.input ≤ i → i < limit b.input → lane (b.read b.dst) b.size i = false := by
  have dim := (dimensions b.vl b.size w v).1
  obtain ⟨lo,hi,_,noneAfter⟩ := last_found (lane (b.read b.dst) b.size) (count b.vl b.size)
  simp only [start,limit,Bank.input]
  exact ⟨by omega,by omega,fun i _ _ => noneAfter i (by omega) (by omega)⟩

theorem sampled (h : Search p b a x xs) (i : Int) (mem : i ∈ xs) : a ≤ i ∧ i < b := by
  induction h with
  | stop => simp at mem
  | hit => simp at mem; omega
  | miss _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · have := ih h
      omega

theorem live_bits (b : Bank) (w : Width b.size) (v : 8 ≤ b.vl)
    (h : Search b.input.probe (limit b.input) (start b.input) x xs) :
    (∀ i ∈ xs, 0 ≤ i*(b.size/8) ∧ i*(b.size/8) < b.vl/8) ∧
    0 ≤ value b.input x ∧ value b.input x < modulus b.vl := by
  have low := (starting_lane b w v).1
  have dim := (dimensions b.vl b.size w v).2
  constructor
  · intro i mem
    have bound := sampled h i mem
    exact dim i (by omega) bound.2
  unfold value modulus
  split
  · rename_i valid
    have xlo := (first h).1
    have inside := (dim x (by omega) valid).2
    exact ⟨Int.le_of_lt (Int.pow_pos (by decide)),
      Int.pow_lt_pow_of_lt (by decide) (show (x*(b.size/8)).toNat < (b.vl/8).toNat by omega)⟩
  · exact ⟨by decide,Int.pow_pos (by decide)⟩

theorem preserve_bank (b : Bank) (w : Width b.size) (v : 8 ≤ b.vl)
    (h : Search b.input.probe (limit b.input) (start b.input) x xs) :
    b.update x b.dst % modulus b.vl = value b.input x ∧
    b.update x b.dst / modulus b.vl = b.reg b.dst / modulus b.vl ∧
    ∀ i, i ≠ b.dst → b.update x i = b.reg i := by
  obtain ⟨_,lo,hi⟩ := live_bits b w v h
  have pos : 0 < modulus b.vl := Int.pow_pos (by decide)
  simp only [Bank.update,beq_self_eq_true,if_true]
  refine ⟨?_,?_,fun i diff => by simp [diff]⟩
  · rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo hi]
  · rw [Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt lo hi,Int.zero_add]

#print axioms last_found
#print axioms dimensions
#print axioms starting_lane
#print axioms sampled
#print axioms live_bits
#print axioms preserve_bank

theorem pnexec (b : Bank) (s : Frame) (w : Width b.size) (v : 8 ≤ b.vl)
    (h : b.enabled = true) :
    ∃ (z : Frame) (events : List Int),
      run (machine b.input) pnext s = (.normal,z) ∧
      Search (lane (b.read b.src) b.size) (limit b.input) (start b.input) z.current events ∧
      z.trace = s.trace ++ events ∧
      z.events = s.events ++ initialEvents b.input ++ finalEvents b.input z.current ∧
      z.flags = flags b.vl (b.read b.src) (value b.input z.current) b.size ∧
      b.update z.current b.dst % modulus b.vl = value b.input z.current ∧
      b.update z.current b.dst / modulus b.vl = b.reg b.dst / modulus b.vl ∧
      ∀ i, i ≠ b.dst → b.update z.current i = b.reg i := by
  obtain ⟨z,events,eq,search,trace,test,accesses⟩ := complete b.input s h
  exact ⟨z,events,eq,search,trace,accesses,test,preserve_bank b w v search⟩

def exercise (src mask dest : Int) : Status × List Int × Int × Int :=
  let b : Bank := ⟨128,32,src,5,fun i => if i==5 then dest else mask,true⟩
  let (r,z) := run (machine b.input) pnext ⟨5,-1,true,[],[],14⟩
  (r,z.trace,b.update z.current b.dst,z.flags)

theorem examples :
    exercise 3 257 65537 = (.normal,[1,2],65792,0) ∧
    exercise 5 0 65537 = (.normal,[1,2,3],65536,6) ∧
    exercise 3 4096 65536 = (.normal,[0,1,2,3],69632,8) := by decide +kernel

#print axioms pnexec
#print axioms examples

#print axioms unique
#print axioms first
#print axioms interval_cons
#print axioms probes
#print axioms skip_tick
#print axioms probe_tick
#print axioms frozen
#print axioms unfold_search
#print axioms decode
#print axioms total
#print axioms exact_search
#print axioms controls
end NiuePay.EffectSearch
