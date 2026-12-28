import DataStaticOps

/-! Statements. Each checked statement either has its static successor or
    stops with a language fault. A checked `Switch` always finds an arm. -/
namespace Makoto.S1.Raw.Full.Static
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {p : Program} {f : Func} {st u w0 : St} {s t : Store} {l : Nat} {d : LocalDecl}
variable {v w x y : Value} {q : Place} {ty : Ty} {o : Operand} {moved : Bool}

theorem granted {β : Type} {b : Bool} {e : Fault} {g : Unit → X β} {Q : β → Prop} (yes : b = true)
    (next : Safe (g ()) Q) : Safe (require b e >>= g) Q := by subst yes; exact next

theorem refused' {β : Type} {b : Bool} {e : Fault} {g : Unit → X β} {Q : β → Prop} (no : b = false)
    (known : Named e) : Safe (require b e >>= g) Q := by subst no; exact known

theorem stores {l : Nat} (lt : l < s.locals.length) (x : Value) : ∃ t, s.replace l x = some t :=
  ⟨_,by simp [Store.replace,lt,guard]; rfl⟩

theorem slotLt (at' : s.locals[l]? = some v) : l < s.locals.length := (List.getElem?_eq_some_iff.mp at').choose

/-- A complete value enters a whole local. -/
theorem entered' (m : Models p f st s) (ok : bind p f st l ty = some u) (good : Has p false ty v) :
    ∃ t, s.replace l v = some t ∧ assign s ⟨l,[]⟩ v = some t ∧ st.set l true true = some u ∧ Models p f u t := by
  simp only [bind,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
  obtain ⟨d,decl,_,⟨rfl,free,_⟩,set'⟩ := ok
  have lt : l < s.locals.length := by rw [m.size]; exact (List.getElem?_eq_some_iff.mp decl).choose
  have at' := List.getElem?_eq_getElem lt
  obtain ⟨t,store⟩ := stores lt v
  have none : (s.locals[l]).owners = [] := free.elim (m.none l _ · at') fun plain =>
    freeOwners plain (m.typed l _ d at' decl)
  refine ⟨t,store,?_,set',setModels m set' decl store (widen good) (fun _ => hasLive good) (by simp)⟩
  simp [assign,locate,at',resolve,get,hasLive good,none,guard,patch,store]

theorem spotSingle (types : spot p f st q = some ty) (one : solo q.proj = true) : place p f st q = some ty := by
  simpa [spot,singleCut one] using types

theorem rowSingle {w : Row} (found : rowAt s q = some w) : (cut q.proj).isNone = solo q.proj := by
  cases one : solo q.proj with
  | true => rw [singleCut one]; rfl
  | false =>
    cases whole : cut q.proj with
    | some => rfl
    | none =>
      simp only [rowAt,whole,Option.bind_eq_bind,Option.bind_eq_some_iff] at found
      obtain ⟨⟨_,_,_⟩,found,_⟩ := found
      rw [locatedSingle found] at one; contradiction

theorem rowWhole {w : Row} (found : rowAt s q = some w) (one : solo q.proj = true) :
    w.lo = 0 ∧ w.hi = w.elems.length ∧ Walk s q.localId [] w.root q.proj w.path (.node w.kind w.elems) := by
  simp only [rowAt,singleCut one,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at found
  obtain ⟨⟨_,_,⟨_,_⟩⟩,found,_,_,rfl⟩ := found
  exact ⟨rfl,rfl,locatedWalk found⟩

/-- A new check is about the array that is at the place now. -/
theorem noted {z : Proj} {n : Option Nat} {r : Store} {w : Row} (m : Models p f st t) (found : rowAt r q = some w)
    (size : ∀ k, n = some k → w.hi - w.lo = k) (same : ∀ d, mentions d q.proj = true → Agree r t d)
    (slot : t.locals[q.localId]? = r.locals[q.localId]?)
    (marks : solo q.proj = true → Marks t q.localId w.path w.elems.length z) :
    Models p f (st.measured q z n) t := by
  unfold St.measured
  split
  · rename_i one
    obtain ⟨lo,hi,go⟩ := rowWhole found one
    refine ⟨m.size,m.typed,m.full,m.none,m.clean,m.fact,?_⟩
    intro z' q' n' here
    rcases List.mem_cons.mp here with eq | here
    · cases eq
      refine ⟨w.path,w.elems.length,?_,marks one,?_⟩
      · rw [← routed go one]
        exact (rerouted fun d hit => (same d hit).1).symm
      · cases n with
        | some k => have := size k rfl; rw [lo,hi] at this; simpa using this
        | none =>
          intro v pi y at' go' _
          rw [slot,(rowed found).1] at at'
          cases at'
          have := (sameWalk (carried go' fun d hit => (same d hit).symm) go one).2
          rw [this]; rfl
    · exact m.index z' q' n' here
  · exact m

theorem recordsDst {w : Row} {ds : List (Nat × Nat)} {e : Ticket} (h : e ∈ records q w ds) : ∃ d ∈ ds, e.dst = d.1 := by
  unfold records at h
  split at h
  · obtain ⟨d,inside,rfl⟩ := List.mem_map.mp h; exact ⟨d,inside,rfl⟩
  · simp at h

/-- Checks for other locals do not matter to an index local. -/
theorem unrecorded {extra : List Ticket} {d : Nat} (far : ∀ e ∈ extra, e.dst ≠ d) (h : Agree s t d) :
    Agree s {t with tickets := extra ++ t.tickets} d :=
  ⟨h.1,fun r eq => by
    simp only [List.mem_append]
    exact ⟨fun old => .inr ((h.2 r eq).mp old),fun new => (h.2 r eq).mpr (new.resolve_left fun e => far r e eq)⟩⟩

theorem natOf {l : Nat} {i : Int} (at' : s.locals[l]? = some (number i .Usize)) (low : 0 ≤ i) : s.nat l = some i.toNat := by
  simp [Store.nat,at',number,guard,low]

/-- The value of a checked place moves out. The dropped part that remains is
    the state after `gap`. -/
theorem takes (m : Models p f st s) (types : spot p f st q = some ty) (safe : st.ready q = true)
    (gap : st.gap q = some u) : ∃ v t, Full.take s q false = some (v,t) ∧ Has p false ty v ∧ Models p f u t := by
  cases part : cut q.proj with
  | some cutting =>
    -- Only elements move.
    obtain ⟨base,lo,hi⟩ := cutting
    obtain ⟨e,rfl⟩ : ∃ e, ty = .Slice e := by
      simp only [spot,part,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,Option.some.injEq,Prod.exists] at types
      obtain ⟨_,_,t,_,_,_,_,rfl⟩ := types
      exact ⟨t,rfl⟩
    have far : solo q.proj = false := cutSingle part
    obtain ⟨d,w,win⟩ := windowed (e := e) (n := none) m types (by simp [row,strip]) (readyReaches safe)
      fun _ _ _ _ at' go => readyFull m safe at' go
    obtain ⟨slot,seen,isRow,low,high⟩ := rowed win.found
    have live := intactRow m win.found safe
    have holes : (List.replicate (w.hi-w.lo) empty).length = w.hi - w.lo := by simp
    obtain ⟨z,write⟩ : ∃ z, w.fill (List.replicate (w.hi-w.lo) empty) = some z := writes seen
    obtain ⟨t,store⟩ := stores (slotLt slot) z
    have bare : ∀ y ∈ List.replicate (w.hi-w.lo) empty, y.owners = [] := fun y inside => by
      rw [List.eq_of_mem_replicate inside]; exact noHole
    have change := rowChange (bare := True) win.found holes (fun _ => ⟨bare,fun one => by rw [far] at one; cases one⟩) write
    have models := writeModels m (emptied gap fun _ => trivial) slot (by
        have : depth q false = depth q true := by simp [depth,far]
        rw [this]; exact change) store win.decl
      (win.back _ z holes (fun y inside => by rw [List.eq_of_mem_replicate inside]; exact .gap rfl) write)
    have good : Has p false (.Slice e) w.value := .slice (by
        simp only [List.length_drop,List.length_take]
        have : min w.hi w.elems.length - w.lo = w.hi - w.lo := by omega
        rw [this]
        exact win.small rfl)
      fun x inside => complete (win.inner x (List.mem_of_mem_take (List.mem_of_mem_drop inside))) (live x inside)
    refine ⟨w.value,t,?_,good,models⟩
    simp only [Full.take,partly,part,Option.isSome_some,Bool.or_true,if_true,win.found,Option.bind_eq_bind,Option.bind_some,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,allowed]
    exact ⟨(),hasLive good,z,write,t,store,rfl⟩
  | none =>
    -- The whole value moves.
    simp only [spot,part] at types
    obtain ⟨v,d,pi,x,at',decl,go,found,typed,good,back⟩ := complete' m types safe
    obtain ⟨w,write⟩ := writes (new := empty) (reads go)
    obtain ⟨r,store⟩ := stores (slotLt at') w
    refine ⟨x,r,?_,good,writeModels m (emptied gap fun _ => noHole) at' (nodeChange go (locatedSingle found) write) store decl
      (back empty w (.gap rfl) write)⟩
    simp [Full.take,partly,part,found,hasLive good,guard,write,store]

/-- What a statement without its own control flow leaves behind. -/
def After (p : Program) (f : Func) (u : St) (d : Change) : Prop :=
  d.advice = {} ∧ d.result = none ∧ Models p f u d.data

theorem atomicOk {k : StmtKind} (m : Models p f st s) (ok : atomic p f st k = some u) :
    Safe (perform f s k) (After p f u) := by
  cases k <;> simp only [atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded,Option.pure_def,
    Option.some.injEq,Prod.exists,reduceCtorEq] at ok
  case Let dst rv =>
    obtain ⟨d,decl,w,made,ok⟩ := ok
    refine Safe.bind (rvalueOk m made) ?_
    rintro ⟨v,r⟩ ⟨good,m⟩
    obtain ⟨t,_,stored,_,m⟩ := entered' m ok good
    exact Safe.bind (needed stored (P := (· = t)) rfl) (by rintro _ rfl; exact ⟨rfl,rfl,m⟩)
  case Assign q o =>
    obtain ⟨d,decl,_,⟨open',later⟩,t,w,first,ok⟩ := ok
    obtain ⟨v,r,read,good,m⟩ := operandOk m first
    refine Safe.bind (needed decl (P := (· = d)) rfl) ?_
    rintro _ rfl
    refine granted (by simp [open',later]) ?_
    refine Safe.bind (needed read (P := (· = (v,r))) rfl) ?_
    rintro _ rfl
    split at ok
    · rename_i root
      obtain ⟨t',_,stored,_,m⟩ := entered' m ok good
      have eq : q = ⟨q.localId,[]⟩ := by cases q; simp_all
      rw [← eq] at stored
      exact Safe.bind (needed stored (P := (· = t')) rfl) (by rintro _ rfl; exact ⟨rfl,rfl,m⟩)
    · simp only [Option.bind_eq_some_iff,guarded] at ok
      obtain ⟨_,⟨safe,types,free⟩,fill⟩ := ok
      obtain ⟨v0,d',pi,x,at',decl',go,found,typed,old,back⟩ := located m types safe
      obtain ⟨w',write⟩ := writes (new := v) (reads go)
      obtain ⟨t',store⟩ := stores (slotLt at') w'
      have none : x.owners = [] := by
        rcases free with gone | plain
        · exact m.clean q v0 pi x (by simpa using gone) at' go
        · exact freeOwners plain old
      have done := writeModels m (filled' fill (hasLive good) fun plain => freeOwners plain good) at'
        (nodeChange go (locatedSingle found) write) store decl' (back v w' (widen good) write)
      have stored : assign r q v = some t' := by
        simp [assign,found,hasLive good,none,guard,write,store]
      exact Safe.bind (needed stored (P := (· = t')) rfl) (by rintro _ rfl; exact ⟨rfl,rfl,done⟩)
  case Drop q =>
    obtain ⟨t,types,_,⟨safe,_,_⟩,ok⟩ := ok
    split at ok
    · rename_i root
      have one : solo q.proj = true := by rw [root]; rfl
      obtain ⟨v,d,pi,x,at',decl,go,found,typed,good,back⟩ := complete' m (spotSingle types one) safe
      obtain ⟨r,store⟩ := stores (slotLt at') empty
      have : pi = [] ∧ x = v := by rw [root] at go; exact sameWalk go .here rfl
      obtain ⟨rfl,rfl⟩ := this
      have gone : dropAt s q = some {r with retired := x.owners ++ r.retired} := by
        simp [dropTakes,Full.take,partly,singleCut one,found,hasLive good,guard,patch,store]
      refine Safe.bind (needed gone (P := (· = _)) rfl) ?_
      rintro _ rfl
      exact ⟨rfl,rfl,retire (setModels m ok decl store (.gap rfl) (by simp) fun _ => noHole)⟩
    · simp only [Option.bind_eq_some_iff] at ok
      obtain ⟨z,gap,ok⟩ := ok
      obtain ⟨v,r,took,_,models⟩ := takes m types safe gap
      have gone : dropAt s q = some {r with retired := v.owners ++ r.retired} := by simp [dropTakes,took]
      refine Safe.bind (needed gone (P := (· = _)) rfl) ?_
      rintro _ rfl
      exact ⟨rfl,rfl,collapseModels (retire models) ok⟩
  case BoundsCheck dst o q =>
    obtain ⟨t,b,first,a,types,e,n,shape,_,⟨temp,rfl,safe,fresh,ne⟩,c,bound,rfl⟩ := ok
    obtain ⟨v,r,read,good,m⟩ := operandOk m first
    obtain ⟨i,rfl,range⟩ := isNumber good
    obtain ⟨d,w,win⟩ := windowed m types shape (readyReaches safe) fun _ _ _ _ at' go => readyFull m safe at' go
    refine granted temp ?_
    refine Safe.bind (needed read (P := (· = (number i .Usize,r))) rfl) ?_
    rintro _ rfl
    simp only [number,win.found]
    by_cases inside : 0 ≤ i ∧ i < (w.hi-w.lo : Nat)
    · refine granted (by simpa using inside) ?_
      obtain ⟨t',store,stored,set',m2⟩ := entered' m bound (.number range)
      refine Safe.bind (needed stored (P := (· = t')) rfl) ?_
      intro z eq
      rw [eq]
      obtain ⟨pins,_,_,holes,_,index⟩ := setUnfold set'
      have m3 := recorded (ids := t'.retired) (extra := records q w [(dst,i.toNat)]) m2 (fun e here => by
        obtain ⟨_,at',eq⟩ := recordsDst here
        simp only [List.mem_singleton] at at'
        rw [eq,at']
        exact ⟨fun h here => by obtain ⟨old,ne⟩ := (holes h).mp here; exact pins h old ne,fun e here => (index e here).2.2.1⟩)
      have other : ∀ d, mentions d q.proj = true → d ≠ dst := fun d hit eq => by
        rw [eq] at hit; simp [hit] at fresh
      refine ⟨rfl,rfl,noted m3 win.found win.size (fun d hit => ?_) 
        (show t'.locals[q.localId]? = _ from slotNe store (Ne.symm ne)) fun one => ?_⟩
      · refine unrecorded (fun e here eq => ?_) (agreeing store (other d hit))
        obtain ⟨_,at',eq'⟩ := recordsDst here
        simp only [List.mem_singleton] at at'
        rw [at'] at eq'
        exact other d hit (eq.symm.trans eq')
      · obtain ⟨lo,hi,_⟩ := rowWhole win.found one
        rw [lo,hi] at inside
        refine ⟨i.toNat,natOf (show t'.locals[dst]? = some (number i .Usize) from slotEq store) inside.1,?_,by omega⟩
        simp [records,singleCut one]
    · exact refused' (by simpa using inside) (by simp [Named])
  case RangeCheck q lo hi a b =>
    obtain ⟨t1,u1,first,t2,u2,second,ty,types,e,n,shape,_,⟨ta,tb,ab,rfl,rfl,safe⟩,_,⟨freshA,freshB,neA,neB⟩,c1,boundA,c2,boundB,rfl⟩ := ok
    obtain ⟨v1,r1,read1,good1,m⟩ := operandOk m first
    obtain ⟨i,rfl,range1⟩ := isNumber good1
    obtain ⟨v2,r2,read2,good2,m⟩ := operandOk m second
    obtain ⟨j,rfl,range2⟩ := isNumber good2
    obtain ⟨d,w,win⟩ := windowed m types shape (readyReaches safe) fun _ _ _ _ at' go => readyFull m safe at' go
    refine granted (by simp [ta,tb,ab]) ?_
    refine Safe.bind (needed read1 (P := (· = (number i .Usize,r1))) rfl) ?_
    rintro _ rfl
    simp only [number]
    refine Safe.bind (needed read2 (P := (· = (number j .Usize,r2))) rfl) ?_
    rintro _ rfl
    simp only [number,win.found]
    by_cases inside : 0 ≤ i ∧ i ≤ j ∧ j ≤ (w.hi-w.lo : Nat)
    · refine granted (by simpa using inside) ?_
      obtain ⟨s1,store1,stored1,set1,m1⟩ := entered' m boundA (.number range1)
      obtain ⟨s2,store2,stored2,set2,m2⟩ := entered' m1 boundB (.number range2)
      refine Safe.bind (needed stored1 (P := (· = s1)) rfl) ?_
      intro z eq
      rw [eq]
      refine Safe.bind (needed stored2 (P := (· = s2)) rfl) ?_
      intro z eq
      rw [eq]
      obtain ⟨pins1,_,_,holes1,_,index1⟩ := setUnfold set1
      obtain ⟨pins2,_,_,holes2,_,index2⟩ := setUnfold set2
      have m3 := recorded (ids := s2.retired) (extra := records q w [(a,i.toNat),(b,j.toNat)]) m2 (fun e here => by
        obtain ⟨_,at',eq⟩ := recordsDst here
        simp only [List.mem_cons,List.not_mem_nil,or_false] at at'
        rw [eq]
        rcases at' with at' | at' <;> rw [at']
        · exact ⟨fun h here => by
            obtain ⟨old,_⟩ := (holes2 h).mp here
            obtain ⟨old,ne⟩ := (holes1 h).mp old
            exact pins1 h old ne,fun e here => (index1 e (index2 e here).1).2.2.1⟩
        · exact ⟨fun h here => by obtain ⟨old,ne⟩ := (holes2 h).mp here; exact pins2 h old ne,
            fun e here => (index2 e here).2.2.1⟩)
      have other : ∀ d, mentions d q.proj = true → d ≠ a ∧ d ≠ b := fun d hit =>
        ⟨fun eq => by rw [eq] at hit; simp [hit] at freshA,fun eq => by rw [eq] at hit; simp [hit] at freshB⟩
      refine ⟨rfl,rfl,noted m3 win.found win.size (fun d hit => ?_)
        (show s2.locals[q.localId]? = _ from (slotNe store2 (Ne.symm neB)).trans (slotNe store1 (Ne.symm neA))) fun one => ?_⟩
      · refine unrecorded (fun e here eq => ?_)
          (⟨(agreeing store1 (other d hit).1).1.trans (agreeing store2 (other d hit).2).1,fun r at' =>
            ((agreeing store1 (other d hit).1).2 r at').trans ((agreeing store2 (other d hit).2).2 r at')⟩)
        obtain ⟨_,at',eq'⟩ := recordsDst here
        simp only [List.mem_cons,List.not_mem_nil,or_false] at at'
        rcases at' with at' | at' <;> rw [at'] at eq'
        · exact (other d hit).1 (eq.symm.trans eq')
        · exact (other d hit).2 (eq.symm.trans eq')
      · obtain ⟨lo,hi,_⟩ := rowWhole win.found one
        rw [lo,hi] at inside
        refine ⟨i.toNat,j.toNat,natOf (show s2.locals[a]? = some (number i .Usize) from (slotNe store2 ab).trans (slotEq store1)) inside.1,
          natOf (show s2.locals[b]? = some (number j .Usize) from slotEq store2) (by omega),?_,?_,by omega,by omega⟩ <;> simp [records,singleCut one]
    · exact refused' (by simpa using inside) (by simp [Named])
  case Ghost g =>
    cases g <;> simp only [Option.some.injEq,reduceCtorEq] at ok
    case Let | If => split at ok <;> simp only [Option.some.injEq,reduceCtorEq] at ok
                     subst ok; exact ⟨rfl,rfl,m⟩
    all_goals subst ok; exact ⟨rfl,rfl,m⟩
  case VariantCheck q k =>
    obtain ⟨t,types,n,known,_,⟨safe,low⟩,rfl⟩ := ok
    obtain ⟨v,d,pi,x,at',decl,go,found,typed,good,back⟩ := complete' m types safe
    obtain ⟨j,tag,_⟩ := taggedBy known (widen good) (fullKind good)
    refine Safe.bind (needed found (P := (· = (v,pi,x))) rfl) ?_
    rintro _ rfl
    refine Safe.bind (needed tag (P := (· = j)) rfl) ?_
    intro j' eq
    subst eq
    by_cases same : j' = k
    · subst same
      refine granted (by simp) ?_
      refine ⟨rfl,rfl,?_⟩
      split
      · exact m
      · refine ⟨m.size,m.typed,m.full,m.none,m.clean,?_,m.index⟩
        intro e k here
        rcases List.mem_cons.mp here with eq | here
        · cases eq; exact ⟨v,pi,x,at',go,tag⟩
        · exact m.fact e k here
    · exact refused' (by simpa using same) (by simp [Named])

theorem branchOk (m : Models p f st s) (ok : operand p f st o = some (.Bool,u)) :
    ∃ b t, branch s o = .ok {data := t, advice := {condition := b}} ∧ Models p f u t := by
  obtain ⟨v,t,read,good,m⟩ := operandOk m ok
  obtain ⟨b,rfl⟩ := isBit good
  exact ⟨b,t,by simp [branch,read,must,bit]; rfl,m⟩

/-! Patterns. -/

theorem bindersOk {bs : List (Option Nat)} {ts : List Ty} {vs : List Value} (m : Models p f st s)
    (ok : binders p f moved st (bs.zip ts) = some u) (len : vs.length = ts.length)
    (all : ∀ (k : Nat) v ty, vs[k]? = some v → ts[k]? = some ty → Has p false ty v) :
    ∃ t, bindAll s (bs.zip vs) = some t ∧ Models p f u t := by
  induction bs generalizing st s ts vs with
  | nil => simp [binders] at ok; subst ok; exact ⟨s,rfl,m⟩
  | cons b bs ih =>
    match ts,vs,len with
    | [],[],_ => simp [binders] at ok; subst ok; exact ⟨s,rfl,m⟩
    | ty::ts,v::vs,len =>
      have rest : ∀ (k : Nat) v ty, vs[k]? = some v → ts[k]? = some ty → Has p false ty v :=
        fun k v ty a b => all (k+1) v ty (by simpa using a) (by simpa using b)
      cases b with
      | none =>
        simp only [List.zip_cons_cons,binders,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,ok⟩ := ok
        exact ih m ok (by simpa using len) rest
      | some l =>
        simp only [List.zip_cons_cons,binders,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
        obtain ⟨w,one,ok⟩ := ok
        obtain ⟨t,_,stored,_,m⟩ := entered' m one (all 0 v ty rfl rfl)
        obtain ⟨r,more,m⟩ := ih m ok (by simpa using len) rest
        exact ⟨r,by simp [bindAll,stored,more],m⟩

theorem arrives {pat : Pattern} (m : Models p f st s) (ok : arrive p f moved ty st pat = some u)
    (good : Has p false ty v) (yes : Full.accepts pat v = true) :
    ∃ ps t, parts pat v = some ps ∧ bindAll {s with retired := lost ps ++ s.retired} ps = some t ∧
      Models p f u t := by
  cases pat
  case Some b =>
    simp only [arrive] at ok
    split at ok <;> try contradiction
    rename_i e shape
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,ok⟩ := ok
    unfold Full.accepts at yes
    split at yes <;> try contradiction
    rename_i x same
    cases same
    have view := (stripHas (n := 64)).mpr good
    rw [shape] at view
    cases view with
    | some inner =>
      obtain ⟨t,bound,m⟩ := bindersOk (bs := [b]) (ts := [e]) (vs := [x])
        (retire (ids := lost [(b,x)] ++ s.retired) m) ok rfl fun k v ty a b => by
          cases k <;> simp at a b
          subst a b; exact inner
      exact ⟨_,t,rfl,bound,m⟩
  case Bind k bs =>
    simp only [arrive,Option.bind_eq_bind,Option.bind_eq_some_iff,guarded] at ok
    obtain ⟨ts,known,_,arity,ok⟩ := ok
    simp only [Full.accepts,decide_eq_true_eq] at yes
    obtain ⟨xs,eq,len,all,_,_⟩ := ofPayload known (widen good) yes
    have live := hasLive good
    rw [eq] at live
    obtain ⟨t,bound,m⟩ := bindersOk (vs := xs) (retire (ids := lost (bs.zip xs) ++ s.retired) m) ok len
      fun k x ty a b => complete (all k x ty a b) ((liveNode.mp live).2 x (List.mem_of_getElem? a))
    refine ⟨_,t,?_,bound,m⟩
    rw [eq]
    simp [parts,len,arity]
  all_goals
    simp only [arrive,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    first
    | subst ok; exact ⟨_,_,rfl,rfl,retire m⟩
    | obtain ⟨_,_,rfl⟩ := ok; exact ⟨_,_,rfl,rfl,retire m⟩

theorem anyAt {α : Type} {P : α → Bool} {xs : List α} (ok : xs.any P = true) :
    ∃ (i : Nat) (x : α), xs[i]? = some x ∧ P x = true := by
  obtain ⟨x,inside,yes⟩ := List.any_eq_true.mp ok
  obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp inside
  exact ⟨i,x,at',yes⟩

theorem coveredOk {ps : List Pattern} (ok : covered p ty ps = true) (good : Has p false ty v) :
    ∃ (i : Nat) (x : Pattern), ps[i]? = some x ∧ Full.accepts x v = true := by
  have view := (stripHas (n := 64)).mpr good
  unfold covered at ok
  split at ok <;> try contradiction
  · rename_i shape
    rw [shape] at view
    obtain ⟨b,rfl⟩ := isBit view
    simp only [Bool.and_eq_true] at ok
    cases b
    · obtain ⟨i,x,at',yes⟩ := anyAt ok.2
      split at yes <;> simp_all [Full.accepts,bit]
      exact ⟨i,_,at',by simp⟩
    · obtain ⟨i,x,at',yes⟩ := anyAt ok.1
      split at yes <;> simp_all [Full.accepts,bit]
      exact ⟨i,_,at',by simp⟩
  · rename_i shape
    rw [shape] at view
    simp only [Bool.and_eq_true] at ok
    cases view with
    | gap ok => contradiction
    | none =>
      obtain ⟨i,x,at',yes⟩ := anyAt ok.1
      split at yes <;> try contradiction
      all_goals exact ⟨i,_,at',by simp [Full.accepts,tagOf]⟩
    | some =>
      obtain ⟨i,x,at',yes⟩ := anyAt ok.2
      split at yes <;> try contradiction
      all_goals exact ⟨i,_,at',by simp [Full.accepts,tagOf]⟩
  · rename_i shape
    rw [shape] at view
    split at ok <;> try contradiction
    rename_i found
    cases view with
    | gap ok => contradiction
    | variant seen low _ _ =>
      rw [found] at seen; cases seen
      obtain ⟨i,x,at',yes⟩ := anyAt (List.all_eq_true.mp ok _ (List.mem_range.mpr low))
      split at yes <;> try contradiction
      all_goals exact ⟨i,_,at',by
        simp only [beq_iff_eq] at yes; subst yes; simp [Full.accepts,tagOf]⟩
  · rename_i it shape
    rw [shape] at view
    obtain ⟨n,rfl,range⟩ := isNumber view
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
    obtain ⟨k,low,eq⟩ : ∃ k : Nat, k < 2^Data.bits it ∧
        n = if Data.signed it then (k : Int) - 2^(Data.bits it - 1) else k := by
      cases it <;> simp only [Data.inRange,Data.signed,Data.bits,if_true,if_false,Bool.false_eq_true,
        decide_eq_true_eq] at range ⊢
      all_goals first
        | exact ⟨n.toNat,by omega,by omega⟩
        | exact ⟨(n + 128).toNat,by omega,by omega⟩
        | exact ⟨(n + 32768).toNat,by omega,by omega⟩
        | exact ⟨(n + 2147483648).toNat,by omega,by omega⟩
        | exact ⟨(n + 9223372036854775808).toNat,by omega,by omega⟩
        | exact ⟨(n + 170141183460469231731687303715884105728).toNat,by omega,by omega⟩
    obtain ⟨i,x,at',yes⟩ := anyAt (ok.2 k low)
    split at yes <;> try contradiction
    exact ⟨i,_,at',by simpa [Full.accepts,number,eq] using yes⟩

theorem exhausts {ps : List Pattern} (ok : exhaustive p ty ps = true) (good : Has p false ty v) :
    ∃ (i : Nat) (x : Pattern), ps[i]? = some x ∧ Full.accepts x v = true := by
  simp only [exhaustive,Bool.and_eq_true,Bool.or_eq_true] at ok
  rcases ok.2 with any | all
  · obtain ⟨i,x,at',yes⟩ := anyAt any
    unfold wild at yes
    split at yes <;> try contradiction
    exact ⟨i,_,at',rfl⟩
  · exact coveredOk all good

theorem picks {ps : List Pattern} {i n : Nat} {x : Pattern} (at' : ps[i]? = some x) (yes : Full.accepts x v = true)
    (fine : ∀ (j : Nat) y, ps[j]? = some y → Full.accepts y v = true → ∃ xs, parts y v = some xs) :
    ∃ (j : Nat) (y : Pattern) (xs : List Part), pick ps v n = some (n+j,xs) ∧ ps[j]? = some y ∧ Full.accepts y v = true ∧ parts y v = some xs := by
  induction ps generalizing i n with
  | nil => simp at at'
  | cons z ps ih =>
    by_cases first : Full.accepts z v = true
    · obtain ⟨xs,eq⟩ := fine 0 z rfl first
      exact ⟨0,z,xs,by simp [pick,first,eq],rfl,first,eq⟩
    · cases i with
      | zero => simp at at'; subst at'; contradiction
      | succ i =>
        obtain ⟨j,y,xs,eq,here,ok,split⟩ := ih (n := n+1) (by simpa using at')
          fun j y a => fine (j+1) y (by simpa using a)
        exact ⟨j+1,y,xs,by simp [pick,first,eq]; omega,by simpa using here,ok,split⟩

theorem selectOk {ps : List Pattern} (m : Models p f st s) (ok : operand p f st o = some (ty,u))
    (total : exhaustive p ty ps = true)
    (each : ∀ (i : Nat) x, ps[i]? = some x → ∃ w, arrive p f moved ty u x = some w) :
    ∃ (i : Nat) (x : Pattern) (w : St) (t : Store), select s o ps = .ok {data := t, advice := {arm := i}} ∧ ps[i]? = some x ∧
      arrive p f moved ty u x = some w ∧ Models p f w t := by
  obtain ⟨v,t,read,good,m⟩ := operandOk m ok
  obtain ⟨i,x,at',yes⟩ := exhausts total good
  obtain ⟨j,y,xs,chosen,here,ok,split⟩ := picks (n := 0) at' yes fun j y a yes => by
    obtain ⟨w,start⟩ := each j y a
    obtain ⟨xs,_,split,_⟩ := arrives m start good yes
    exact ⟨xs,split⟩
  obtain ⟨w,start⟩ := each j y here
  obtain ⟨xs',r,split',bound,m⟩ := arrives m start good ok
  rw [split] at split'; cases split'
  refine ⟨j,y,w,r,?_,here,start,m⟩
  simp only [select,read,must,chosen,bound,Nat.zero_add,Bind.bind,Except.bind]
  rfl

#print axioms atomicOk
#print axioms branchOk
#print axioms selectOk
end Makoto.S1.Raw.Full.Static
