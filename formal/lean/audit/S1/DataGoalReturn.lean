import DataGoalStack

/-! Termination with calls. A function may call itself, and otherwise only
    functions of a lower level. If the obligations of termination are valid as
    well, there is an amount of room and of steps from which every run
    returns. The proof is by induction on the level and on the measure. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [Meaning]

variable {rule : Calls.Rule} {p : Program} {f g h : Func} {Q Q0 : Store → Value → Prop} {b : Budget} {M : Nat → Nat} {n fid i : Nat} {ret : Ty}
variable {c : Config Window} {S : Calls.State} {live : Calls.Act} {saved : List Calls.Act} {r : Nat} {s t u : Store}
variable {k : Spine Window} {w next : Window} {x : Stmt} {v : Value} {vs args : List Value} {os : List Operand} {dst : Option Nat}
variable {e : Fault} {d : Calls.Change} {bytes : List UInt8}

/-- A program whose functions call only functions of a lower level, or
    themselves. Functions that may diverge are left out. -/
def Layered (p : Program) (level : Nat → Nat) : Prop := ∀ (i : Nat) f code, p.fns[i]? = some f → f.body = some code →
  f.mayDiverge = false → ∀ j ∈ calleesIn code, j = i ∨ level j < level i

section
variable (rule) (p) (h) (M) (Q0)

/-- The stacks agree, without a statement about the room that is left. -/
def Even (c : Config Window) (saved : List Calls.Act) : Prop :=
  c.saved.length = saved.length ∧ c.live.unlock = false ∧ ∀ x ∈ c.saved, x.unlock = false

def Whole (c : Config Window) (live : Calls.Act) (saved : List Calls.Act) : Prop :=
  Calls.Inv rule p M c ⟨live,Calls.noInput,saved,0⟩ ∧ Even c saved

/-- Every run from here with enough room, steps and fuel returns. -/
def Ready (c : Config Window) (live : Calls.Act) (saved : List Calls.Act) : Prop :=
  ∀ input : Calls.Oracle, ∃ D T, ∀ (b : Budget) r, D ≤ r → c.ticks + T ≤ b.steps → r + saved.length + 1 = b.depth → ∀ n, rank b c < n →
    ∃ out, drive machine Calls.engine p h b n c ⟨live,input,saved,r⟩ = .success out ∧ Q0 out.memory.live.store out.value

/-- The activations below return from every value and last store of the last one. -/
def Goes (g : Func) (Q : Store → Value → Prop) : List (Frame Window) → List Calls.Act → Calls.Targets → Option Nat → Prop
  | [],[],_,_ => ∀ r v, Static.Has p false g.ret v → Complete p g r → Q r v → Q0 r v
  | k::ks,a::as,back,dst => ∀ r v, Static.Has p false g.ret v → Complete p g r → Q r v → ∀ c live, c.live.stack = k.stack → c.saved = ks →
      live.fid = a.fid → live.dst = a.dst → live.back = a.back → Delivered back a.store r dst v live.store → Whole rule p M c live as →
      Ready p h Q0 c live as
  | _,_,_,_ => False

/-- A call of `g` from the values `vs` returns. -/
def Returns (i : Nat) (g : Func) (vs : List Value) : Prop := ∀ code c live saved, g.body = some code →
  c.live.stack = [.block (machine.start code)] → live.store = loaded g vs → live.fid = i → Suits p g vs → Requires p g vs →
  Whole rule p M c live saved → Goes rule p h Q0 M g (fun r v => Spans p g vs r ∧ Promises p g vs r v) c.saved saved live.back live.dst → Ready p h Q0 c live saved
end

theorem synced' {input : Calls.Oracle} (even : Even c saved) (depth : r + saved.length + 1 = b.depth) : Calls.Synced b c ⟨live,input,saved,r⟩ :=
  ⟨even.1,by simp [Calls.State.depth,depth],even.2⟩

theorem evenOf (both : Calls.Synced b c S) : Even c S.saved := ⟨both.1,both.2.2⟩

/-- One step of the driver, if there is room and no fault. -/
theorem turned (room : spent machine b c = false) (eff : effectAt machine Calls.engine p h S c.live.stack = .ok d)
    (shape : Calls.engine.shape p h d.data = true) : drive machine Calls.engine p h b (n+1) c S =
      match (step machine p b d.advice c).status,d.result with
      | .running,none => (drive machine Calls.engine p h b n (step machine p b d.advice c).state d.data).before d
      | .returned,some v => if Calls.engine.finish p h d.data v
        then .success ⟨(step machine p b d.advice c).state,d.data,v,[d.advice],[d.data]⟩
        else .rejected Calls.engine.invalid (Full.place machine c.live.stack) (c.ticks+1)
      | _,_ => .rejected Calls.engine.stuck (Full.place machine c.live.stack) (c.ticks+1) := by
  rw [drive]
  simp only [room,eff,shape,if_true,Bool.false_eq_true,if_false]
  cases (step machine p b d.advice c).status <;> cases d.result <;> rfl

/-- The way of a run through one step. -/
theorem onwards (room : spent machine b c = false) (eff : effectAt machine Calls.engine p h S c.live.stack = .ok d)
    (shape : Calls.engine.shape p h d.data = true) (none : d.result = none) {c' : Config Window}
    (go : (step machine p b d.advice c).status = .running) (state : (step machine p b d.advice c).state = c')
    (rest : ∀ n, rank b c' < n → ∃ out, drive machine Calls.engine p h b n c' d.data = .success out ∧ Q0 out.memory.live.store out.value) :
    ∀ n, rank b c < n → ∃ out, drive machine Calls.engine p h b n c S = .success out ∧ Q0 out.memory.live.store out.value := by
  intro n fuel
  have smaller := decreases machine p b d.advice c (by rw [go]; rfl)
  rw [state] at smaller
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨out,ok,post⟩ := rest n (by omega)
    rw [turned room eff shape]
    simp only [go,none,state,ok]
    exact ⟨_,rfl,post⟩

theorem lasts (room : spent machine b c = false) (eff : effectAt machine Calls.engine p h S c.live.stack = .ok d)
    (shape : Calls.engine.shape p h d.data = true) (some' : d.result = some v)
    (stop : (step machine p b d.advice c).status = .returned) (ends : Calls.engine.finish p h d.data v = true) (post : Q0 d.data.live.store v) :
    ∀ n, rank b c < n → ∃ out, drive machine Calls.engine p h b n c S = .success out ∧ Q0 out.memory.live.store out.value := by
  intro n fuel
  cases n with
  | zero => omega
  | succ n =>
    rw [turned room eff shape]
    simp only [stop,some',ends,if_true]
    exact ⟨_,rfl,post⟩

/-- With room for a call no step fails, if the last activation has no fault. -/
theorem fair {input : Calls.Oracle} (law : Lawful rule) (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → Calls.function rule p g = true)
    (whole : Whole rule p M c live saved) (enough : 0 < r) (depth : r + saved.length + 1 = b.depth) (room : spent machine b c = false)
    (sane : ∀ e, effectAt machine Calls.engine p h ⟨live,input,saved,r⟩ c.live.stack = .error e → ¬Static.Named e) :
    ∃ d, effectAt machine Calls.engine p h ⟨live,input,saved,r⟩ c.live.stack = .ok d ∧ Calls.Ends rule p M b c d := by
  have safe := Calls.advance law all (s := ⟨live,input,saved,r⟩) ⟨whole.1.both⟩ (synced' whole.2 depth) noOwe room (h := h)
  cases eff : effectAt machine Calls.engine p h ⟨live,input,saved,r⟩ c.live.stack with
  | error e =>
    rw [eff] at safe
    rcases safe with known | ⟨_,none⟩
    · exact (sane e eff known).elim
    · have : r = 0 := none
      omega
  | ok d => rw [eff] at safe; exact ⟨d,rfl,safe⟩

theorem fallsTo (even : Even c saved) (alone : saved = []) : c.saved = [] :=
  List.length_eq_zero_iff.mp (by rw [even.1,alone]; rfl)

theorem steps (enough : c.ticks + (n+1) ≤ b.steps) : spent machine b c = false := room (by omega)

/-- One activation that has to end, in a stack. `may` and `low` say which
    calls are already known to return. -/
def ending (law : Lawful rule) (all : ∀ (i : Nat) g, p.fns[i]? = some g → g.body.isSome = true → Calls.function rule p g = true)
    (args : List Value) (may : Nat → Prop) (low : List Value → Prop)
    (ih : ∀ j g vs, p.fns[j]? = some g → may j → g.mayDiverge = false → (g = f → low vs) → Returns rule p h Q0 M j g vs) : Logic p f Q where
  tot := true
  may := may
  low := low
  G _ c s := ∀ live saved, live.store = s → p.fns[live.fid]? = some f → Whole rule p M c live saved → Calls.Sized p f (Calls.sizes args) s →
    Goes rule p h Q0 M f (fun r v => Spans p f args r ∧ Q r v) c.saved saved live.back live.dst → Ready p h Q0 c live saved
  move := by
    intro n c s quiet sane next done live saved eq fn whole spread rest input
    subst eq
    have sane' : ∀ r e, effectAt machine Calls.engine p h ⟨live,input,saved,r⟩ c.live.stack = .error e → ¬Static.Named e :=
      fun r e bad real => sane e (sameFault (S := ⟨live,input,saved,r⟩) quiet fn bad real) real
    -- One step with room for a call shows the state after every such step.
    obtain ⟨d0,eff0,shape0,safe0⟩ := fair (b := ⟨c.ticks+1,saved.length+2⟩) (h := h) law all whole (r := 1) (by omega)
      (by show 1 + saved.length + 1 = saved.length + 2; omega) (room (Nat.le_refl _)) (sane' 1)
    rcases sameStep (S := ⟨live,input,saved,1⟩) quiet fn eff0 with ⟨e,ran,rfl,calm'⟩ | ⟨w,r,x,next',arg,v,t,top,found,kind,ran,ans,below⟩
    · -- The same effect at every room.
      have again : ∀ (b : Budget) r, 0 < r → r + saved.length + 1 = b.depth → spent machine b c = false →
          effectAt machine Calls.engine p h ⟨live,input,saved,r⟩ c.live.stack = .ok (Calls.lifted ⟨live,input,saved,r⟩ e) ∧
            Calls.Ends rule p M b c (Calls.lifted ⟨live,input,saved,r⟩ e) := by
        intro b r pos depth room
        obtain ⟨d,eff,ends⟩ := fair (h := h) law all whole pos depth room (sane' r)
        rcases sameStep (S := ⟨live,input,saved,r⟩) quiet fn eff with ⟨e',ran',rfl,calm''⟩ | ⟨w,r',x,next',arg,v,t,top,found,kind,ran',ans,_⟩
        · have ran : effect p f live.store c.live.stack = .ok e := ran
          rw [ran] at ran'; cases ran'
          exact ⟨eff,ends⟩
        · exfalso
          have ran : effect p f live.store c.live.stack = .ok e := ran
          rw [ran] at ran'; cases ran'
          cases calm'
      rcases safe0 with ⟨go0,none,inv0⟩ | ⟨_,v,some,ends0,_⟩
      · obtain ⟨k',⟨c',stack,same,_,all'⟩,more⟩ := next e ran none (actTyped shape0 fn)
        have at0 : (step machine p ⟨c.ticks+1,saved.length+2⟩ (Calls.lifted ⟨live,input,saved,1⟩ e).advice c).state = c' :=
          (all' ⟨c.ticks+1,saved.length+2⟩ (room (Nat.le_refl _))).2
        have both0 := evenOf (Calls.synced (b := ⟨c.ticks+1,saved.length+2⟩) (synced' (input := input) (live := live) (r := 1) whole.2
          (by show 1 + saved.length + 1 = saved.length + 2; omega)) ⟨eff0,shape0,go0,none⟩)
        rw [at0] at inv0 both0
        obtain ⟨D,T,ready⟩ := more n c' (by simp [Next]) stack {live with store := e.data} saved rfl fn ⟨⟨inv0.both⟩,both0⟩
          (spread.fixed (stepFixed whole.1 fn ran)) (by rw [same]; exact rest) input
        refine ⟨D+1,T+1,fun b r wide long depth => ?_⟩
        have room' := steps long
        obtain ⟨eff,shape,_⟩ := again b r (by omega) depth room'
        obtain ⟨go,state⟩ := all' b room'
        have ticks : c'.ticks ≤ c.ticks+1 := by assumption
        exact onwards room' eff shape none go state (ready b r (by omega) (by omega) depth)
      · have some : e.result = _ := some
        rw [calm'] at some; cases some
    · have keys : live.back.map (·.1) = Calls.mutsOf f := by
        obtain ⟨_,⟨f',_,here,_⟩,_⟩ := whole.1.both
        have eq := here.fn
        rw [show p.fns[live.fid]? = some f from fn] at eq; cases eq
        exact here.back
      have kept : (∀ x ∈ live.back, (slot t x.1).live = true) → Kept f t := fun all l ex => by
        rw [exclusiveMem,← keys] at ex
        obtain ⟨x,inside,rfl⟩ := List.mem_map.mp ex
        exact all x inside
      have typed' := actTyped (S := ⟨live,Calls.noInput,saved,0⟩) whole.1.shape fn
      have ran : effect p f live.store c.live.stack = .ok {data := t, result := some v} := ran
      have again : ∀ (b : Budget) r, 0 < r → r + saved.length + 1 = b.depth → spent machine b c = false →
          ∃ d, effectAt machine Calls.engine p h ⟨live,input,saved,r⟩ c.live.stack = .ok d ∧
            Calls.answer p ⟨live,input,saved,r⟩ t v = .ok d ∧ Calls.Ends rule p M b c d := by
        intro b r pos depth room
        obtain ⟨d,eff,ends⟩ := fair (h := h) law all whole pos depth room (sane' r)
        rcases sameStep (S := ⟨live,input,saved,r⟩) quiet fn eff with ⟨e',ran',rfl,calm''⟩ | ⟨w,r',x,next',arg,v',t',top,found,kind,ran',ans,_⟩
        · exfalso
          have ran' : effect p f live.store c.live.stack = .ok e' := ran'
          rw [ran] at ran'; cases ran'
          cases calm''
        · have ran' : effect p f live.store c.live.stack = .ok {data := t', result := some v'} := ran'
          rw [ran] at ran'; cases ran'
          exact ⟨d,eff,ans,ends⟩
      cases saved with
      | nil =>
        rw [fallsTo whole.2 rfl] at rest
        refine ⟨1,1,fun b r wide long depth => ?_⟩
        have room' := steps (n := 0) long
        obtain ⟨d,eff,ans,shape,ends⟩ := again b r (by omega) depth room'
        cases ans
        rcases ends with ⟨_,none,_⟩ | ⟨stop,v',some',ends,_⟩
        · cases none
        · cases some'
          obtain ⟨_,value,all⟩ := fin (S := ⟨{live with store := t},input,[],r⟩) ends fn
          exact lasts room' eff shape rfl stop ends (rest t v value ((kept all).complete typed' below)
            ⟨spansOf (spread.fixed (stepFixed whole.1 fn ran)) (kept all),done _ v ran rfl (kept all)⟩)
      | cons up others =>
        cases frames : c.saved with
        | nil => have := whole.2.1; simp [frames] at this
        | cons k' ks =>
          rw [frames] at rest
          -- The caller gets the same store at every room.
          have given : ∀ r d, Calls.answer p ⟨live,input,up::others,r⟩ t v = .ok d → ∃ outs r' u, Calls.collect live.views live.back t = some (outs,r') ∧
              Calls.resume up live.dst outs v = some u ∧
              fits p false 64 f.ret v = true ∧ d = {data := ⟨{up with store := {u with retired := r'.retired ++ u.retired}},input,others,r+1⟩} := by
            intro r d ans
            simp only [Calls.answer,bindOk,mustOk,reqOk,pureOk,Prod.exists,Bool.and_eq_true] at ans
            obtain ⟨f',fn',outs,r',got,_,⟨_,fit⟩,u,put,rfl⟩ := ans
            rw [show p.fns[live.fid]? = some f from fn] at fn'; cases fn'
            exact ⟨outs,r',u,got,put,fit,rfl⟩
          obtain ⟨outs,left,u,got,put,fit,rfl⟩ := given 1 d0 ans
          obtain ⟨eqs,all'⟩ := collected (by rw [keys]; exact Calls.paramsNodup) got
          have post := And.intro (spansOf (spread.fixed (stepFixed whole.1 fn ran)) (kept all')) (done _ v ran rfl (kept all'))
          have go' : ∀ (b : Budget), spent machine b c = false → step machine p b {} c = ⟨.ret,.running,⟨k',ks,c.ticks+1⟩⟩ := by
            intro b room
            obtain ⟨kind',site,span⟩ := x
            cases kind
            rw [Static.fetched' (p := p) (b := b) (adv := {}) top found (ticking room top found) rfl]
            simp only [plan,Bool.false_eq_true,if_false,act,frames,whole.2.2.1]
          have ans0 := go' ⟨c.ticks+1,(up::others).length+2⟩ (room (Nat.le_refl _))
          have both0 := evenOf (Calls.synced (b := ⟨c.ticks+1,(up::others).length+2⟩) (synced' (input := input) (live := live) (r := 1) whole.2
            (by show 1 + (up::others).length + 1 = (up::others).length + 2; omega)) ⟨eff0,shape0,by simp only [ans0],rfl⟩)
          rcases safe0 with ⟨_,_,inv0⟩ | ⟨_,_,some,_⟩
          rotate_left
          · cases some
          simp only [ans0] at inv0 both0
          have arrived : Delivered live.back up.store t live.dst v ({u with retired := left.retired ++ u.retired} : Store) := by
            have put := put
            simp only [Calls.resume,Option.bind_eq_bind,Option.bind_eq_some_iff] at put
            obtain ⟨w',stored,put⟩ := put
            refine ⟨up.views,w',eqs ▸ stored,?_⟩
            cases to : live.dst with
            | none =>
              simp only [to,Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
                Option.some.injEq] at put
              obtain ⟨_,_,rfl⟩ := put
              rfl
            | some l =>
              simp only [to,Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at put
              obtain ⟨_,_,put⟩ := put
              exact ⟨u,(assignSlot put).2,rfl⟩
          obtain ⟨D,T,ready⟩ := rest t v (Static.fitsHas fit) ((kept all').complete typed' below) post ⟨k',ks,c.ticks+1⟩
            {up with store := {u with retired := left.retired ++ u.retired}} rfl rfl rfl rfl rfl arrived ⟨⟨inv0.both⟩,both0⟩ input
          refine ⟨D+1,T+1,fun b r wide long depth => ?_⟩
          have room' := steps long
          obtain ⟨d,eff,ans,shape,_⟩ := again b r (by omega) depth room'
          obtain ⟨_,_,u',got',put',_,rfl⟩ := given r d ans
          rw [got] at got'; cases got'
          rw [put] at put'; cases put'
          have depth : r + (others.length + 1) + 1 = b.depth := by simpa using depth
          exact onwards room' eff shape rfl (by simp only [go' b room']) (by simp only [go' b room'])
            (ready b (r+1) (by omega) (by simp only; omega) (by omega))
  print := by
    intro n c s w next k dst i site span args ghosts out top found is cont live saved eq fn whole spread rest input
    subst eq
    let c' : Config Window := {c with live := {c.live with stack := .block next::k, waited := false}, ticks := c.ticks+1}
    have active : Sane rule p ⟨c.ticks+1,saved.length+1⟩ M c ⟨live,input,saved,0⟩ :=
      ⟨⟨whole.1.both⟩,synced' whole.2 (by simp)⟩
    obtain ⟨_,_,_,inv',both'⟩ := printed law all top found is active (room (Nat.le_refl _)) h
    obtain ⟨D,T,ready⟩ := cont n c' (by simp [Next]) rfl live saved rfl fn ⟨⟨inv'.both⟩,evenOf both'⟩ spread rest input
    refine ⟨D,T+1,fun b r wide long depth => ?_⟩
    have room' := steps long
    have active : Sane rule p b M c ⟨live,input,saved,r⟩ := ⟨⟨whole.1.both⟩,synced' whole.2 depth⟩
    obtain ⟨eff,_,move,_⟩ := printed law all top found is active room' h
    exact onwards room' eff active.1.shape rfl (by simp only [move]) (by simp only [move,c'])
      (ready b r wide (by simp only [c']; omega) depth)
  input := by
    intro n c s w next k l i site span top found is cont live saved eq fn whole spread rest input
    subst eq
    let c' : Config Window := {c with live := {c.live with stack := .block next::k, waited := false}, ticks := c.ticks+1}
    have active : Sane rule p ⟨c.ticks+1,saved.length+1⟩ M c ⟨live,input,saved,0⟩ :=
      ⟨⟨whole.1.both⟩,synced' whole.2 (by simp)⟩
    obtain ⟨t,put,fixed,_,_,inv',both'⟩ := received law all top found is fn active (room (Nat.le_refl _)) h
    have valid : typed p f t = true := actTyped inv'.shape fn
    obtain ⟨D,T,ready⟩ := cont (input 0) t (Calls.byteTyped p _) put valid n c' (by simp [Next]) rfl
      {live with store := t} saved rfl fn ⟨⟨inv'.both⟩,evenOf both'⟩ (spread.fixed fixed) rest (Calls.nextInput input)
    refine ⟨D,T+1,fun b r wide long depth => ?_⟩
    have room' := steps long
    have active : Sane rule p b M c ⟨live,input,saved,r⟩ := ⟨⟨whole.1.both⟩,synced' whole.2 depth⟩
    obtain ⟨t',put',_,eff,move,after'⟩ := received law all top found is fn active room' h
    have same : t = t' := Option.some.inj (put.symm.trans put')
    subst t'
    exact onwards room' eff after'.1.shape rfl (by simp only [move]) (by simp only [move,c'])
      (ready b r wide (by simp only [c']; omega) depth)
  call := by
    intro n c s w next k dst i site span g args top found fn' body within cont live saved eq fn whole spread rest input
    subst eq
    have same : ∀ r, effectAt machine Calls.engine p h ⟨live,input,saved,r⟩ c.live.stack =
        Calls.perform p ⟨live,input,saved,r⟩ (.Call dst (.Fn i) args []) := by
      intro r; simp only [effectAt,top,found]; rfl
    have sane' : ∀ r e, effectAt machine Calls.engine p h ⟨live,input,saved,r⟩ c.live.stack = .error e → ¬Static.Named e :=
      fun r e bad => callBad fn' body (same r ▸ bad)
    obtain ⟨d0,eff0,shape0,safe0⟩ := fair (b := ⟨c.ticks+1,saved.length+2⟩) (h := h) law all whole (r := 1) (by omega)
      (by show 1 + saved.length + 1 = saved.length + 2; omega) (room (Nat.le_refl _)) (sane' 1)
    obtain ⟨_,vs,looks,back,t,given,_,rfl⟩ := callResult fn' body (same 1 ▸ eff0)
    obtain ⟨code,body'⟩ := Option.isSome_iff_exists.mp body
    have go' : ∀ (b : Budget) r, 0 < r → r + saved.length + 1 = b.depth → spent machine b c = false →
        step machine p b {} c = ⟨.call,.running,⟨Raw.start machine i code false,
          {c.live with stack := .block next::k, waited := false}::c.saved,c.ticks+1⟩⟩ := by
      intro b r pos depth room
      have low : ¬ c.saved.length + 1 ≥ b.depth := by have := whole.2.1; omega
      rw [Static.fetched' (p := p) (b := b) (adv := {}) top found (ticking room top found) rfl,Calls.planCall rfl fn' body']
      simp only [act,low,if_false]
      rfl
    have go0 := go' ⟨c.ticks+1,saved.length+2⟩ 1 (by omega) (by show 1 + saved.length + 1 = saved.length + 2; omega) (room (Nat.le_refl _))
    have both0 := evenOf (Calls.synced (b := ⟨c.ticks+1,saved.length+2⟩) (synced' (input := input) (live := live) (r := 1) whole.2
      (by show 1 + saved.length + 1 = saved.length + 2; omega)) ⟨eff0,shape0,by simp only [go0],rfl⟩)
    rcases safe0 with ⟨_,_,inv0⟩ | ⟨_,_,some,_⟩
    rotate_left
    · cases some
    simp only [go0] at inv0 both0
    obtain ⟨pre,lower,on⟩ := cont vs looks back t given
    obtain ⟨count,alive⟩ := lentLive given
    have good : Suits p g vs := by
      refine ⟨count,fun j v d here decl => ?_,alive⟩
      have held := actTyped (S := ⟨⟨i,loaded g vs,looks.map (·.1),back,dst⟩,input,{live with store := t}::saved,0⟩) shape0 fn'
      refine Static.complete (slotHas held ?_ decl) (alive v (List.mem_of_getElem? here))
      show (vs ++ _)[j]? = some v
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).choose]
      exact here
    obtain ⟨D,T,ready⟩ := ih i g vs fn' within (lower rfl).1 (lower rfl).2 code
      ⟨Raw.start machine i code false,{c.live with stack := .block next::k, waited := false}::c.saved,c.ticks+1⟩
      ⟨i,loaded g vs,looks.map (·.1),back,dst⟩ ({live with store := t}::saved) body' rfl rfl rfl good pre ⟨⟨inv0.both⟩,both0⟩ (by
        intro r v value complete ⟨spans,post⟩ c2 live2 stack below fid' dst' back' come whole'
        have back := backFixed (up := {live with store := t}) ⟨inv0.both⟩ rfl rfl fn fn' rfl count alive value complete spans come
        exact on v r live2.store value complete spans post come
          (actTyped (S := ⟨live2,Calls.noInput,saved,0⟩) whole'.1.shape (by show p.fns[live2.fid]? = _; rw [fid']; exact fn)) n c2 (by simp [Next])
          stack live2 saved rfl (by rw [fid']; exact fn) whole'
          (spread.fixed fun l d decl slice => (Calls.lentStays given).trans (back l d decl slice)) (by rw [below,dst',back']; exact rest)) input
    refine ⟨D+1,T+1,fun b r wide long depth => ?_⟩
    have room' := steps long
    obtain ⟨d,eff,shape,_⟩ := fair (h := h) law all whole (by omega) depth room' (sane' r)
    obtain ⟨_,vs',looks',_,t',given',_,rfl⟩ := callResult fn' body (same r ▸ eff)
    have given' := (Eq.symm given).trans given'
    cases given'
    have go := go' b r (by omega) depth room'
    exact onwards room' eff shape rfl (by simp only [go]) (by simp only [go])
      (ready b (r-1) (by omega) (by simp only; omega) (by simp only [List.length_cons]; omega))

/-! The theorems. -/

/-- Every obligation of every function is valid. -/
def Settled (p : Program) : Prop := ∀ (i : Nat) f, p.fns[i]? = some f → f.body.isSome = true →
  ∃ gs, goals p f = some gs ∧ ∀ o ∈ gs, o.Valid p

theorem returns {level : Nat → Nat} (law : Lawful rule) (accepted : Calls.accepts rule p = true) (settled : Settled p)
    (layered : Layered p level) : ∀ (m i : Nat) g, level i = m → p.fns[i]? = some g → g.mayDiverge = false →
      ∀ vs, Returns rule p h Q0 M i g vs := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m outer =>
    intro i g at' fn finite
    have all : ∀ ys, Acc Less ys → ∀ vs, size p g (inputs vs) = ys → Returns rule p h Q0 M i g vs := by
      intro ys acc
      induction acc with
      | intro ys _ inner =>
        intro vs eq code c live saved body top store fid good pre whole rest
        obtain ⟨gs,made,valid⟩ := settled i g fn (by simp [body])
        have fn' : p.fns[live.fid]? = some g := by rw [fid]; exact fn
        have known : ∀ j g' us, p.fns[j]? = some g' → (j = i ∨ level j < level i) → g'.mayDiverge = false →
            (g' = g → Less (size p g (inputs us)) (size p g (inputs vs))) → Returns rule p h Q0 M j g' us := by
          intro j g' us fnj within finite' low
          rcases within with rfl | lower
          · rw [fn] at fnj; cases fnj
            exact inner _ (eq ▸ low rfl) us rfl
          · exact outer (level j) (at' ▸ lower) j g' rfl fnj finite' us
        exact runs (n := 0) (ending law (Calls.checkedAll accepted) vs (fun j => j = i ∨ level j < level i)
            (fun us => Less (size p g (inputs us)) (size p g (inputs vs))) known) made body (fun o inside _ => valid o inside)
          (fun _ => finite) good pre (fun _ _ h => h) (fun _ h => h) (layered i g code fn body finite)
          (actTyped (S := ⟨live,Calls.noInput,saved,0⟩) whole.1.shape fn') (by rw [store]; rfl) c top live saved rfl fn' whole (by rw [store]; exact loadedSized) rest
    exact fun vs => all _ (ends' _ _ rfl) vs rfl

/-- Termination with calls. If every obligation of every function is valid,
    there is a depth and a number of steps from which each run returns a value
    that satisfies the postconditions. -/
theorem totalStack {level : Nat → Nat} {code : Block} (law : Lawful rule) (accepted : Calls.accepts rule p = true) (settled : Settled p)
    (layered : Layered p level) (index : p.fns[fid]? = some f) (body : f.body = some code) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle := Calls.noInput) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.enter p fid args b fuel input = .success out ∧ Promises p f args out.memory.live.store out.value := by
  have fine := Calls.checkedAll accepted fid f index (by simp [body])
  have begins : ∀ b : Budget, 0 < b.depth → Calls.Begins p fid args b f ⟨Raw.start machine fid code,[],0⟩ (loaded f args) := by
    intro b depth
    obtain ⟨m,begins⟩ := Calls.begun fine index body good depth
    have eq := Calls.ready fine good
    rw [begins.2.2.2.2] at eq; cases eq
    exact begins
  have first := begins ⟨1,1⟩ (by simp)
  obtain ⟨D,T,ready⟩ := returns (h := f) (Q0 := Promises p f args) law accepted settled layered (level fid) fid f rfl index finite args code
    ⟨Raw.start machine fid code,[],0⟩ (Calls.boot f fid (loaded f args) ⟨1,1⟩).live [] body rfl rfl rfl (suits good) pre
    ⟨⟨(Calls.entered fine first).both⟩,rfl,rfl,by simp⟩ (fun _ _ _ _ h => h.2) input
  refine ⟨D+1,T,fun b deep long fuel enough => ?_⟩
  rw [Calls.starts (begins b (by omega))]
  exact ready b (b.depth-1) (by omega) (by simpa using long) (by simp only [List.length_nil]; omega) fuel enough

/-- The same from package bytes, with what every return guarantees. -/
theorem totalBytesStack {level : Nat → Nat} {code : Block} (read : decode bytes = some p)
    (law : Lawful rule) (accepted : Calls.accepts rule p = true) (settled : Settled p) (layered : Layered p level)
    (index : p.fns[fid]? = some f) (body : f.body = some code) (finite : f.mayDiverge = false)
    (good : Static.Admissible p f args) (pre : Requires p f args)
    (input : Calls.Oracle := Calls.noInput) :
    ∃ depth steps, ∀ b : Budget, depth ≤ b.depth → steps ≤ b.steps →
      ∀ fuel, rank b (⟨Raw.start machine fid code,[],0⟩ : Config Window) < fuel →
        ∃ out, Calls.entry bytes fid args b fuel input = .success out ∧ Promises p f args out.memory.live.store out.value ∧ Calls.Ensures p fid args b fuel out input := by
  obtain ⟨depth,steps,all⟩ := totalStack law accepted settled layered index body finite good pre input
  refine ⟨depth,steps,fun b deep long fuel enough => ?_⟩
  obtain ⟨out,ok,post⟩ := all b deep long fuel enough
  exact ⟨out,by simp only [Calls.entry,read]; exact ok,post,Calls.ensured ok⟩

#print axioms returns
#print axioms totalStack
#print axioms totalBytesStack
end Makoto.S1.Raw.Full.Goal
