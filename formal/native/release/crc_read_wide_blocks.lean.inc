import DecodedWide
namespace Norito.Release.CrcReadWide
open Norito.Crc64Machine Makoto.Crc64 Makoto.Crc64Fold Norito.Crc64Schedule
open CrcLaneDecode (remW)
open CrcReadLaneTail (Regs Count)
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def post (e : Symbolic) (s : Regs) (input : Nat → Wide) : Regs :=
  ⟨fun i => e.x[i%32]!.val s,fun i => e.v[i%32]!.val s input⟩

def cfg (p : Nat) (s : Regs) := CrcReadLaneTail.coeffs s ∧
  if p=701 then lo (s.v 25)=kl ∧ hi (s.v 26)=kh
  else if p=821 then s.x 14=k8l ∧ hi (s.v 25)=k8h
  else if p=822 then lo (s.v 17)=k8l ∧ hi (s.v 25)=k8h
  else if p=893 then s.x 14=(Residual.coeff 4).1 ∧ hi (s.v 17)=(Residual.coeff 4).2
  else if p=934 then s.x 15=(Residual.coeff 2).1 ∧ hi (s.v 5)=(Residual.coeff 2).2
  else True

def slots (p : Nat) : List Nat :=
  if [675,677,950].contains p then [1]
  else if [683,821,822,862,863,865].contains p then (lanes false).take 8
  else if [691,701,777].contains p then lanes false
  else if [893,914].contains p then [16,1,4,2]
  else if [934,945].contains p then [3,1]
  else []

def live (p : Nat) (s : Regs) := (slots p).map (fun i => remW (s.v i))
def input (p : Nat) (cs : List Chunk) (off : Nat) :=
  CrcLaneDecode.wordAt cs ((off-CrcReadSchedule.debt p)/16)

def transition (p q : Nat) (a : CrcLanes.Action) (s : Regs) (cs : List Chunk) (bs : List (BitVec 8)) :=
  ∃ t, exec p s (input p cs)=some t ∧ cfg q t ∧
    CrcLaneDecode.RegisterStep p a (live p s) (cs.flatMap Chunk.bytes ++ bs) (live q t) bs

theorem remFold {n : Nat} {l h : Word} (coeff : (n,l,h) ∈ hardwarePairs) (a b : Wide) :
    remW (fold (lo a) (hi a) l h ^^^ b) = blocks n (remW a) ^^^ remW b :=
  fold_load_correct coeff (lo a) (hi a) b

theorem applyPost {p : Nat} {e : Symbolic} (hit : interpret p=some e) (s : Regs) (src : Nat → Wide) : exec p s src=some (post e s src) := by unfold exec; rw [hit];rfl

attribute [local irreducible] CrcLaneDecode.remW laneRemainder advance blocks clmul fold CrcLaneDecode.outputs

theorem lowWord (x : Word) : lo (x.setWidth 128)=x := by simp [lo]
theorem highDup (x : Word) : hi (x ++ x)=x := by rw [hi,BitVec.extractLsb'_append_eq_left]


-- Reduce the concrete load offset and the two PMULL halves. The final three
-- XOR operands may be scheduled in either order by the instruction selector.
macro "reduceLane" p:num "," extra:ident "," root:ident : tactic => `(tactic|
  (simp only [V.val,G.val,fold,lowWord,highDup,input,show CrcReadSchedule.debt $p=0 by decide,
    Bool.false_eq_true,if_false,if_true,Nat.sub_zero,Nat.reduceDiv]
   try rw [($extra).1]
   try rw [($extra).2]
   try rw [($root).2.2.2.1]
   try rw [($root).2.2.2.2]
   first | rfl | ac_rfl))

theorem b675 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 675 s) (edge : (q=950 ∨ q=677)) (len : cs.length=0) : transition 675 q .hold s cs bs := by
  let t := post block675 s (input 675 cs)
  refine ⟨t,applyPost checked675 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl|rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
    · exact trivial
  · have place : live q t = live 950 t := by rcases edge with rfl|rfl <;> rfl
    rw [place]
    have empty := List.eq_nil_of_length_eq_zero len
    subst cs
    change CrcLaneDecode.RegisterStep 675 .hold [remW (s.v 1)] bs [remW (t.v 1)] bs
    have h1 : t.v 1=s.v 1 := rfl
    rw [h1]
    exact .hold _ _

theorem b677 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 677 s) (edge : (q=863 ∨ q=683)) (len : cs.length=7) : transition 677 q (.load 7) s cs bs := by
  let t := post block677 s (input 677 cs)
  refine ⟨t,applyPost checked677 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl|rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
    · exact trivial
  · have place : live q t = live 863 t := by rcases edge with rfl|rfl <;> rfl
    rw [place]
    have eq : live 863 t=live 677 s ++ cs.map Chunk.residue := by
      have wires := CrcLaneDecode.sourceWords ⟨false,true,7⟩ rfl s.v cs len
      rw [←wires]
      change [remW (t.v 1),remW (t.v 6),remW (t.v 4),remW (t.v 2),remW (t.v 16),remW (t.v 7),remW (t.v 5),remW (t.v 3)] = [remW (s.v 1),remW (CrcLaneDecode.wordAt cs 0),remW (CrcLaneDecode.wordAt cs 1),remW (CrcLaneDecode.wordAt cs 2),remW (CrcLaneDecode.wordAt cs 3),remW (CrcLaneDecode.wordAt cs 4),remW (CrcLaneDecode.wordAt cs 5),remW (CrcLaneDecode.wordAt cs 6)]
      simp only [List.cons.injEq,eq_self,and_true]
      repeat' apply And.intro
      all_goals apply congrArg remW; rfl
    rw [eq]; simpa only [len] using CrcLaneDecode.RegisterStep.load (p:=677) (live 677 s) bs cs

theorem b683 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 683 s) (edge : (q=777 ∨ q=691)) (len : cs.length=8) : transition 683 q (.load 8) s cs bs := by
  let t := post block683 s (input 683 cs)
  refine ⟨t,applyPost checked683 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl|rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
    · exact trivial
  · have place : live q t = live 777 t := by rcases edge with rfl|rfl <;> rfl
    rw [place]
    have eq : live 777 t=live 683 s ++ cs.map Chunk.residue := by
      have wires := CrcLaneDecode.sourceWords ⟨false,true,8⟩ rfl s.v cs len
      rw [←wires]
      change [remW (t.v 1),remW (t.v 6),remW (t.v 4),remW (t.v 2),remW (t.v 16),remW (t.v 7),remW (t.v 5),remW (t.v 3),remW (t.v 24),remW (t.v 23),remW (t.v 22),remW (t.v 21),remW (t.v 20),remW (t.v 19),remW (t.v 18),remW (t.v 17)] = [remW (s.v 1),remW (s.v 6),remW (s.v 4),remW (s.v 2),remW (s.v 16),remW (s.v 7),remW (s.v 5),remW (s.v 3),remW (CrcLaneDecode.wordAt cs 0),remW (CrcLaneDecode.wordAt cs 1),remW (CrcLaneDecode.wordAt cs 2),remW (CrcLaneDecode.wordAt cs 3),remW (CrcLaneDecode.wordAt cs 4),remW (CrcLaneDecode.wordAt cs 5),remW (CrcLaneDecode.wordAt cs 6),remW (CrcLaneDecode.wordAt cs 7)]
      simp only [List.cons.injEq,eq_self,and_true]
      repeat' apply And.intro
      all_goals apply congrArg remW; rfl
    rw [eq]; simpa only [len] using CrcLaneDecode.RegisterStep.load (p:=683) (live 683 s) bs cs

theorem b691 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 691 s) (edge : (q=701)) (len : cs.length=0) : transition 691 q .hold s cs bs := by
  let t := post block691 s (input 691 cs)
  refine ⟨t,applyPost checked691 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact ⟨rfl,by change hi (0xf31fd9271e228b79#64 ++ 0xf31fd9271e228b79#64)=_; rw [hi,BitVec.extractLsb'_append_eq_left];rfl⟩
  · have place : live q t = live 701 t := by rcases edge with rfl <;> rfl
    rw [place]
    have empty := List.eq_nil_of_length_eq_zero len
    subst cs
    change CrcLaneDecode.RegisterStep 691 .hold [remW (s.v 1),remW (s.v 6),remW (s.v 4),remW (s.v 2),remW (s.v 16),remW (s.v 7),remW (s.v 5),remW (s.v 3),remW (s.v 24),remW (s.v 23),remW (s.v 22),remW (s.v 21),remW (s.v 20),remW (s.v 19),remW (s.v 18),remW (s.v 17)] bs [remW (t.v 1),remW (t.v 6),remW (t.v 4),remW (t.v 2),remW (t.v 16),remW (t.v 7),remW (t.v 5),remW (t.v 3),remW (t.v 24),remW (t.v 23),remW (t.v 22),remW (t.v 21),remW (t.v 20),remW (t.v 19),remW (t.v 18),remW (t.v 17)] bs
    have h1 : t.v 1=s.v 1 := rfl
    have h6 : t.v 6=s.v 6 := rfl
    have h4 : t.v 4=s.v 4 := rfl
    have h2 : t.v 2=s.v 2 := rfl
    have h16 : t.v 16=s.v 16 := rfl
    have h7 : t.v 7=s.v 7 := rfl
    have h5 : t.v 5=s.v 5 := rfl
    have h3 : t.v 3=s.v 3 := rfl
    have h24 : t.v 24=s.v 24 := rfl
    have h23 : t.v 23=s.v 23 := rfl
    have h22 : t.v 22=s.v 22 := rfl
    have h21 : t.v 21=s.v 21 := rfl
    have h20 : t.v 20=s.v 20 := rfl
    have h19 : t.v 19=s.v 19 := rfl
    have h18 : t.v 18=s.v 18 := rfl
    have h17 : t.v 17=s.v 17 := rfl
    rw [h1,h6,h4,h2,h16,h7,h5,h3,h24,h23,h22,h21,h20,h19,h18,h17]
    exact .hold _ _

theorem b701 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 701 s) (edge : (q=701 ∨ q=777)) (len : cs.length=16) : transition 701 q (.absorb 16) s cs bs := by
  let t := post block701 s (input 701 cs)
  refine ⟨t,applyPost checked701 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl|rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact ⟨extras.1,extras.2⟩
    · exact trivial
  · have place : live q t = live 701 t := by rcases edge with rfl|rfl <;> rfl
    rw [place]
    let g : CrcLaneDecode.Group := ⟨false,true,16⟩
    have hit : CrcLaneDecode.group 701=some g := rfl
    have certified := CrcLaneDecode.qualified hit s.v (CrcLaneDecode.wordAt cs)
    have coefficient : (16,kl,kh) ∈ hardwarePairs := by decide +kernel
    have vectors : [t.v 1,t.v 6,t.v 4,t.v 2,t.v 16,t.v 7,t.v 5,t.v 3,t.v 24,t.v 23,t.v 22,t.v 21,t.v 20,t.v 19,t.v 18,t.v 17] =
      [fold (lo (s.v 1)) (hi (s.v 1)) kl kh ^^^ (CrcLaneDecode.wordAt cs 0),fold (lo (s.v 6)) (hi (s.v 6)) kl kh ^^^ (CrcLaneDecode.wordAt cs 1),fold (lo (s.v 4)) (hi (s.v 4)) kl kh ^^^ (CrcLaneDecode.wordAt cs 2),fold (lo (s.v 2)) (hi (s.v 2)) kl kh ^^^ (CrcLaneDecode.wordAt cs 3),fold (lo (s.v 16)) (hi (s.v 16)) kl kh ^^^ (CrcLaneDecode.wordAt cs 4),fold (lo (s.v 7)) (hi (s.v 7)) kl kh ^^^ (CrcLaneDecode.wordAt cs 5),fold (lo (s.v 5)) (hi (s.v 5)) kl kh ^^^ (CrcLaneDecode.wordAt cs 6),fold (lo (s.v 3)) (hi (s.v 3)) kl kh ^^^ (CrcLaneDecode.wordAt cs 7),fold (lo (s.v 24)) (hi (s.v 24)) kl kh ^^^ (CrcLaneDecode.wordAt cs 8),fold (lo (s.v 23)) (hi (s.v 23)) kl kh ^^^ (CrcLaneDecode.wordAt cs 9),fold (lo (s.v 22)) (hi (s.v 22)) kl kh ^^^ (CrcLaneDecode.wordAt cs 10),fold (lo (s.v 21)) (hi (s.v 21)) kl kh ^^^ (CrcLaneDecode.wordAt cs 11),fold (lo (s.v 20)) (hi (s.v 20)) kl kh ^^^ (CrcLaneDecode.wordAt cs 12),fold (lo (s.v 19)) (hi (s.v 19)) kl kh ^^^ (CrcLaneDecode.wordAt cs 13),fold (lo (s.v 18)) (hi (s.v 18)) kl kh ^^^ (CrcLaneDecode.wordAt cs 14),fold (lo (s.v 17)) (hi (s.v 17)) kl kh ^^^ (CrcLaneDecode.wordAt cs 15)] := by
      have extras := here.2; have cfg0 := here.1
      try dsimp only [cfg] at extras
      simp only [List.cons.injEq,eq_self,and_true]
      repeat' apply And.intro
      · change V.val s (input 701 cs) (.xor (.xor (.mem 0) (.mul false (.reg 1) (.reg 25))) (.mul true (.reg 1) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 16) (.mul false (.reg 6) (.reg 25))) (.mul true (.reg 6) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 32) (.mul false (.reg 4) (.reg 25))) (.mul true (.reg 4) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 48) (.mul false (.reg 2) (.reg 25))) (.mul true (.reg 2) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 64) (.mul false (.reg 16) (.reg 25))) (.mul true (.reg 16) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 80) (.mul false (.reg 7) (.reg 25))) (.mul true (.reg 7) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 96) (.mul false (.reg 5) (.reg 25))) (.mul true (.reg 5) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 112) (.mul false (.reg 3) (.reg 25))) (.mul true (.reg 3) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 128) (.mul false (.reg 24) (.reg 25))) (.mul true (.reg 24) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 144) (.mul false (.reg 23) (.reg 25))) (.mul true (.reg 23) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 160) (.mul false (.reg 22) (.reg 25))) (.mul true (.reg 22) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 176) (.mul false (.reg 21) (.reg 25))) (.mul true (.reg 21) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 192) (.mul false (.reg 20) (.reg 25))) (.mul true (.reg 20) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 208) (.mul false (.reg 19) (.reg 25))) (.mul true (.reg 19) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 224) (.mul false (.reg 18) (.reg 25))) (.mul true (.reg 18) (.reg 26))) = _
        reduceLane 701, extras, cfg0
      · change V.val s (input 701 cs) (.xor (.xor (.mem 240) (.mul false (.reg 17) (.reg 25))) (.mul true (.reg 17) (.reg 26))) = _
        reduceLane 701, extras, cfg0
    have remainders := congrArg (List.map remW) vectors
    simp only [List.map_cons,List.map_nil,remFold coefficient] at remainders
    have raw : CrcLaneDecode.outputs 701 s.v (CrcLaneDecode.wordAt cs)=some (live 701 t) := by
      rw [certified]; apply congrArg some; exact remainders.symm
    exact CrcLaneDecode.RegisterStep.absorb hit rfl s.v bs cs len raw

theorem b777 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 777 s) (edge : (q=865 ∨ q=821)) (len : cs.length=0) : transition 777 q (.merge 8) s cs bs := by
  let t := post block777 s (input 777 cs)
  refine ⟨t,applyPost checked777 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl|rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
    · exact ⟨rfl,by change hi (0xd7d86b2af73de740#64 ++ 0xd7d86b2af73de740#64)=_; rw [hi,BitVec.extractLsb'_append_eq_left];rfl⟩
  · have place : live q t = live 865 t := by rcases edge with rfl|rfl <;> rfl
    rw [place]
    have empty := List.eq_nil_of_length_eq_zero len
    subst cs
    let g : CrcLaneDecode.Group := ⟨false,false,8⟩
    have hit : CrcLaneDecode.group 777=some g := rfl
    have certified := CrcLaneDecode.qualified hit s.v (fun _ => 0)
    have coefficient : (8,k8l,k8h) ∈ hardwarePairs := by decide +kernel
    have vectors : [t.v 1,t.v 6,t.v 4,t.v 2,t.v 16,t.v 7,t.v 5,t.v 3] =
      [fold (lo (s.v 1)) (hi (s.v 1)) k8l k8h ^^^ (s.v 24),fold (lo (s.v 6)) (hi (s.v 6)) k8l k8h ^^^ (s.v 23),fold (lo (s.v 4)) (hi (s.v 4)) k8l k8h ^^^ (s.v 22),fold (lo (s.v 2)) (hi (s.v 2)) k8l k8h ^^^ (s.v 21),fold (lo (s.v 16)) (hi (s.v 16)) k8l k8h ^^^ (s.v 20),fold (lo (s.v 7)) (hi (s.v 7)) k8l k8h ^^^ (s.v 19),fold (lo (s.v 5)) (hi (s.v 5)) k8l k8h ^^^ (s.v 18),fold (lo (s.v 3)) (hi (s.v 3)) k8l k8h ^^^ (s.v 17)] := by
      have extras := here.2; have cfg0 := here.1
      try dsimp only [cfg] at extras
      simp only [List.cons.injEq,eq_self,and_true]
      repeat' apply And.intro
      · change V.val s (input 777 []) (.xor (.reg 24) (.xor (.mul true (.reg 1) (.both (.lit 0xd7d86b2af73de740))) (.mul false (.reg 1) (.low (.lit 0x8757d71d4fcc1000))))) = _
        reduceLane 777, extras, cfg0
      · change V.val s (input 777 []) (.xor (.reg 23) (.xor (.mul true (.reg 6) (.both (.lit 0xd7d86b2af73de740))) (.mul false (.reg 6) (.low (.lit 0x8757d71d4fcc1000))))) = _
        reduceLane 777, extras, cfg0
      · change V.val s (input 777 []) (.xor (.reg 22) (.xor (.mul true (.reg 4) (.both (.lit 0xd7d86b2af73de740))) (.mul false (.reg 4) (.low (.lit 0x8757d71d4fcc1000))))) = _
        reduceLane 777, extras, cfg0
      · change V.val s (input 777 []) (.xor (.reg 21) (.xor (.mul true (.reg 2) (.both (.lit 0xd7d86b2af73de740))) (.mul false (.reg 2) (.low (.lit 0x8757d71d4fcc1000))))) = _
        reduceLane 777, extras, cfg0
      · change V.val s (input 777 []) (.xor (.reg 20) (.xor (.mul true (.reg 16) (.both (.lit 0xd7d86b2af73de740))) (.mul false (.reg 16) (.low (.lit 0x8757d71d4fcc1000))))) = _
        reduceLane 777, extras, cfg0
      · change V.val s (input 777 []) (.xor (.reg 19) (.xor (.mul true (.reg 7) (.both (.lit 0xd7d86b2af73de740))) (.mul false (.reg 7) (.low (.lit 0x8757d71d4fcc1000))))) = _
        reduceLane 777, extras, cfg0
      · change V.val s (input 777 []) (.xor (.reg 18) (.xor (.mul true (.reg 5) (.both (.lit 0xd7d86b2af73de740))) (.mul false (.reg 5) (.low (.lit 0x8757d71d4fcc1000))))) = _
        reduceLane 777, extras, cfg0
      · change V.val s (input 777 []) (.xor (.reg 17) (.xor (.mul true (.reg 3) (.both (.lit 0xd7d86b2af73de740))) (.mul false (.reg 3) (.low (.lit 0x8757d71d4fcc1000))))) = _
        reduceLane 777, extras, cfg0
    have remainders := congrArg (List.map remW) vectors
    simp only [List.map_cons,List.map_nil,remFold coefficient] at remainders
    have raw : CrcLaneDecode.outputs 777 s.v (fun _ => 0)=some (live 865 t) := by
      rw [certified]; apply congrArg some; exact remainders.symm
    exact CrcLaneDecode.RegisterStep.merge hit rfl s.v (fun _ => 0) bs raw

theorem b821 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 821 s) (edge : (q=822)) (len : cs.length=0) : transition 821 q .hold s cs bs := by
  let t := post block821 s (input 821 cs)
  refine ⟨t,applyPost checked821 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact ⟨by change lo ((s.x 14).setWidth 128)=k8l; simp [lo,extras.1],extras.2⟩
  · have place : live q t = live 822 t := by rcases edge with rfl <;> rfl
    rw [place]
    have empty := List.eq_nil_of_length_eq_zero len
    subst cs
    change CrcLaneDecode.RegisterStep 821 .hold [remW (s.v 1),remW (s.v 6),remW (s.v 4),remW (s.v 2),remW (s.v 16),remW (s.v 7),remW (s.v 5),remW (s.v 3)] bs [remW (t.v 1),remW (t.v 6),remW (t.v 4),remW (t.v 2),remW (t.v 16),remW (t.v 7),remW (t.v 5),remW (t.v 3)] bs
    have h1 : t.v 1=s.v 1 := rfl
    have h6 : t.v 6=s.v 6 := rfl
    have h4 : t.v 4=s.v 4 := rfl
    have h2 : t.v 2=s.v 2 := rfl
    have h16 : t.v 16=s.v 16 := rfl
    have h7 : t.v 7=s.v 7 := rfl
    have h5 : t.v 5=s.v 5 := rfl
    have h3 : t.v 3=s.v 3 := rfl
    rw [h1,h6,h4,h2,h16,h7,h5,h3]
    exact .hold _ _

theorem b822 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 822 s) (edge : (q=822 ∨ q=862)) (len : cs.length=8) : transition 822 q (.absorb 8) s cs bs := by
  let t := post block822 s (input 822 cs)
  refine ⟨t,applyPost checked822 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl|rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact ⟨extras.1,extras.2⟩
    · exact trivial
  · have place : live q t = live 822 t := by rcases edge with rfl|rfl <;> rfl
    rw [place]
    let g : CrcLaneDecode.Group := ⟨false,true,8⟩
    have hit : CrcLaneDecode.group 822=some g := rfl
    have certified := CrcLaneDecode.qualified hit s.v (CrcLaneDecode.wordAt cs)
    have coefficient : (8,k8l,k8h) ∈ hardwarePairs := by decide +kernel
    have vectors : [t.v 1,t.v 6,t.v 4,t.v 2,t.v 16,t.v 7,t.v 5,t.v 3] =
      [fold (lo (s.v 1)) (hi (s.v 1)) k8l k8h ^^^ (CrcLaneDecode.wordAt cs 0),fold (lo (s.v 6)) (hi (s.v 6)) k8l k8h ^^^ (CrcLaneDecode.wordAt cs 1),fold (lo (s.v 4)) (hi (s.v 4)) k8l k8h ^^^ (CrcLaneDecode.wordAt cs 2),fold (lo (s.v 2)) (hi (s.v 2)) k8l k8h ^^^ (CrcLaneDecode.wordAt cs 3),fold (lo (s.v 16)) (hi (s.v 16)) k8l k8h ^^^ (CrcLaneDecode.wordAt cs 4),fold (lo (s.v 7)) (hi (s.v 7)) k8l k8h ^^^ (CrcLaneDecode.wordAt cs 5),fold (lo (s.v 5)) (hi (s.v 5)) k8l k8h ^^^ (CrcLaneDecode.wordAt cs 6),fold (lo (s.v 3)) (hi (s.v 3)) k8l k8h ^^^ (CrcLaneDecode.wordAt cs 7)] := by
      have extras := here.2; have cfg0 := here.1
      try dsimp only [cfg] at extras
      simp only [List.cons.injEq,eq_self,and_true]
      repeat' apply And.intro
      · change V.val s (input 822 cs) (.xor (.xor (.mem 0) (.mul false (.reg 1) (.reg 17))) (.mul true (.reg 1) (.reg 25))) = _
        reduceLane 822, extras, cfg0
      · change V.val s (input 822 cs) (.xor (.xor (.mem 16) (.mul false (.reg 6) (.reg 17))) (.mul true (.reg 6) (.reg 25))) = _
        reduceLane 822, extras, cfg0
      · change V.val s (input 822 cs) (.xor (.xor (.mem 32) (.mul false (.reg 4) (.reg 17))) (.mul true (.reg 4) (.reg 25))) = _
        reduceLane 822, extras, cfg0
      · change V.val s (input 822 cs) (.xor (.xor (.mem 48) (.mul false (.reg 2) (.reg 17))) (.mul true (.reg 2) (.reg 25))) = _
        reduceLane 822, extras, cfg0
      · change V.val s (input 822 cs) (.xor (.xor (.mem 64) (.mul false (.reg 16) (.reg 17))) (.mul true (.reg 16) (.reg 25))) = _
        reduceLane 822, extras, cfg0
      · change V.val s (input 822 cs) (.xor (.xor (.mem 80) (.mul false (.reg 7) (.reg 17))) (.mul true (.reg 7) (.reg 25))) = _
        reduceLane 822, extras, cfg0
      · change V.val s (input 822 cs) (.xor (.xor (.mem 96) (.mul false (.reg 5) (.reg 17))) (.mul true (.reg 5) (.reg 25))) = _
        reduceLane 822, extras, cfg0
      · change V.val s (input 822 cs) (.xor (.xor (.mem 112) (.mul false (.reg 3) (.reg 17))) (.mul true (.reg 3) (.reg 25))) = _
        reduceLane 822, extras, cfg0
    have remainders := congrArg (List.map remW) vectors
    simp only [List.map_cons,List.map_nil,remFold coefficient] at remainders
    have raw : CrcLaneDecode.outputs 822 s.v (CrcLaneDecode.wordAt cs)=some (live 822 t) := by
      rw [certified]; apply congrArg some; exact remainders.symm
    exact CrcLaneDecode.RegisterStep.absorb hit rfl s.v bs cs len raw

theorem b862 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 862 s) (edge : (q=865)) (len : cs.length=0) : transition 862 q .hold s cs bs := by
  let t := post block862 s (input 862 cs)
  refine ⟨t,applyPost checked862 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
  · have place : live q t = live 865 t := by rcases edge with rfl <;> rfl
    rw [place]
    have empty := List.eq_nil_of_length_eq_zero len
    subst cs
    change CrcLaneDecode.RegisterStep 862 .hold [remW (s.v 1),remW (s.v 6),remW (s.v 4),remW (s.v 2),remW (s.v 16),remW (s.v 7),remW (s.v 5),remW (s.v 3)] bs [remW (t.v 1),remW (t.v 6),remW (t.v 4),remW (t.v 2),remW (t.v 16),remW (t.v 7),remW (t.v 5),remW (t.v 3)] bs
    have h1 : t.v 1=s.v 1 := rfl
    have h6 : t.v 6=s.v 6 := rfl
    have h4 : t.v 4=s.v 4 := rfl
    have h2 : t.v 2=s.v 2 := rfl
    have h16 : t.v 16=s.v 16 := rfl
    have h7 : t.v 7=s.v 7 := rfl
    have h5 : t.v 5=s.v 5 := rfl
    have h3 : t.v 3=s.v 3 := rfl
    rw [h1,h6,h4,h2,h16,h7,h5,h3]
    exact .hold _ _

theorem b863 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 863 s) (edge : (q=865)) (len : cs.length=0) : transition 863 q .hold s cs bs := by
  let t := post block863 s (input 863 cs)
  refine ⟨t,applyPost checked863 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
  · have place : live q t = live 865 t := by rcases edge with rfl <;> rfl
    rw [place]
    have empty := List.eq_nil_of_length_eq_zero len
    subst cs
    change CrcLaneDecode.RegisterStep 863 .hold [remW (s.v 1),remW (s.v 6),remW (s.v 4),remW (s.v 2),remW (s.v 16),remW (s.v 7),remW (s.v 5),remW (s.v 3)] bs [remW (t.v 1),remW (t.v 6),remW (t.v 4),remW (t.v 2),remW (t.v 16),remW (t.v 7),remW (t.v 5),remW (t.v 3)] bs
    have h1 : t.v 1=s.v 1 := rfl
    have h6 : t.v 6=s.v 6 := rfl
    have h4 : t.v 4=s.v 4 := rfl
    have h2 : t.v 2=s.v 2 := rfl
    have h16 : t.v 16=s.v 16 := rfl
    have h7 : t.v 7=s.v 7 := rfl
    have h5 : t.v 5=s.v 5 := rfl
    have h3 : t.v 3=s.v 3 := rfl
    rw [h1,h6,h4,h2,h16,h7,h5,h3]
    exact .hold _ _

theorem b865 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 865 s) (edge : (q=914 ∨ q=893)) (len : cs.length=0) : transition 865 q (.merge 4) s cs bs := by
  let t := post block865 s (input 865 cs)
  refine ⟨t,applyPost checked865 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl|rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
    · exact ⟨rfl,by change hi (0x81f6054a7842df4#64 ++ 0x81f6054a7842df4#64)=_; rw [hi,BitVec.extractLsb'_append_eq_left];rfl⟩
  · have place : live q t = live 914 t := by rcases edge with rfl|rfl <;> rfl
    rw [place]
    have empty := List.eq_nil_of_length_eq_zero len
    subst cs
    let g : CrcLaneDecode.Group := ⟨false,false,4⟩
    have hit : CrcLaneDecode.group 865=some g := rfl
    have certified := CrcLaneDecode.qualified hit s.v (fun _ => 0)
    have coefficient : (4,(Residual.coeff 4).1,(Residual.coeff 4).2) ∈ hardwarePairs := by decide +kernel
    have vectors : [t.v 16,t.v 1,t.v 4,t.v 2] =
      [fold (lo (s.v 1)) (hi (s.v 1)) (Residual.coeff 4).1 (Residual.coeff 4).2 ^^^ (s.v 16),fold (lo (s.v 6)) (hi (s.v 6)) (Residual.coeff 4).1 (Residual.coeff 4).2 ^^^ (s.v 7),fold (lo (s.v 4)) (hi (s.v 4)) (Residual.coeff 4).1 (Residual.coeff 4).2 ^^^ (s.v 5),fold (lo (s.v 2)) (hi (s.v 2)) (Residual.coeff 4).1 (Residual.coeff 4).2 ^^^ (s.v 3)] := by
      have extras := here.2; have cfg0 := here.1
      try dsimp only [cfg] at extras
      simp only [List.cons.injEq,eq_self,and_true]
      repeat' apply And.intro
      · change V.val s (input 865 []) (.xor (.reg 16) (.xor (.mul true (.reg 1) (.both (.lit 0x81f6054a7842df4))) (.mul false (.reg 1) (.low (.lit 0x6ae3efbb9dd441f3))))) = _
        reduceLane 865, extras, cfg0
      · change V.val s (input 865 []) (.xor (.reg 7) (.xor (.mul true (.reg 6) (.both (.lit 0x81f6054a7842df4))) (.mul false (.reg 6) (.low (.lit 0x6ae3efbb9dd441f3))))) = _
        reduceLane 865, extras, cfg0
      · change V.val s (input 865 []) (.xor (.reg 5) (.xor (.mul true (.reg 4) (.both (.lit 0x81f6054a7842df4))) (.mul false (.reg 4) (.low (.lit 0x6ae3efbb9dd441f3))))) = _
        reduceLane 865, extras, cfg0
      · change V.val s (input 865 []) (.xor (.reg 3) (.xor (.mul true (.reg 2) (.both (.lit 0x81f6054a7842df4))) (.mul false (.reg 2) (.low (.lit 0x6ae3efbb9dd441f3))))) = _
        reduceLane 865, extras, cfg0
    have remainders := congrArg (List.map remW) vectors
    simp only [List.map_cons,List.map_nil,remFold coefficient] at remainders
    have raw : CrcLaneDecode.outputs 865 s.v (fun _ => 0)=some (live 914 t) := by
      rw [certified]; apply congrArg some; exact remainders.symm
    exact CrcLaneDecode.RegisterStep.merge hit rfl s.v (fun _ => 0) bs raw

theorem b893 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 893 s) (edge : (q=914)) (len : cs.length=4) : transition 893 q (.absorb 4) s cs bs := by
  let t := post block893 s (input 893 cs)
  refine ⟨t,applyPost checked893 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
  · have place : live q t = live 914 t := by rcases edge with rfl <;> rfl
    rw [place]
    let g : CrcLaneDecode.Group := ⟨false,true,4⟩
    have hit : CrcLaneDecode.group 893=some g := rfl
    have certified := CrcLaneDecode.qualified hit s.v (CrcLaneDecode.wordAt cs)
    have coefficient : (4,(Residual.coeff 4).1,(Residual.coeff 4).2) ∈ hardwarePairs := by decide +kernel
    have vectors : [t.v 16,t.v 1,t.v 4,t.v 2] =
      [fold (lo (s.v 16)) (hi (s.v 16)) (Residual.coeff 4).1 (Residual.coeff 4).2 ^^^ (CrcLaneDecode.wordAt cs 0),fold (lo (s.v 1)) (hi (s.v 1)) (Residual.coeff 4).1 (Residual.coeff 4).2 ^^^ (CrcLaneDecode.wordAt cs 1),fold (lo (s.v 4)) (hi (s.v 4)) (Residual.coeff 4).1 (Residual.coeff 4).2 ^^^ (CrcLaneDecode.wordAt cs 2),fold (lo (s.v 2)) (hi (s.v 2)) (Residual.coeff 4).1 (Residual.coeff 4).2 ^^^ (CrcLaneDecode.wordAt cs 3)] := by
      have extras := here.2; have cfg0 := here.1
      try dsimp only [cfg] at extras
      simp only [List.cons.injEq,eq_self,and_true]
      repeat' apply And.intro
      · change V.val s (input 893 cs) (.xor (.mem 0) (.xor (.mul false (.reg 16) (.low (.reg 14))) (.mul true (.reg 16) (.reg 17)))) = _
        reduceLane 893, extras, cfg0
      · change V.val s (input 893 cs) (.xor (.mem 16) (.xor (.mul false (.reg 1) (.low (.reg 14))) (.mul true (.reg 1) (.reg 17)))) = _
        reduceLane 893, extras, cfg0
      · change V.val s (input 893 cs) (.xor (.mem 32) (.xor (.mul false (.reg 4) (.low (.reg 14))) (.mul true (.reg 4) (.reg 17)))) = _
        reduceLane 893, extras, cfg0
      · change V.val s (input 893 cs) (.xor (.mem 48) (.xor (.mul false (.reg 2) (.low (.reg 14))) (.mul true (.reg 2) (.reg 17)))) = _
        reduceLane 893, extras, cfg0
    have remainders := congrArg (List.map remW) vectors
    simp only [List.map_cons,List.map_nil,remFold coefficient] at remainders
    have raw : CrcLaneDecode.outputs 893 s.v (CrcLaneDecode.wordAt cs)=some (live 914 t) := by
      rw [certified]; apply congrArg some; exact remainders.symm
    exact CrcLaneDecode.RegisterStep.absorb hit rfl s.v bs cs len raw

theorem b914 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 914 s) (edge : (q=945 ∨ q=934)) (len : cs.length=0) : transition 914 q (.merge 2) s cs bs := by
  let t := post block914 s (input 914 cs)
  refine ⟨t,applyPost checked914 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl|rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
    · exact ⟨rfl,by change hi (0x3be653a30fe1af51#64 ++ 0x3be653a30fe1af51#64)=_; rw [hi,BitVec.extractLsb'_append_eq_left];rfl⟩
  · have place : live q t = live 945 t := by rcases edge with rfl|rfl <;> rfl
    rw [place]
    have empty := List.eq_nil_of_length_eq_zero len
    subst cs
    let g : CrcLaneDecode.Group := ⟨false,false,2⟩
    have hit : CrcLaneDecode.group 914=some g := rfl
    have certified := CrcLaneDecode.qualified hit s.v (fun _ => 0)
    have coefficient : (2,(Residual.coeff 2).1,(Residual.coeff 2).2) ∈ hardwarePairs := by decide +kernel
    have vectors : [t.v 3,t.v 1] =
      [fold (lo (s.v 16)) (hi (s.v 16)) (Residual.coeff 2).1 (Residual.coeff 2).2 ^^^ (s.v 4),fold (lo (s.v 1)) (hi (s.v 1)) (Residual.coeff 2).1 (Residual.coeff 2).2 ^^^ (s.v 2)] := by
      have extras := here.2; have cfg0 := here.1
      try dsimp only [cfg] at extras
      simp only [List.cons.injEq,eq_self,and_true]
      repeat' apply And.intro
      · change V.val s (input 914 []) (.xor (.reg 4) (.xor (.mul true (.reg 16) (.both (.lit 0x3be653a30fe1af51))) (.mul false (.reg 16) (.low (.lit 0x60095b008a9efa44))))) = _
        reduceLane 914, extras, cfg0
      · change V.val s (input 914 []) (.xor (.reg 2) (.xor (.mul true (.reg 1) (.both (.lit 0x3be653a30fe1af51))) (.mul false (.reg 1) (.low (.lit 0x60095b008a9efa44))))) = _
        reduceLane 914, extras, cfg0
    have remainders := congrArg (List.map remW) vectors
    simp only [List.map_cons,List.map_nil,remFold coefficient] at remainders
    have raw : CrcLaneDecode.outputs 914 s.v (fun _ => 0)=some (live 945 t) := by
      rw [certified]; apply congrArg some; exact remainders.symm
    exact CrcLaneDecode.RegisterStep.merge hit rfl s.v (fun _ => 0) bs raw

theorem b934 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 934 s) (edge : (q=945)) (len : cs.length=2) : transition 934 q (.absorb 2) s cs bs := by
  let t := post block934 s (input 934 cs)
  refine ⟨t,applyPost checked934 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
  · have place : live q t = live 945 t := by rcases edge with rfl <;> rfl
    rw [place]
    let g : CrcLaneDecode.Group := ⟨false,true,2⟩
    have hit : CrcLaneDecode.group 934=some g := rfl
    have certified := CrcLaneDecode.qualified hit s.v (CrcLaneDecode.wordAt cs)
    have coefficient : (2,(Residual.coeff 2).1,(Residual.coeff 2).2) ∈ hardwarePairs := by decide +kernel
    have vectors : [t.v 3,t.v 1] =
      [fold (lo (s.v 3)) (hi (s.v 3)) (Residual.coeff 2).1 (Residual.coeff 2).2 ^^^ (CrcLaneDecode.wordAt cs 0),fold (lo (s.v 1)) (hi (s.v 1)) (Residual.coeff 2).1 (Residual.coeff 2).2 ^^^ (CrcLaneDecode.wordAt cs 1)] := by
      have extras := here.2; have cfg0 := here.1
      try dsimp only [cfg] at extras
      simp only [List.cons.injEq,eq_self,and_true]
      repeat' apply And.intro
      · change V.val s (input 934 cs) (.xor (.mem 0) (.xor (.mul false (.reg 3) (.low (.reg 15))) (.mul true (.reg 3) (.reg 5)))) = _
        reduceLane 934, extras, cfg0
      · change V.val s (input 934 cs) (.xor (.mem 16) (.xor (.mul false (.reg 1) (.low (.reg 15))) (.mul true (.reg 1) (.reg 5)))) = _
        reduceLane 934, extras, cfg0
    have remainders := congrArg (List.map remW) vectors
    simp only [List.map_cons,List.map_nil,remFold coefficient] at remainders
    have raw : CrcLaneDecode.outputs 934 s.v (CrcLaneDecode.wordAt cs)=some (live 945 t) := by
      rw [certified]; apply congrArg some; exact remainders.symm
    exact CrcLaneDecode.RegisterStep.absorb hit rfl s.v bs cs len raw

theorem b945 (s : Regs) (q : Nat) (cs : List Chunk) (bs : List (BitVec 8))
    (here : cfg 945 s) (edge : (q=950)) (len : cs.length=0) : transition 945 q (.merge 1) s cs bs := by
  let t := post block945 s (input 945 cs)
  refine ⟨t,applyPost checked945 _ _,?_,?_⟩
  · rcases here with ⟨⟨f,k,r,x,h⟩,extras⟩
    rcases edge with rfl
    all_goals refine ⟨⟨f,k,r,x,h⟩,?_⟩
    · exact trivial
  · have place : live q t = live 950 t := by rcases edge with rfl <;> rfl
    rw [place]
    have empty := List.eq_nil_of_length_eq_zero len
    subst cs
    let g : CrcLaneDecode.Group := ⟨false,false,1⟩
    have hit : CrcLaneDecode.group 945=some g := rfl
    have certified := CrcLaneDecode.qualified hit s.v (fun _ => 0)
    have coefficient : (1,(Residual.coeff 1).1,(Residual.coeff 1).2) ∈ hardwarePairs := by decide +kernel
    have vectors : [t.v 1] =
      [fold (lo (s.v 3)) (hi (s.v 3)) (Residual.coeff 1).1 (Residual.coeff 1).2 ^^^ (s.v 1)] := by
      have extras := here.2; have cfg0 := here.1
      try dsimp only [cfg] at extras
      simp only [List.cons.injEq,eq_self,and_true]
      repeat' apply And.intro
      · change V.val s (input 945 []) (.xor (.reg 1) (.xor (.mul true (.reg 3) (.reg 0)) (.mul false (.reg 3) (.low (.reg 13))))) = _
        reduceLane 945, extras, cfg0
    have remainders := congrArg (List.map remW) vectors
    simp only [List.map_cons,List.map_nil,remFold coefficient] at remainders
    have raw : CrcLaneDecode.outputs 945 s.v (fun _ => 0)=some (live 950 t) := by
      rw [certified]; apply congrArg some; exact remainders.symm
    exact CrcLaneDecode.RegisterStep.merge hit rfl s.v (fun _ => 0) bs raw
end Norito.Release.CrcReadWide
