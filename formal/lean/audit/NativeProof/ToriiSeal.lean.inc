namespace SealControl
open MakotoPkg MakotoPkg.m_sha2
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
noncomputable section

-- Membership, length and integer-indexed byte ranges. No digest values
-- or compression results need to be evaluated for the counterexample.
def ranged (xs : List Int) (m : Int) : Prop :=
  ∀ z, z ∈ xs → 0 ≤ z ∧ z ≤ m

theorem ranged_get {xs : List Int} {m e : Int} (h : ranged xs m) (hm : 0 ≤ m) :
    ∀ i : Int, 0 ≤ i → i < e → (0 ≤ Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i ≤ m) := by
  intro i hi _
  unfold Makoto.Seq.get
  rw [if_pos hi, List.getD_eq_getElem?_getD]
  cases hval : xs[i.toNat]? with
  | none => exact ⟨by decide, hm⟩
  | some a => exact h a (List.mem_of_getElem? hval)

theorem ranged_set {xs : List Int} {m v : Int} (h : ranged xs m) (hv : 0 ≤ v ∧ v ≤ m) (i : Nat) :
    ranged (xs.set i v) m := by
  induction xs generalizing i with
  | nil => simp [ranged]
  | cons x xs ih =>
    have ht : ranged xs m := fun z hz => h z (List.mem_cons_of_mem x hz)
    intro z hz
    cases i with
    | zero =>
      simp only [List.set, List.mem_cons] at hz
      rcases hz with rfl | mem
      · exact hv
      · exact ht z mem
    | succ i =>
      simp only [List.set, List.mem_cons] at hz
      rcases hz with rfl | mem
      · exact h _ (by simp)
      · exact ih ht i z mem

theorem ranged_rep {v m : Int} (n : Nat) (h : 0 ≤ v ∧ v ≤ m) : ranged (List.replicate n v) m := by
  intro z hz
  exact (List.mem_replicate.mp hz).2.symm ▸ h

theorem mod32 (z : Int) : 0 ≤ z % 4294967296 ∧ z % 4294967296 ≤ 4294967295 :=
  ⟨Int.emod_nonneg z (by decide), Int.lt_add_one_iff.mp (Int.emod_lt_of_pos z (by decide))⟩

theorem word_domain (a b : List Int) :
    Makoto.Seq.len (sf_compressed a b) = 8 ∧
      ∀ i, 0 ≤ i → i < 8 → 0 ≤ Makoto.Seq.get (sf_compressed a b) i ∧
        Makoto.Seq.get (sf_compressed a b) i ≤ 4294967295 := by
  constructor
  · rfl
  apply ranged_get _ (by decide)
  intro z hz
  simp only [sf_compressed, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply mod32

theorem encoded_bytes (a b : List Int) (n : Nat) (hn : n ≤ 32) :
    (sf_encoded (sf_compressed a b) n).length = 32 ∧
    ranged (sf_encoded (sf_compressed a b) n) 255 := by
  induction n with
  | zero =>
    rw [sf_encoded, dif_pos ⟨word_domain a b, by decide⟩, Int.natCast_zero, dif_pos rfl]
    exact ⟨List.length_replicate, ranged_rep 32 (by decide)⟩
  | succ n ih =>
    have step := ih (by omega)
    rw [sf_encoded, dif_pos ⟨word_domain a b, by omega⟩, dif_neg (by omega)]
    simp only [Makoto.Seq.update, Int.natCast_succ, Int.add_sub_cancel, if_pos (Int.natCast_nonneg _),
      List.length_set, step.1, true_and]
    apply ranged_set step.2
    unfold sf_output_byte
    exact ⟨Int.emod_nonneg _ (by decide), Int.lt_add_one_iff.mp (Int.emod_lt_of_pos _ (by decide))⟩

theorem digest_prefix (ctx : T_Sha256) :
    Makoto.Seq.len (Makoto.Seq.subrange (sf_finished ctx) 0 16) = 16 ∧
    ∀ i, 0 ≤ i → i < 16 →
      0 ≤ Makoto.Seq.get (Makoto.Seq.subrange (sf_finished ctx) 0 16) i ∧
      Makoto.Seq.get (Makoto.Seq.subrange (sf_finished ctx) 0 16) i ≤ 255 := by
  have h : (sf_finished ctx).length = 32 ∧ ranged (sf_finished ctx) 255 := by
    unfold sf_finished sf_final_words
    apply encoded_bytes _ _ 32 (by decide)
  constructor
  · simp [Makoto.Seq.len, Makoto.Seq.subrange, h.1]
  apply ranged_get _ (by decide)
  exact fun z hz => h.2 z (List.mem_of_mem_drop (List.mem_of_mem_take hz))


open MakotoPkg.m_encoder

abbrev label : List Int :=
  [105,114,111,104,97,46,116,111,114,105,105,46,118,49,46,108,101,100,103,101,114,46,
   114,101,115,111,117,114,99,101,45,110,97,109,101,115,46,114,101,115,112,111,110,115,101]
abbrev ctx : T_Sha256 :=
  sf_appended (sf_appended sf_initial
    [110,111,114,105,116,111,58,118,49,58,116,121,112,101,45,110,97,109,101,0]) label
abbrev schema := Makoto.Seq.subrange (sf_finished ctx) 0 16
abbrev packet : List Int := List.replicate 512 0
abbrev salt : List Int := List.replicate 32 7
abbrev genesis : List Int := List.replicate 32 5
abbrev block : List Int := List.replicate 48 1
abbrev world : List Int := [87,111,114,108,100]
abbrev keys : List Int := [75,101,121,115]
abbrev compact := m_payload.T_Layout.v_Compact
abbrev top : Int := 18446744073709551615

-- The two field openings succeed. The first write may fail without
-- changing the packet or advancing its cursor. All later writes retain
-- that state, including across the two loop exits.
abbrev start : T_Writer := ⟨compact,8,40,false,false,top⟩
abbrev first : T_Writer := ⟨compact,8,41,false,false,40⟩
abbrev second : T_Writer := ⟨compact,8,42,false,false,41⟩
abbrev failed : T_Writer := ⟨compact,8,42,true,false,41⟩
abbrev outer : T_Mark := ⟨40,top⟩
abbrev inner : T_Mark := ⟨41,40⟩
abbrev mark : T_Mark := ⟨42,41⟩

theorem literalOK {xs : List Int} {e : Int}
    (h : xs.all (fun x => decide (0 ≤ x ∧ x ≤ 255)) = true) :
    ∀ i, 0 ≤ i → i < e → 0 ≤ Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i ≤ 255 := by
  apply ranged_get _ (by decide)
  exact fun z hz => of_decide_eq_true (List.all_eq_true.mp h z hz)

theorem packetLength : Makoto.Seq.len packet = 512 := by
  simp [Makoto.Seq.len, packet]

theorem packetOK :
    0 ≤ Makoto.Seq.len packet ∧ Makoto.Seq.len packet ≤ 67108864 ∧
      ∀ i, 0 ≤ i → i < Makoto.Seq.len packet →
        0 ≤ Makoto.Seq.get packet i ∧ Makoto.Seq.get packet i ≤ 255 := by
  rw [packetLength]
  exact ⟨by decide, by decide, ranged_get (ranged_rep 512 (by decide)) (by decide)⟩

theorem write (xs : List Int) : sf_write_state second failed xs xs true := by
  simp [sf_write_state]

theorem stay (xs : List Int) (length : Bool) : sf_write_state failed failed xs xs length := by
  simp [sf_write_state]

theorem negative_seal : ¬ (
-- statement resource_names::challenged_envelope_binds_height_network_and_nonce#s60.assert.1
) := by
  intro goal
  exact goal
    label schema schema schema packet compact start start start outer
    first packet packet first outer outer inner second packet packet
    second inner inner salt failed packet packet failed [] failed
    packet packet failed genesis failed packet packet failed 0 packet
    failed 7 false mark failed packet packet failed mark mark
    mark failed packet packet failed mark mark mark failed packet
    packet failed mark mark failed packet packet failed failed packet
    packet failed 0 packet failed 11 false failed packet packet
    failed mark failed packet packet failed mark mark block failed
    packet packet failed failed packet packet failed failed packet packet
    failed failed packet packet failed failed packet packet failed failed
    packet packet failed failed packet packet failed world failed packet
    packet failed failed packet packet failed keys failed packet packet
    failed failed packet packet failed none packet packet none none
    rfl -- h1
    ⟨rfl, literalOK (by decide)⟩ -- h2
    (digest_prefix ctx) -- h3
    rfl -- h4
    rfl -- h5
    rfl -- h6
    (digest_prefix ctx) -- h7
    rfl -- h8
    ⟨packetLength, ranged_get (ranged_rep 512 (by decide)) (by decide)⟩ -- h9
    rfl -- h10
    (by decide) -- h11
    (by decide) -- h12
    (by decide) -- h13
    (by decide) -- h14
    (by decide) -- h15
    (by decide) -- h16
    rfl -- h17
    rfl -- h18
    (by decide) -- h19
    (by decide) -- h20
    (by decide) -- h21
    packetOK -- h22
    rfl -- h23
    (by decide) -- h24
    rfl -- h25
    (by intro he; cases he) -- h26
    (by decide) -- h27
    (by decide) -- h28
    (by decide) -- h29
    rfl -- h30
    rfl -- h31
    rfl -- h32
    rfl -- h33
    (by decide) -- h34
    (by decide) -- h35
    (by decide) -- h36
    packetOK -- h37
    rfl -- h38
    (by decide) -- h39
    rfl -- h40
    (by intro he; cases he) -- h41
    (by decide) -- h42
    (by decide) -- h43
    (by decide) -- h44
    rfl -- h45
    rfl -- h46
    rfl -- h47
    rfl -- h48
    (by decide) -- h49
    rfl -- h50
    ⟨rfl, ranged_get (ranged_rep 32 (by decide)) (by decide)⟩ -- h51
    (by decide) -- h52
    packetOK -- h53
    rfl -- h54
    (write packet) -- h55
    rfl -- h56
    rfl -- h57
    rfl -- h58
    ⟨rfl, literalOK (by decide)⟩ -- h59
    (by decide) -- h60
    packetOK -- h61
    rfl -- h62
    (stay packet true) -- h63
    rfl -- h64
    rfl -- h65
    rfl -- h66
    ⟨rfl, ranged_get (ranged_rep 32 (by decide)) (by decide)⟩ -- h67
    (by decide) -- h68
    packetOK -- h69
    rfl -- h70
    (stay packet true) -- h71
    rfl -- h72
    rfl -- h73
    rfl -- h74
    (by decide) -- h75
    ⟨packetLength, ranged_get (ranged_rep 512 (by decide)) (by decide)⟩ -- h76
    (by decide) -- h77
    (by decide) -- h78
    rfl -- h79
    rfl -- h80
    (by decide) -- h81
    (by decide) -- h82
    packetOK -- h83
    rfl -- h84
    (by decide) -- h85
    rfl -- h86
    (fun _ => rfl) -- h87
    (by intro hn; exact False.elim (hn rfl)) -- h88
    (by intro hn; exact False.elim (hn rfl)) -- h89
    (by intro hn; exact False.elim (hn rfl)) -- h90
    rfl -- h91
    rfl -- h92
    rfl -- h93
    rfl -- h94
    (by decide) -- h95
    (by decide) -- h96
    (by decide) -- h97
    packetOK -- h98
    rfl -- h99
    (by decide) -- h100
    rfl -- h101
    (fun _ => rfl) -- h102
    (by intro hn; exact False.elim (hn rfl)) -- h103
    (by intro hn; exact False.elim (hn rfl)) -- h104
    (by intro hn; exact False.elim (hn rfl)) -- h105
    rfl -- h106
    rfl -- h107
    rfl -- h108
    rfl -- h109
    (by decide) -- h110
    (by decide) -- h111
    (by decide) -- h112
    packetOK -- h113
    rfl -- h114
    (by decide) -- h115
    rfl -- h116
    (fun _ => rfl) -- h117
    (by intro hn; exact False.elim (hn rfl)) -- h118
    (by intro hn; exact False.elim (hn rfl)) -- h119
    (by intro hn; exact False.elim (hn rfl)) -- h120
    rfl -- h121
    rfl -- h122
    rfl -- h123
    rfl -- h124
    (by decide) -- h125
    (by decide) -- h126
    packetOK -- h127
    rfl -- h128
    (stay packet false) -- h129
    rfl -- h130
    rfl -- h131
    (by decide) -- h132
    packetOK -- h133
    rfl -- h134
    (fun _ => ⟨rfl, rfl⟩) -- h135
    (fun _ => rfl) -- h136
    (by intro hn; exact False.elim (hn rfl)) -- h137
    rfl -- h138
    rfl -- h139
    rfl -- h140
    (by decide) -- h141
    ⟨packetLength, ranged_get (ranged_rep 512 (by decide)) (by decide)⟩ -- h142
    (by decide) -- h143
    (by decide) -- h144
    rfl -- h145
    rfl -- h146
    (by decide) -- h147
    packetOK -- h148
    rfl -- h149
    (fun _ => ⟨rfl, rfl⟩) -- h150
    (fun _ => rfl) -- h151
    (by intro hn; exact False.elim (hn rfl)) -- h152
    rfl -- h153
    rfl -- h154
    (by decide) -- h155
    (by decide) -- h156
    packetOK -- h157
    rfl -- h158
    (by decide) -- h159
    rfl -- h160
    (fun _ => rfl) -- h161
    (by intro hn; exact False.elim (hn rfl)) -- h162
    (by intro hn; exact False.elim (hn rfl)) -- h163
    (by intro hn; exact False.elim (hn rfl)) -- h164
    rfl -- h165
    rfl -- h166
    rfl -- h167
    rfl -- h168
    (by decide) -- h169
    rfl -- h170
    ⟨rfl, ranged_get (ranged_rep 48 (by decide)) (by decide)⟩ -- h171
    (by decide) -- h172
    packetOK -- h173
    rfl -- h174
    (stay packet false) -- h175
    rfl -- h176
    rfl -- h177
    (by decide) -- h178
    packetOK -- h179
    rfl -- h180
    (fun _ => ⟨rfl, rfl⟩) -- h181
    (fun _ => rfl) -- h182
    (by intro hn; exact False.elim (hn rfl)) -- h183
    rfl -- h184
    rfl -- h185
    (by decide) -- h186
    packetOK -- h187
    rfl -- h188
    (stay packet true) -- h189
    rfl -- h190
    rfl -- h191
    (by decide) -- h192
    packetOK -- h193
    rfl -- h194
    (fun _ => ⟨rfl, rfl⟩) -- h195
    (fun _ => rfl) -- h196
    (by intro hn; exact False.elim (hn rfl)) -- h197
    rfl -- h198
    rfl -- h199
    (by decide) -- h200
    packetOK -- h201
    rfl -- h202
    (fun _ => ⟨rfl, rfl⟩) -- h203
    (fun _ => rfl) -- h204
    (by intro hn; exact False.elim (hn rfl)) -- h205
    rfl -- h206
    rfl -- h207
    (by decide) -- h208
    packetOK -- h209
    rfl -- h210
    (stay packet true) -- h211
    rfl -- h212
    rfl -- h213
    (by decide) -- h214
    packetOK -- h215
    rfl -- h216
    (fun _ => ⟨rfl, rfl⟩) -- h217
    (fun _ => rfl) -- h218
    (by intro hn; exact False.elim (hn rfl)) -- h219
    rfl -- h220
    rfl -- h221
    rfl -- h222
    ⟨rfl, literalOK (by decide)⟩ -- h223
    (by decide) -- h224
    packetOK -- h225
    rfl -- h226
    (stay packet true) -- h227
    rfl -- h228
    rfl -- h229
    (by decide) -- h230
    packetOK -- h231
    rfl -- h232
    (stay packet true) -- h233
    rfl -- h234
    rfl -- h235
    rfl -- h236
    ⟨rfl, literalOK (by decide)⟩ -- h237
    (by decide) -- h238
    packetOK -- h239
    rfl -- h240
    (stay packet true) -- h241
    rfl -- h242
    rfl -- h243
    (by decide) -- h244
    packetOK -- h245
    rfl -- h246
    (stay packet true) -- h247
    rfl -- h248
    rfl -- h249
    (by intro x e; cases e) -- h250
    packetOK -- h251
    rfl -- h252
    (fun _ => rfl) -- h253
    rfl -- h254
    rfl -- h255
    rfl -- h256
    rfl -- h257
    (by intro x e; cases e) -- h258
    rfl -- h259

#print axioms negative_seal
end
end SealControl
