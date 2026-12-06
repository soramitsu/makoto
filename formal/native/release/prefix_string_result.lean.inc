import PrefixPhysical
import StringSigned
import Utf8Callers

namespace Norito.Release.PrefixString
open Norito.Release.PrefixResult Norito.Release.Utf8Pack MakotoPkg.m_payload MakotoPkg.m_simdutf8
open Norito.Release.Utf8Complete
noncomputable section
open Classical

def first (a : Answer) : Nat := (a.getD (0,0)).1
def second (a : Answer) : Nat := (a.getD (0,0)).2
def word (i : Nat) : W := BitVec.ofNat 64 i

theorem privateSigned (xs : List B) (p e : Nat) (mode : Bool) :
    let r := PrefixNative.entry xs p e mode
    StringSigned.prefixPost (source xs) p e (first r) (second r) mode r.isSome := by
  dsimp only
  have h := PrefixPhysical.result xs p e mode
  cases ans : PrefixNative.entry xs p e mode with
  | none => rw [ans] at h;exact h
  | some pair =>
    obtain ⟨v,q⟩ := pair
    rw [ans] at h
    obtain ⟨hi,end_,_,pref⟩ := h
    have positive := pref.1.1.2.1
    change ((p:Int)<q ∧ (q:Int)≤e ∧ (e:Int)≤Makoto.Seq.len (source xs)) ∧ _
    rw [len]
    exact ⟨by omega,pref⟩

def stringResult (xs : List B) (p e : Nat) (mode : Bool) : Answer :=
  (getPrefix xs p e mode).bind fun (v,q) =>
    if q+v≤e ∧ sf_accepts (source xs) q (q+v : Nat) then some (q,q+v) else none

theorem signed (xs : List B) (p e : Nat) (mode : Bool) :
    let r := stringResult xs p e mode
    StringSigned.readPost (source xs) p e (first r) (second r) mode r.isSome := by
  dsimp only
  have failed (miss : stringResult xs p e mode=none) :
      StringSigned.readPost (source xs) p e 0 0 mode false := by
    change _ ∨ ¬ _
    rw [len]
    by_cases fit : e≤xs.length
    · right;rintro ⟨n,h,le,text⟩
      obtain ⟨v,q,hit,within,valid⟩ := encodedText xs p e mode n (by omega) text
      simp only [stringResult,hit,Option.bind_some,if_pos (And.intro within valid),reduceCtorEq] at miss
    · left;omega
  cases pre : getPrefix xs p e mode with
  | none =>
    have miss : stringResult xs p e mode=none := by simp [stringResult,pre]
    rw [miss];exact failed miss
  | some pair =>
    obtain ⟨v,q⟩ := pair
    by_cases accept : q+v≤e ∧ sf_accepts (source xs) q (q+v : Nat)
    · have reply : stringResult xs p e mode=some (q,q+v) := by simp only [stringResult,pre,Option.bind_some,if_pos accept]
      rw [reply]
      obtain ⟨_,end_,_,pref⟩ := (prefixGraph xs p e v q mode).mp pre
      have positive := pref.1.1.2.1
      change ((((p:Int)<q ∧ (q:Int)≤(q+v : Nat) ∧ ((q+v:Nat):Int)≤e) ∧ _) ∧ _) ∧ _
      rw [len]
      refine And.intro (And.intro (And.intro ⟨by omega,by omega,by omega⟩ (by omega)) accept.2) ?_
      change sf_prefix (source xs) p q mode (((q+v : Nat) : Int)-q)
      rwa [show ((q+v : Nat) : Int)-q = v by omega]
    · have miss : stringResult xs p e mode=none := by simp only [stringResult,pre,Option.bind_some,if_neg accept]
      rw [miss];exact failed miss

def fromRows (layout : Fin 3) (r : Answer) (stop : W) (v : Bool) : BitVec 192 :=
  let start := word (second r)
  let count := word (first r)
  let row := Utf8Callers.readRow layout r.isSome (Utf8Callers.order count (stop-start)) v
  Utf8Callers.readReply row start (start+count)

theorem native (heap : PrefixPhysical.Heap) (base cap pos stop : W) (layout : Fin 3) (v : Bool)
    (exec : let xs := memory heap base cap
            let r := PrefixNative.entry xs pos.toNat stop.toNat (decide (layout.val≠0))
            let q := word (second r)
            let k := word (first r)
            r.isSome=true → k≤stop-q → Utf8Dispatch.Run xs q.toNat (q+k).toNat v) :
    let xs := memory heap base cap
    let mode := decide (layout.val≠0)
    let r := PrefixNative.entry xs pos.toNat stop.toNat mode
    fromRows layout r stop v = PrefixPhysical.record (stringResult xs pos.toNat stop.toNat mode) := by
  let xs := memory heap base cap
  let mode := decide (layout.val≠0)
  let r := getPrefix xs pos.toNat stop.toNat mode
  let q := word (second r)
  let k := word (first r)
  dsimp only at exec ⊢
  rw [PrefixNative.entryLink] at exec ⊢
  change r.isSome=true → k≤stop-q → Utf8Dispatch.Run xs q.toNat (q+k).toNat v at exec
  change fromRows layout r stop v = _
  have bound : r.isSome=true → q≤stop := by
    intro present
    cases eq : r with
    | none => simp [eq] at present
    | some pair =>
      obtain ⟨count,start⟩ := pair
      have g := (prefixGraph xs pos.toNat stop.toNat count start mode).mp eq
      have sml := stop.isLt
      change (word (second r)).toNat≤stop.toNat
      simpa [eq,word,second,Nat.mod_eq_of_lt (show start<2^64 by omega)] using g.1
  have actual := (Utf8Callers.readPhysical heap base cap stop q k layout r.isSome v bound exec).2.2.2
  change fromRows layout r stop v = _ at actual
  rw [actual]
  change (if (r.isSome=true ∧ k≤stop-q) ∧ sf_accepts (source xs) q.toNat (q+k).toNat then Utf8Callers.spanReply q (q+k) else 0) = PrefixPhysical.record (stringResult xs pos.toNat stop.toNat mode)
  cases eq : r with
  | none =>
    have h : getPrefix xs pos.toNat stop.toNat mode=none := eq
    simp [stringResult,h,PrefixPhysical.record]
  | some pair =>
    obtain ⟨count,start⟩ := pair
    have h : getPrefix xs pos.toNat stop.toNat mode=some (count,start) := eq
    obtain ⟨high,_,small,_⟩ := (prefixGraph xs pos.toNat stop.toNat count start mode).mp h
    have qNat : q.toNat=start := by
      have lim := stop.isLt
      simp [q,second,eq,word,Nat.mod_eq_of_lt (show start<2^64 by omega)]
    have kNat : k.toNat=count := by simp [k,first,eq,word,Nat.mod_eq_of_lt small]
    have le : q≤stop := by change q.toNat≤stop.toNat;omega
    have diff := BitVec.toNat_sub_of_le le
    have room : k≤stop-q ↔ start+count≤stop.toNat := by
      change k.toNat≤(stop-q).toNat ↔ _; omega
    simp only [Option.isSome_some,true_and,room]
    by_cases fits : start+count≤stop.toNat
    · have limit := stop.isLt
      have total := BitVec.toNat_add_of_lt (x:=q) (y:=k) (by omega)
      have endNat : (q+k).toNat=start+count := by omega
      rw [qNat,endNat]
      simp only [stringResult,h,Option.bind_some, fits,true_and]
      by_cases valid : sf_accepts (source xs) start (start+count : Nat)
      · rw [if_pos valid,if_pos valid]
        change (1 : W) ++ q ++ (q+k) = (1 : W) ++ BitVec.ofNat 64 start ++ BitVec.ofNat 64 (start+count)
        have rightWord : q+k = BitVec.ofNat 64 (start+count) := BitVec.eq_of_toNat_eq (endNat.trans (Nat.mod_eq_of_lt (by omega)).symm)
        have leftWord : q = BitVec.ofNat 64 start := BitVec.eq_of_toNat_eq (qNat.trans (Nat.mod_eq_of_lt (by omega)).symm)
        rw [rightWord,leftWord]
      · rw [if_neg valid,if_neg valid]
        rfl
    · simp [stringResult,h,fits,PrefixPhysical.record]

end
end Norito.Release.PrefixString
