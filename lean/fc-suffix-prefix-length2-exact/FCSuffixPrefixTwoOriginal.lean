/- Uncompiled. Literal Fin n word definitions specialized at n=2 as in
FormalConjectures/Other/SuffixPrefixAvoidance.lean at b6fe7d859... -/
import FCSuffixPrefixTwoAttainment
import Mathlib.Tactic.FinCases

namespace FCSuffixPrefixTwo
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

def wordSuffix (w : Fin 2 → α) (k : Fin 2) : Fin (k+1) → α :=
  fun i => w ⟨2-k-1+i,by omega⟩

def wordPrefix (w : Fin 2 → α) (k : Fin 2) : Fin (k+1) → α :=
  fun i => w ⟨i,by omega⟩

def AvoidWords (A B : Finset (Fin 2 → α)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ k : Fin 2, wordSuffix a k ≠ wordPrefix b k

def wordPair : (Fin 2 → α) ≃ α×α where
  toFun w := (w 0,w 1)
  invFun p i := if i=0 then p.1 else p.2
  left_inv := by
    intro w
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro p
    ext <;> simp

theorem overlap_iff_pair (a b : Fin 2 → α) :
    (∀ k : Fin 2, wordSuffix a k ≠ wordPrefix b k) ↔
      a 1 ≠ b 0 ∧ wordPair a ≠ wordPair b := by
  constructor
  · intro h
    constructor
    · intro e
      apply h 0
      funext i
      fin_cases i
      exact e
    · intro e
      have hab : a=b := wordPair.injective e
      apply h 1
      subst b
      funext i
      fin_cases i <;> rfl
  · rintro ⟨h0,h1⟩ k he
    fin_cases k
    · exact h0 (congrFun he 0)
    · apply h1
      apply Prod.ext
      · exact congrFun he 0
      · exact congrFun he 1

theorem avoid_words_iff_pair (A B : Finset (Fin 2 → α)) :
    AvoidWords A B ↔ Avoid (A.map wordPair.toEmbedding) (B.map wordPair.toEmbedding) := by
  constructor
  · intro h u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact (overlap_iff_pair a b).mp (h a ha b hb)
  · intro h a ha b hb
    exact (overlap_iff_pair a b).mpr
      (h _ (mem_map.mpr ⟨a,ha,rfl⟩) _ (mem_map.mpr ⟨b,hb,rfl⟩))

theorem map_symm_back {β γ : Type*} (e : β ≃ γ) (S : Finset γ) :
    (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
  classical
  ext u
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := mem_map.mp h
    obtain ⟨x,hx,hxw⟩ := mem_map.mp hw
    change e w = u at he
    change e.symm x = w at hxw
    have hxu : x=u := (e.apply_symm_apply x).symm.trans ((congrArg e hxw).trans he)
    exact hxu ▸ hx
  · intro hu
    exact mem_map.mpr ⟨e.symm u,mem_map.mpr ⟨u,hu,rfl⟩,e.apply_symm_apply u⟩

theorem literal_length_two (q a b : ℕ) :
    (∃ A B : Finset (Fin 2 → Fin q), AvoidWords A B ∧ A.card = a ∧ B.card = b) ↔
      ∃ x, Fits q a x ∧ b ≤ capacity q a x := by
  constructor
  · rintro ⟨A,B,h,hA,hB⟩
    have H := (exact_pair_profile (α:=Fin q) (a:=a) (b:=b)).mp
      ⟨A.map wordPair.toEmbedding,B.map wordPair.toEmbedding,
        (avoid_words_iff_pair A B).mp h,by simpa only [card_map] using hA,
        by simpa only [card_map] using hB⟩
    simpa only [Fintype.card_fin] using H
  · intro h
    obtain ⟨A,B,hab,hA,hB⟩ := (exact_pair_profile (α:=Fin q) (a:=a) (b:=b)).mpr
       (by simpa only [Fintype.card_fin] using h)
    let A' := A.map (wordPair (α:=Fin q)).symm.toEmbedding
    let B' := B.map (wordPair (α:=Fin q)).symm.toEmbedding
    refine ⟨A',B',?_ ,by simpa only [A',card_map] using hA,
      by simpa only [B',card_map] using hB⟩
    apply (avoid_words_iff_pair A' B').mpr
    rw [show A'.map wordPair.toEmbedding=A from map_symm_back _ _,
      show B'.map wordPair.toEmbedding=B from map_symm_back _ _]
    exact hab

end FCSuffixPrefixTwo
