import LovaszFourSevenFinal
import LovaszFourSmallAudit

/- Native Mathlib consumer for the original Lovasz–Plummer r=1,t=4
edge-minimal degree conjecture.  Seven is fully covered by the
structural proof, eight follows from the independently qualified
even-order parity theorem. The thirteen-vertex existence is reused
as a distinct theorem. Orders nine and eleven are not settled here. -/
namespace LovaszMin.FourSevenQualification
open Classical
noncomputable section

theorem four_at_most_eight (n : Nat) (g : Graph n) (ds : Fin 4→Option (Fin n))
    (hn : n≤8) (ha : AdmissibleT g ds) (hm : MinimalT g ds) :
    (Finset.univ.filter (fun v=>3≤degree g v)).card≤4 := by
  by_cases h : n≤7
  · exact FourSevenFinal.four_at_most_seven n g ds h ha hm
  · have he : n=8 := by omega
    subst n
    have hl (v : Fin 8) : degree g v≤1 :=
      FourSmall.even_order_degree_le_one g ds (by decide) ha hm v
    have hzero : (Finset.univ.filter (fun v=>3≤degree g v))=∅ := by
      ext v
      have hnv : ¬3≤degree g v := by have hh := hl v; omega
      simp [hnv]
    simp [hzero]

theorem original_t4_excludes_through_eight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4 → Finset V)
    (hn : Fintype.card V ≤ 8) (hZ : ∀ i, (Z i).card ≤ 1)
    (ha : ∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬ ∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ 4 := by
  classical
  let e := Fintype.equivFin V
  let ds : Fin 4 → Option (Fin (Fintype.card V)) := fun i =>
    Classical.choose (smallDeletion e (Z i) (hZ i))
  have hd : ∀ i v, v ∈ Z i ↔ ds i = some (e v) :=
    fun i => Classical.choose_spec (smallDeletion e (Z i) (hZ i))
  have hag : AdmissibleT (encode e G) ds := by
    intro i
    exact (pairing_transport e G (Z i) (ds i) (hd i)).mp
      ((nativePerfect_iff_subgraphMatching G (Z i)).mpr (ha i))
  have hmg : MinimalT (encode e G) ds := by
    intro u v he
    obtain ⟨i,hi⟩ := hm (e.symm u) (e.symm v) ((encode_adj e G u v).mp he)
    refine ⟨i,?_⟩
    intro hp
    apply hi
    apply (nativePerfect_iff_subgraphMatching _ _).mp
    apply (pairing_transport e (nativeRemove G (e.symm u) (e.symm v))
      (Z i) (ds i) (hd i)).mpr
    simpa [encode_remove] using hp
  have hs := four_at_most_eight (Fintype.card V) (encode e G) ds hn hag hmg
  let X : Finset V := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  let Y : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter (fun w => 3 ≤ degree (encode e G) w)
  have hdegree (v : V) : degree (encode e G) (e v) = G.degree v := by
    simpa [nativeDegree_eq_mathlib] using degree_transport e G v
  have hmap : X.map e.toEmbedding = Y := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hw
      have hv' : 3 ≤ G.degree v := (Finset.mem_filter.mp hv).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have he' : e v = w := he
      change 3 ≤ degree (encode e G) w
      rw [← he',hdegree v]
      exact hv'
    · intro hw
      have hw' : 3 ≤ degree (encode e G) w := (Finset.mem_filter.mp hw).2
      have hv' : 3 ≤ G.degree (e.symm w) := by
        have hh := hdegree (e.symm w)
        rw [e.apply_symm_apply] at hh
        rw [← hh]
        exact hw'
      exact Finset.mem_map.mpr ⟨e.symm w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩,e.apply_symm_apply w⟩
  have hc : X.card = Y.card := by
    have hh := congrArg Finset.card hmap
    simpa only [Finset.card_map] using hh
  change X.card ≤ 4
  rw [hc]
  exact hs


theorem original_t4_excludes_through_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4 → Finset V)
    (hn : Fintype.card V ≤ 7) (hZ : ∀ i, (Z i).card ≤ 1)
    (ha : ∀ i, ∃ M : G.Subgraph,
      M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬ ∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ 4 :=
  original_t4_excludes_through_eight G Z (by omega) hZ ha hm

#check FourQualification.original_t4_exists_thirteen
#print axioms FourQualification.original_t4_exists_thirteen
#print axioms four_at_most_eight
#print axioms original_t4_excludes_through_seven
#print axioms original_t4_excludes_through_eight
end
end LovaszMin.FourSevenQualification
