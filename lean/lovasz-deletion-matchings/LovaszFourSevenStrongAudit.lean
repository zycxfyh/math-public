import LovaszFourSevenStrong

namespace LovaszMin.FourSevenStrongAudit
open Classical FourSevenStrong FourSmallGeneral
noncomputable section

theorem matching_order_seven_at_most_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4 → Finset V)
    (hn : Fintype.card V = 7) (hZ : ∀ i, (Z i).card ≤ 1)
    (ha : ∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬ ∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ 3 := by
  classical
  let e := (Fintype.equivFin V).trans (finCongr hn)
  let ds : Fin 4 → Option (Fin 7) := fun i =>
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
  have hs := seven_exclusion_strong_labeled (encode e G) ds hag hmg
  change (Finset.univ.filter (fun v=>3≤degree (encode e G) v)).card ≤3 at hs
  let X : Finset V := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  let Y : Finset (Fin 7) :=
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
  change X.card ≤ 3
  rw [hc]
  exact hs

def pad3 (i : Fin 4) : Fin 3 := if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 0
theorem pad3_surj : Function.Surjective pad3 := by decide +kernel

theorem original_positive_padded3 :
    AdmissibleT g7 (LovaszMin.marks∘pad3) ∧
    MinimalT g7 (LovaszMin.marks∘pad3) ∧
    (High g7).card≤3 := by
  obtain ⟨ha,hm,_⟩ := seven_vertex_counterexample
  have ha4 : AdmissibleT g7 (LovaszMin.marks∘pad3) := fun i=>ha (pad3 i)
  have hm4 : MinimalT g7 (LovaszMin.marks∘pad3) := by
    intro u v he
    obtain ⟨i,hi⟩ := hm u v he
    obtain ⟨j,hj⟩ := pad3_surj i
    exact ⟨j,by simpa [Function.comp_def,hj] using hi⟩
  exact ⟨ha4,hm4,seven_exclusion_strong_labeled _ _ ha4 hm4⟩

def complete7 : Graph 7 := ⟨fun u v=>decide (u≠v),by decide +kernel,by decide +kernel⟩
theorem complete7_admissible_repeated :
    AdmissibleT complete7 (fun _ : Fin 4=>some 0) := by
  intro i
  have h : Matching g7 (some 0) m0 := by
    constructor <;> decide +kernel
  refine ⟨m0,h.1,?_⟩
  intro v hv
  obtain ⟨hd,hi,he⟩ := h.2 v hv
  exact ⟨hd,hi,by simpa [complete7] using BasisCatalog.adj_ne he⟩

theorem complete7_not_minimal_repeated :
    ¬MinimalT complete7 (fun _ : Fin 4=>some 0) := by
  intro hm
  have h := seven_exclusion_strong_labeled _ _ complete7_admissible_repeated hm
  have hc : (FourSevenSelection.High complete7).card=7 := by
    have he : FourSevenSelection.High complete7=Finset.univ := by
      ext v
      simp [FourSevenSelection.High]
      revert v
      decide +kernel
    simp [he]
  omega

#check matching_order_seven_at_most_three
#print axioms matching_order_seven_at_most_three
#print axioms original_positive_padded3
#print axioms complete7_not_minimal_repeated
end
end LovaszMin.FourSevenStrongAudit
