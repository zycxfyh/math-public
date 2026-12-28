import LovaszFourNineCNF

/- Original Mathlib theorem + optional complete certificate splitting.
The conclusion is conditional on UNSAT of the EXACT native n9 CNF.
This file does not provide such a certificate. -/
namespace LovaszMin.FourNineQualification
open FourNineReduction FourNineCNF
open Std.Sat Std.Tactic.BVDecide
open Classical
noncomputable section

theorem labeled9_of_unsat (h : cnf.Unsat) (g : Graph 9)
    (ds : Fin 4→Option W9) (ha : AdmissibleT g ds) (hm : MinimalT g ds) :
    (High9 g).card≤4 := by
  by_contra hbad
  obtain ⟨a,ha'⟩ := original_bad9_to_SAT g ds ha hm (by omega)
  rw [h a] at ha'
  contradiction

theorem labeled10_of_nine (h9 : ∀ g : Graph 9,∀ ds : Fin 4→Option W9,
    AdmissibleT g ds→MinimalT g ds→(High9 g).card≤4) (n : Nat) (g : Graph n)
    (ds : Fin 4→Option (Fin n)) (hn : n≤10)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) :
    (Finset.univ.filter (fun v=>3≤degree g v)).card≤4 := by
  by_cases hs : n≤8
  · exact FourSevenQualification.four_at_most_eight n g ds hs ha hm
  · have he : n=9 ∨ n=10 := by omega
    rcases he with rfl|rfl
    · exact h9 g ds ha hm
    · have hl (v : Fin 10) : degree g v≤1 :=
        FourSmall.even_order_degree_le_one g ds (by decide) ha hm v
      have hzero : (Finset.univ.filter (fun v=>3≤degree g v))=∅ := by
        ext v
        have hnv : ¬3≤degree g v := by have hh := hl v;omega
        simp [hnv]
      simp [hzero]

/-- Complete binary cube splitting with native unit clauses. Both
branches must be checked independently against the exact derived
CNFs. A timeout in either branch is never accepted as UNSAT. -/
def branch (F : CNF Nat) (v : Nat) (b : Bool) : CNF Nat :=
  F.add (CNF.Clause.ofLiterals [(v,b)])

theorem unsat_of_both_branches (F : CNF Nat) (v : Nat)
    (h0 : (branch F v false).Unsat) (h1 : (branch F v true).Unsat) : F.Unsat := by
  rw [CNF.unsat_iff_not_sat] at h0 h1 ⊢
  intro a ha
  cases hv : a v
  · apply h0 a
    apply CNF.sat_add.mpr
    exact ⟨by simp [CNF.Clause.sat_def,CNF.Clause.eval,hv],ha⟩
  · apply h1 a
    apply CNF.sat_add.mpr
    exact ⟨by simp [CNF.Clause.sat_def,CNF.Clause.eval,hv],ha⟩

theorem split_checked (F : CNF Nat) (v : Nat) (c0 c1 : Array LRAT.IntAction)
    (h0 : LRAT.check c0 (branch F v false))
    (h1 : LRAT.check c1 (branch F v true)) : F.Unsat :=
  unsat_of_both_branches F v (LRAT.check_sound c0 _ h0) (LRAT.check_sound c1 _ h1)


theorem original_t4_excludes_through_ten_of_nine
    (h9 : ∀ g : Graph 9,∀ ds : Fin 4→Option W9,
      AdmissibleT g ds→MinimalT g ds→(High9 g).card≤4) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4 → Finset V)
    (hn : Fintype.card V ≤ 10) (hZ : ∀ i, (Z i).card ≤ 1)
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
  have hs := labeled10_of_nine h9 (Fintype.card V) (encode e G) ds hn hag hmg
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


theorem original_t4_excludes_through_ten_by_lrat
    (cert : Array LRAT.IntAction) (checked : LRAT.check cert cnf)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (Z : Fin 4→Finset V)
    (hn : Fintype.card V≤10) (hZ : ∀ i,(Z i).card≤1)
    (ha : ∀ i,∃ M : G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
       M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v=>3≤G.degree v)).card≤4 :=
  original_t4_excludes_through_ten_of_nine
    (labeled9_of_unsat (LRAT.check_sound cert _ checked)) G Z hn hZ ha hm

#print axioms labeled9_of_unsat
#print axioms unsat_of_both_branches
#print axioms split_checked
#print axioms original_t4_excludes_through_ten_of_nine
#print axioms original_t4_excludes_through_ten_by_lrat
end
end LovaszMin.FourNineQualification