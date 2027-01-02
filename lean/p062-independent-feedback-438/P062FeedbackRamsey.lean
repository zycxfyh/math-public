import P062FeedbackColour
import WildRamseyForestIndependent
import WildRamseyOriginalDensity

/-! P062 actual native case 52a3a198e80ba892bee41422.
Exact original finite Ramsey recurrence, using the public ordinary minima. -/
namespace WildRamseyIndependentFeedbackSpec
open Classical
open WildRamseyOrderedBlocks WildRamseySameColour WildRamseyTwoLayer
open WildRamseyForestIndependent WildRamseyApexNeighbour WildRamseyOriginalDensity
noncomputable section
universe u v

def recurrenceN (q s f r : ℕ) : ℕ :=
  (4*q)^s*(f-1)*(r-1)+4*s*q+2

def comparisonC (s f : ℕ) : ℕ := 4^s*(f-1)+4*s+1

variable {X : Type u} [Fintype X] [DecidableEq X]
variable {Y : Type v} [Fintype Y] [DecidableEq Y]

def extend_embedding_goal : Prop :=
  ∀ (G : SimpleGraph Y) (A : SimpleGraph X)
    (S : Finset Y) (P : Finset X), independentOn G S → S.card = P.card →
    Embeds (G.induce {y : Y | y ∉ S})
      (A.induce (common A Finset.univ P : Set X)) → Embeds G A

def ramsey_step_goal : Prop :=
  ∀ (G : SimpleGraph Y) (S : Finset Y) (k r : ℕ),
    S.Nonempty → independentOn G S →
    (G.induce {y : Y | y ∉ S}).IsAcyclic →
    2 ≤ Fintype.card {y : Y // y ∉ S} →
    0 < k → 2 ≤ r → RamseyAt G k r →
    RamseyAt G (k+1) (recurrenceN (k+1) S.card
      (Fintype.card {y : Y // y ∉ S}) r)

def ordinary_recurrence_goal : Prop :=
  ∀ (G : SimpleGraph Y) (S : Finset Y),
    S.Nonempty → independentOn G S →
    (G.induce {y : Y | y ∉ S}).IsAcyclic →
    2 ≤ Fintype.card {y : Y // y ∉ S} → Nonbipartite G →
    ∀ n, R G (n+1) ≤ recurrenceN (n+2) S.card
      (Fintype.card {y : Y // y ∉ S}) (R G n)

theorem extend_embedding : extend_embedding_goal (X := X) (Y := Y) := by
  classical
  intro G A S P hS hcard hemb
  obtain ⟨g,hgi,hga⟩ := hemb
  have heq : Fintype.card {y : Y // y ∈ S} = Fintype.card {x : X // x ∈ P} := by
    simpa only [Fintype.card_coe] using hcard
  let e := Fintype.equivOfCardEq heq
  let f (y : Y) : X := if hy : y ∈ S then (e ⟨y,hy⟩).val else (g ⟨y,hy⟩).val
  have hin (y : Y) (hy : y ∈ S) : f y = (e ⟨y,hy⟩).val := by simp [f,hy]
  have hout (y : Y) (hy : y ∉ S) : f y = (g ⟨y,hy⟩).val := by simp [f,hy]
  have hP (y : Y) (hy : y ∈ S) : f y ∈ P := by
    rw [hin y hy]
    exact (e ⟨y,hy⟩).property
  have hCommon (y : Y) (hy : y ∉ S) : f y ∈ common A Finset.univ P := by
    rw [hout y hy]
    exact (g ⟨y,hy⟩).property
  have hCross (x y : Y) (hx : x ∈ S) (hy : y ∉ S) : A.Adj (f x) (f y) := by
    have hh := hCommon y hy
    simp only [common, Finset.mem_filter] at hh
    exact hh.2 (f x) (hP x hx)
  have hdis := common_disjoint (X := X) A Finset.univ P
  refine ⟨f,?_,?_⟩
  · intro x y h
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · have he : e ⟨x,hx⟩ = e ⟨y,hy⟩ :=
          Subtype.ext (by simpa only [hin x hx, hin y hy] using h)
        exact congrArg Subtype.val (e.injective he)
      · have hbad := (Finset.disjoint_left.mp hdis) (hP x hx)
          (h.symm ▸ hCommon y hy)
        exact False.elim hbad
    · by_cases hy : y ∈ S
      · have hbad := (Finset.disjoint_left.mp hdis) (hP y hy)
          (h ▸ hCommon x hx)
        exact False.elim hbad
      · have he : g ⟨x,hx⟩ = g ⟨y,hy⟩ :=
          Subtype.ext (by simpa only [hout x hx,hout y hy] using h)
        exact congrArg Subtype.val (hgi he)
  · intro x y h
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · exact False.elim (hS x hx y hy h)
      · exact hCross x y hx hy
    · by_cases hy : y ∈ S
      · exact (hCross y x hy hx).symm
      · rw [hout x hx,hout y hy]
        exact hga ⟨x,hx⟩ ⟨y,hy⟩ h

theorem ramsey_step : ramsey_step_goal (Y := Y) := by
  classical
  intro G S k r hSne hSind ha hf hk hr hR
  let s := S.card
  let f := Fintype.card {y : Y // y ∉ S}
  let d := f-1
  let q := k+1
  let N := recurrenceN q s f r
  change RamseyAt G q N
  intro c hc
  by_contra hbad
  push_neg at hbad
  have hs : 0 < s := Finset.card_pos.mpr hSne
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hN : 4*s*q+2 ≤ N := by simp [N,recurrenceN]
  obtain ⟨i,P,hP,hcommon⟩ := dense_colour_common q N s c hc hq hs hN
  let A := colourGraph c hc i
  let U := common A Finset.univ P
  change N ≤ (4*q)^s*U.card at hcommon
  have hlarge : d*(r-1) < U.card := by
    by_contra h
    have hcap := Nat.mul_le_mul_left ((4*q)^s) (show U.card ≤ d*(r-1) by omega)
    have hn := hcommon.trans hcap
    have hNform : N = (4*q)^s*(d*(r-1))+4*s*q+2 := by
      simp [N,recurrenceN,d,Nat.mul_assoc]
    rw [hNform] at hn
    omega
  have hfree : ¬ Embeds (G.induce {y : Y | y ∉ S}) (A.induce (U : Set (Fin N))) := by
    intro he
    exact hbad i (extend_embedding (X := Fin N) (Y := Y) G A S P hSind hP.symm he)
  obtain ⟨T,_,hT,hInd⟩ := forest_free_independent
    (G.induce {y : Y | y ∉ S}) (A.induce (U : Set (Fin N))) ha hf hfree Finset.univ
  have hsize : U.card ≤ d*T.card := by
    rw [Finset.card_univ] at hT
    have hcardU : Fintype.card (U : Set (Fin N)) = U.card :=
      Fintype.card_of_finset' U (fun _ => Iff.rfl)
    have hcardF : Fintype.card ({y : Y | y ∉ S} : Set Y) = f := by
      dsimp only [f]
      exact Fintype.card_congr (Equiv.refl _)
    rw [hcardU, hcardF] at hT
    exact hT
  have hrT : r ≤ T.card := by
    by_contra h
    have hcap := Nat.mul_le_mul_left d (show T.card ≤ r-1 by omega)
    have hcontra := hsize.trans hcap
    omega
  obtain ⟨J,hJT,hJcard⟩ : ∃ J⊆T,J.card=r := Finset.exists_subset_card_eq hrT
  have heq : Fintype.card (Fin r) = Fintype.card {x : (U : Set (Fin N)) // x∈J} := by
    simp [hJcard]
  let e := Fintype.equivOfCardEq heq
  let map (x : Fin r) : Fin N := (e x).val.val
  have hmap : Function.Injective map := fun x y h => e.injective (Subtype.ext (Subtype.ext h))
  have hav (x y : Fin r) (hne : x ≠ y) : c (map x) (map y) ≠ i := by
    intro h
    have hx := hJT (e x).property
    have hy := hJT (e y).property
    apply hInd (e x).val hx (e y).val hy
    exact ⟨fun he => hne (hmap he),h⟩
  obtain ⟨j,hj⟩ := independent_drop_colour G k r hk hR c hc i map hmap hav
  exact hbad j hj

theorem ordinary_recurrence : ordinary_recurrence_goal (Y := Y) := by
  intro G S hSne hSind ha hf hn n
  exact (R_least G (n+1)).2
    (ramsey_step G S (n+1) (R G n) hSne hSind ha hf
      (by omega) (R_ge_two G hn n) (R_least G n).1)

#print axioms extend_embedding
#print axioms ramsey_step
#print axioms ordinary_recurrence
end
end WildRamseyIndependentFeedbackSpec
