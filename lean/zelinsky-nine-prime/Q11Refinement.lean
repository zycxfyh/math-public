/- NEW, UNCOMPILED. Partial verified-prefix closure with the existing exact
   cutoff and empty-tail checker. This theorem keeps the three unresolved
   cases, and is a necessary support reduction rather than full exclusion. -/
import Q11PartialCertificates
import TailResult
namespace Zelinsky.NineDraft
open Zelinsky Finset

/-- Certify only disallowed children. Unlike complete branch emptiness,
this rule preserves a supplied finite residual set with no promise about it. -/
theorem head_mem_of_partial_closed (g r last P B q : ℕ) (qs allowed : List ℕ)
    (hg : 0<g) (hgB : g<B) (hlen : qs.length=r)
    (ht : PrimeTail last (q::qs)) (hgap : Gap P B g (q::qs))
    (checked : ∀ x∈fastCandidates g last P B (r+1), x∉allowed →
        fastEmpty g r x (P*x) (B*(x-1))=true) : q∈allowed := by
  have hm := fastCandidate_complete g last P B q qs hg hgB ht hgap
  rw [hlen] at hm
  by_contra hn
  have hB' : g<B*(q-1) := by
    have hq2 := ht.2.1.two_le
    have hb := Nat.mul_le_mul_left B (show 1≤q-1 by omega)
    exact hgB.trans_le (by simpa only [Nat.mul_one] using hb)
  exact fastEmpty_sound g r hg q (P*q) (B*(q-1)) hB'
    (checked q hm hn) qs hlen ht.2.2 ((gap_cons P B g q qs).mp hgap)

private theorem q11_third_partial :
    ∀ x∈fastCandidates 3 11 33 40 7, x∉([13,17] : List ℕ) →
        fastEmpty 3 6 x (33*x) (40*(x-1))=true := by
  intro x hx hnot
  rw [q11_third_candidates] at hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with h|h|h|h|h|h
  all_goals subst x
  all_goals first
    | exact False.elim (hnot (by decide))
    | exact q11_19 | exact q11_29 | exact q11_31 | exact q11_37

private theorem q11_13_fourth_partial :
    ∀ x∈fastCandidates 3 13 429 480 6, x∉([17,19] : List ℕ) →
        fastEmpty 3 5 x (429*x) (480*(x-1))=true := by
  intro x hx hnot
  rw [q11_13_fourth_candidates] at hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h
  all_goals subst x
  all_goals first
    | exact False.elim (hnot (by decide))
    | exact q11_13_29 | exact q11_13_31 | exact q11_13_37
    | exact q11_13_41 | exact q11_13_43 | exact q11_13_47

private theorem q11_17_fourth_partial :
    ∀ x∈fastCandidates 3 17 561 640 6, x∉([19] : List ℕ) →
        fastEmpty 3 5 x (561*x) (640*(x-1))=true := by
  intro x hx hnot
  rw [q11_17_fourth_candidates] at hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with h|h|h|h|h|h|h
  all_goals subst x
  all_goals first
    | exact False.elim (hnot (by decide))
    | exact q11_17_29 | exact q11_17_31 | exact q11_17_37
    | exact q11_17_41 | exact q11_17_43 | exact q11_17_47

/-- Actual gap-three nine-prime support, not an approximation to abundancy.
The three remaining quadruples are necessary; not claimed realizable. -/
theorem p3q11_prefix_refinement (p : Powers 8) (hp : ∀ i,(p i).Prime)
    (inc : StrictMono p) (h0 : p 0=3) (h1 : p 1=11)
    (hg : twiceComplement p<radical p) (h3 : supportGap p=3) :
    (p 2=13 ∧ (p 3=17 ∨ p 3=19)) ∨ (p 2=17 ∧ p 3=19) := by
  let tail : List ℕ := [p 4,p 5,p 6,p 7,p 8]
  have ht : PrimeTail 11 (p 2::p 3::tail) := by
    simpa only [suffix7,h1,tail] using suffix7_ordered p hp inc
  have hgap : Gap 33 40 3 (p 2::p 3::tail) := by
    simpa [suffix7,h0,h1,h3,tail] using prefix2_gap p hg
  have hm := head_mem_of_partial_closed 3 6 11 33 40 (p 2) (p 3::tail)
    [13,17] (by decide) (by decide) (by simp [tail]) ht hgap q11_third_partial
  have hq : p 2=13 ∨ p 2=17 := by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using hm
  have hh := (gap_cons 33 40 3 (p 2) (p 3::tail)).mp hgap
  rcases hq with h13|h17
  · have ht13 : PrimeTail 13 (p 3::tail) := by simpa only [h13] using ht.2.2
    have hg13 : Gap 429 480 3 (p 3::tail) := by simpa [h13] using hh
    have hv := head_mem_of_partial_closed 3 5 13 429 480 (p 3) tail
      [17,19] (by decide) (by decide) (by simp [tail]) ht13 hg13 q11_13_fourth_partial
    exact Or.inl ⟨h13,by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using hv⟩
  · have ht17 : PrimeTail 17 (p 3::tail) := by simpa only [h17] using ht.2.2
    have hg17 : Gap 561 640 3 (p 3::tail) := by simpa [h17] using hh
    have hv := head_mem_of_partial_closed 3 5 17 561 640 (p 3) tail
      [19] (by decide) (by decide) (by simp [tail]) ht17 hg17 q11_17_fourth_partial
    exact Or.inr ⟨h17,by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using hv⟩

/-- Direct original primitive non-deficient number bridge. The first-pair
(3,5) case and gap-three (3,7) case are retained unchanged. -/
theorem nine_prime_remaining_refined (n : ℕ) (hn : PrimitiveNonDeficient n)
    (nine : n.primeFactors.card=9)
    (bad : ¬ ∃ p∈n.primeFactors,
      p^(n.factorization p+1)<2*∏ q∈n.primeFactors,q) :
    ∃ p a : Powers 8, value p a=n ∧ StrictMono p ∧
      (∀ i,p i∈n.primeFactors) ∧ (∀ q∈n.primeFactors,∃ i,p i=q) ∧
      p 0=3 ∧ (p 1=5 ∨
        (p 1=7 ∧ supportGap p=3) ∨
        (p 1=11 ∧ supportGap p=3 ∧
          ((p 2=13 ∧ (p 3=17 ∨ p 3=19)) ∨ (p 2=17 ∧ p 3=19)))) := by
  obtain ⟨p,a,he,inc,mem,cover,h0,hprev⟩ := nine_prime_remaining n hn nine bad
  have hp (i : Fin 9) : (p i).Prime := Nat.prime_of_mem_primeFactors (mem i)
  refine ⟨p,a,he,inc,mem,cover,h0,?_⟩
  rcases hprev with h5|⟨h7|h11,hg⟩
  · exact Or.inl h5
  · exact Or.inr (Or.inl ⟨h7,hg⟩)
  · have hpos : twiceComplement p<radical p := by unfold supportGap at hg; omega
    exact Or.inr (Or.inr ⟨h11,hg,p3q11_prefix_refinement p hp inc h0 h11 hpos hg⟩)

#print axioms head_mem_of_partial_closed
#print axioms p3q11_prefix_refinement
#print axioms nine_prime_remaining_refined
end Zelinsky.NineDraft
