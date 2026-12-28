/- UNCOMPILED. Independent certificate gates for the three inexpensive
   p_min>=5 branches and ten p=3-tail branches. One group can qualify
   without asserting the other group's finite proof search completed. -/
import ZelinskyFiniteCertificateDraft
namespace Zelinsky.NineDraft
open Zelinsky

structure Pmin5Roots : Prop where
  g1 : fastEmpty 1 7 7 35 48=true
  g3 : fastEmpty 3 7 7 35 48=true
  g5 : fastEmpty 5 7 7 35 48=true

structure P3TailRoots : Prop where
  g3q13 : fastEmpty 3 7 13 39 48=true
  g3q17 : fastEmpty 3 7 17 51 64=true
  g3q19 : fastEmpty 3 7 19 57 72=true
  g3q23 : fastEmpty 3 7 23 69 88=true
  g3q29 : fastEmpty 3 7 29 87 112=true
  g3q31 : fastEmpty 3 7 31 93 120=true
  g5q11 : fastEmpty 5 7 11 33 40=true
  g5q17 : fastEmpty 5 7 17 51 64=true
  g5q23 : fastEmpty 5 7 23 69 88=true
  g5q29 : fastEmpty 5 7 29 87 112=true

def P3Triples : List (ℕ×ℕ×ℕ) :=
  [(3,13,3),(3,17,3),(3,19,3),(3,23,3),(3,29,3),(3,31,3),
   (3,11,5),(3,17,5),(3,23,5),(3,29,5)]

theorem P3TailRoots.check (r : P3TailRoots) (q g : ℕ)
    (h : (3,q,g)∈P3Triples) :
    fastEmpty g 7 q (3*q) (2*(3-1)*(q-1))=true := by
  simp only [P3Triples,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq,true_and] at h
  rcases h with h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h
  all_goals first | exact r.g3q13 | exact r.g3q17 | exact r.g3q19 |
    exact r.g3q23 | exact r.g3q29 | exact r.g3q31 | exact r.g5q11 |
    exact r.g5q17 | exact r.g5q23 | exact r.g5q29

theorem join_root_receipts (b : Pmin5Roots) (r : P3TailRoots) : FastClosedRoots := by
  intro t ht
  simp only [ClosedTriples,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst t
  all_goals first | exact b.g1 | exact b.g3 | exact b.g5 |
    exact r.g3q13 | exact r.g3q17 | exact r.g3q19 | exact r.g3q23 |
    exact r.g3q29 | exact r.g3q31 | exact r.g5q11 | exact r.g5q17 |
    exact r.g5q23 | exact r.g5q29

theorem pair_closed_fast (p : Powers 8) (hp : ∀ i,(p i).Prime)
    (inc : StrictMono p) (hg : twiceComplement p<radical p)
    (hB : supportGap p<2*(p 0-1)*(p 1-1))
    (checked : fastEmpty (supportGap p) 7 (p 1) (p 0*p 1) (2*(p 0-1)*(p 1-1))=true) :
    False :=
  fastEmpty_sound (supportGap p) 7 (positive_gap p hg) (p 1) (p 0*p 1)
    (2*(p 0-1)*(p 1-1)) hB checked (suffix7 p) rfl
    (suffix7_ordered p hp inc) (prefix2_gap p hg)

/-- Only three finite certificates are needed for the first subtheorem. -/
theorem pmin_ge5_from_three (p : Powers 8)
    (hp : ∀ i,(p i).Prime) (inc : StrictMono p) (sv : Survives p)
    (hg : twiceComplement p<radical p) (hsmall : 2*supportGap p<p 0+8)
    (h0 : 5≤p 0) (r : Pmin5Roots) : False := by
  obtain ⟨hfirst,hsecond⟩ := first_pair_if_ge5 p hp inc sv h0
  have ho := gap_is_odd p hp inc (by omega) hg
  have hz := positive_gap p hg
  have gaps : supportGap p=1 ∨ supportGap p=3 ∨ supportGap p=5 := by omega
  apply pair_closed_fast p hp inc hg (by rw [hfirst,hsecond]; omega)
  rw [hfirst,hsecond]
  rcases gaps with h|h|h <;> rw [h]
  · exact r.g1
  · exact r.g3
  · exact r.g5

/-- Actual public number-theoretic conclusion, conditional only on the
    three base roots: if n has nine distinct prime factors and 3 is not
    present, the original strict 2R inequality holds. The upstream
    generic even theorem handles 2, so there is no odd-only loophole. -/
theorem original_no_three_if_base_roots (n : ℕ)
    (hn : PrimitiveNonDeficient n) (nine : n.primeFactors.card=9)
    (hn3 : 3∉n.primeFactors) (r : Pmin5Roots) :
    ∃ p∈n.primeFactors, p^(n.factorization p+1)<2*∏ q∈n.primeFactors,q := by
  by_contra bad
  obtain ⟨p,a,hp,inc,pos,eqn,mem,cover,prim,large,odd,hg,small⟩ :=
    original_counterexample_support n hn nine bad
  have ne3 : p 0≠3 := fun h=>hn3 (h ▸ mem 0)
  have h5 : 5≤p 0 := (hp 0).five_le_of_ne_two_of_ne_three odd ne3
  have sv := necessary hp inc.injective prim large
  exact pmin_ge5_from_three p hp inc sv hg small h5 r

/-- Only ten independently finite root proofs are required here.
    The g=5 roots q=7,13,19,31 are excluded by exact gcd, not by search. -/
theorem p3_tail_from_ten (p : Powers 8) (hp : ∀ i,(p i).Prime)
    (inc : StrictMono p) (h0 : p 0=3)
    (hg : twiceComplement p<radical p) (hsmall : 2*supportGap p<p 0+8)
    (h1 : 7≤p 1) (r : P3TailRoots) :
    supportGap p=3 ∧ (p 1=7 ∨ p 1=11) := by
  have hbound:=p3_second_bound p hp inc h0 hg
  obtain h|h:=p3_gaps p hp inc h0 hg hsmall
  · refine ⟨h,?_⟩
    by_contra! bad
    have hprime:=hp 1
    interval_cases e:p 1 <;> first
    | omega
    | (norm_num at hprime; done)
    | (apply pair_closed_fast p hp inc hg (by rw [h0,e,h]; decide)
       rw [h0,e,h]; exact r.check _ _ (by decide); done)
  · exfalso
    have hprefix:=prefix2_gap p hg
    have hd:=prefix_gcd_dvd _ _ _ _ hprefix
    have hprime:=hp 1
    interval_cases e:p 1 <;> first
    | (norm_num at hprime; done)
    | (rw [h0,h] at hd; norm_num [Nat.gcd] at hd; done)
    | (apply pair_closed_fast p hp inc hg (by rw [h0,e,h]; decide)
       rw [h0,e,h]; exact r.check _ _ (by decide); done)

/-- The combined original support theorem requires both proof records;
    no declaration here asserts either record can yet be constructed. -/
theorem original_remaining_from_roots (n : ℕ) (hn : PrimitiveNonDeficient n)
    (nine : n.primeFactors.card=9)
    (bad : ¬ ∃ p∈n.primeFactors,
      p^(n.factorization p+1)<2*∏ q∈n.primeFactors,q)
    (base : Pmin5Roots) (tail : P3TailRoots) :
    ∃ p a : Powers 8, value p a=n ∧ StrictMono p ∧
      (∀ i,p i∈n.primeFactors) ∧ (∀ q∈n.primeFactors,∃ i,p i=q) ∧
      p 0=3 ∧ (p 1=5 ∨ ((p 1=7 ∨ p 1=11) ∧ supportGap p=3)) :=
  original_unresolved_if_checked n hn nine bad
    (checkedClosed_of_fast (join_root_receipts base tail))

#print axioms pmin_ge5_from_three
#print axioms original_no_three_if_base_roots
#print axioms p3_tail_from_ten
#print axioms original_remaining_from_roots
end Zelinsky.NineDraft
