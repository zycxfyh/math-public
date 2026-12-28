/- UNCOMPILED exact branch interfaces.
   Empty search is an explicit proof obligation for 13 completed historical
   branches. The three unresolved prefixes are NOT excluded here. -/
import ZelinskyPrimitiveBridgeDraft
namespace Zelinsky.NineDraft
open Finset

/-- Every integer strictly between a and b is composite (small gap proof). -/
theorem prime_after (q a b : ℕ) (hp : q.Prime) (ha : a<q)
    (hn : ∀ t : Fin (b-a-1), ¬ (a+1+t.val).Prime) : b≤q := by
  by_contra! hb
  let t : Fin (b-a-1) := ⟨q-(a+1),by omega⟩
  have he : a+1+t.val=q := by dsimp [t]; omega
  exact hn t (by rw [he]; exact hp)

/-- Lower sequence after the second prime is at least 11. -/
theorem lower_after11 (p : Powers 8) (hp : ∀ i,(p i).Prime)
    (inc : StrictMono p) (h1 : 11≤p 1) :
    ∀ i : Fin 9, i≠0 → (![5,11,13,17,19,23,29,31,37] : Powers 8) i ≤ p i := by
  have h2 : 13≤p 2 := prime_after _ 11 13 (hp 2)
    (h1.trans_lt (inc (by decide))) (by decide)
  have h3 : 17≤p 3 := prime_after _ 13 17 (hp 3)
    (h2.trans_lt (inc (by decide))) (by decide)
  have h4 : 19≤p 4 := prime_after _ 17 19 (hp 4)
    (h3.trans_lt (inc (by decide))) (by decide)
  have h5 : 23≤p 5 := prime_after _ 19 23 (hp 5)
    (h4.trans_lt (inc (by decide))) (by decide)
  have h6 : 29≤p 6 := prime_after _ 23 29 (hp 6)
    (h5.trans_lt (inc (by decide))) (by decide)
  have h7 : 31≤p 7 := prime_after _ 29 31 (hp 7)
    (h6.trans_lt (inc (by decide))) (by decide)
  have h8 : 37≤p 8 := prime_after _ 31 37 (hp 8)
    (h7.trans_lt (inc (by decide))) (by decide)
  intro i hi
  fin_cases i <;> simp_all

theorem first_pair_if_ge5 (p : Powers 8) (hp : ∀ i,(p i).Prime)
    (inc : StrictMono p) (sv : Survives p) (h0 : 5≤p 0) :
    p 0=5 ∧ p 1=7 := by
  have hn : ¬7≤p 0 := by
    intro h
    have h1 : 11≤p 1 := prime_after _ 7 11 (hp 1)
      (h.trans_lt (inc (by decide))) (by decide)
    let l : Powers 8 := ![7,11,13,17,19,23,29,31,37]
    have lo : ∀ i,2≤l i ∧ l i≤p i := by
      intro i
      constructor
      · fin_cases i <;> decide
      · by_cases hi:i=0
        · subst i; exact h
        · have hh:=lower_after11 p hp inc h1 i hi
          fin_cases i <;> simp_all [l]
    have cut:=sv.cutoff l lo
    norm_num [l,Fin.prod_univ_succ] at cut
  have hp0 : p 0=5 := by
    have hlt : p 0<7 := by omega
    interval_cases e : p 0
    · rfl
    · exact False.elim ((by decide : ¬Nat.Prime 6) (e ▸ hp 0))
  have h1 : 7≤p 1 := prime_after _ 5 7 (hp 1)
    (by simpa [hp0] using inc (show (0:Fin 9)<1 by decide)) (by decide)
  have hp1 : p 1=7 := by
    by_contra he
    have h11 : 11≤p 1 := prime_after _ 7 11 (hp 1) (by omega) (by decide)
    let l : Powers 8 := ![5,11,13,17,19,23,29,31,37]
    have lo : ∀ i,2≤l i ∧ l i≤p i := by
      intro i
      constructor
      · fin_cases i <;> decide
      · by_cases hi:i=0
        · subst i; simp [l,hp0]
        · exact lower_after11 p hp inc h11 i hi
    have cut:=sv.cutoff l lo
    norm_num [l,Fin.prod_univ_succ] at cut
  exact ⟨hp0,hp1⟩

theorem gap_is_odd (p : Powers 8) (hp : ∀ i,(p i).Prime)
    (inc : StrictMono p) (h0 : p 0≠2)
    (hg : twiceComplement p<radical p) :
    supportGap p%2=1 := by
  have hodd (i : Fin 9) : p i%2=1 := by
    apply (hp i).eq_two_or_odd.resolve_left
    intro e
    have hge : p 0≤p i := inc.monotone (Fin.zero_le _)
    have h2 := (hp 0).two_le
    omega
  have hR : radical p%2=1 := by
    simp [radical,Fin.prod_univ_succ,Nat.mul_mod,hodd]
  have hB : twiceComplement p%2=0 := by simp [twiceComplement,Nat.mul_mod]
  have he : radical p=twiceComplement p+supportGap p := by
    unfold supportGap; omega
  rw [he,Nat.add_mod,hB] at hR
  simpa using hR

theorem positive_gap (p : Powers 8) (h : twiceComplement p<radical p) :
    0<supportGap p := by unfold supportGap; omega

/-- Exactly the 13 computationally closed branches, expressed as kernel
    proof obligations; counts or a JS exit code cannot inhabit this type. -/
def ClosedTriples : List (ℕ × ℕ × ℕ) :=
  [(5,7,1),(5,7,3),(5,7,5),
   (3,13,3),(3,17,3),(3,19,3),(3,23,3),(3,29,3),(3,31,3),
   (3,11,5),(3,17,5),(3,23,5),(3,29,5)]

def CheckedClosed : Prop :=
  ∀ t ∈ ClosedTriples,
    supportSearch t.2.2 7 t.2.1 (t.1*t.2.1) (2*(t.1-1)*(t.2.1-1))=[]

theorem pair_closed (p : Powers 8) (hp : ∀ i,(p i).Prime)
    (inc : StrictMono p) (hg : twiceComplement p<radical p)
    (hB : supportGap p<2*(p 0-1)*(p 1-1))
    (checked : CheckedClosed)
    (hm : (p 0,p 1,supportGap p)∈ClosedTriples) : False := by
  have h := checked _ hm
  exact empty_search_excludes (supportGap p) 7 (p 1) (p 0*p 1)
    (2*(p 0-1)*(p 1-1)) (positive_gap p hg) hB h
    ⟨suffix7 p,rfl,suffix7_ordered p hp inc,prefix2_gap p hg⟩

/-- p_min≥5 reduces to only the prefix (5,7) at one of three gaps. -/
theorem pmin_ge5_excluded_if_checked (p : Powers 8)
    (hp : ∀ i,(p i).Prime) (inc : StrictMono p) (sv : Survives p)
    (hg : twiceComplement p<radical p) (hsmall : 2*supportGap p<p 0+8)
    (h0 : 5≤p 0) (checked : CheckedClosed) : False := by
  obtain ⟨hfirst,hsecond⟩ := first_pair_if_ge5 p hp inc sv h0
  have ho := gap_is_odd p hp inc (by omega) hg
  have hz := positive_gap p hg
  have hgaps : supportGap p=1 ∨ supportGap p=3 ∨ supportGap p=5 := by omega
  apply pair_closed p hp inc hg (by rw [hfirst,hsecond]; omega) checked
  rcases hgaps with h|h|h <;> simp [ClosedTriples,hfirst,hsecond,h]

/-- All factors after 3 have residues 1 or 2, hence their complements
    have residues 0 or 1. This proves the g=1 impossibility. -/
theorem tail_complement_mod3 (qs : List ℕ) (last : ℕ)
    (hl : 3≤last) (ht : PrimeTail last qs) :
    complementProd qs%3=0 ∨ complementProd qs%3=1 := by
  induction qs generalizing last with
  | nil => simp [complementProd]
  | cons q qs ih =>
    have hq : 3<q := hl.trans_lt ht.1
    have hnot : q%3≠0 := by
      intro h
      have hdiv : 3∣q := Nat.dvd_of_mod_eq_zero h
      have he := (ht.2.1.dvd_iff_eq (by decide : 3≠1)).mp hdiv
      omega
    have hqmod : (q-1)%3=0 ∨ (q-1)%3=1 := by omega
    have htail := ih q hq.le ht.2.2
    change ((q-1)*complementProd qs)%3=0 ∨ ((q-1)*complementProd qs)%3=1
    rw [Nat.mul_mod]
    rcases hqmod with h|h <;> rcases htail with h'|h' <;> simp [h,h']

theorem p3_gaps (p : Powers 8) (hp : ∀ i,(p i).Prime) (inc : StrictMono p)
    (h0 : p 0=3) (hg : twiceComplement p<radical p)
    (hsmall : 2*supportGap p<p 0+8) :
    supportGap p=3 ∨ supportGap p=5 := by
  have ho:=gap_is_odd p hp inc (by omega) hg
  have hz:=positive_gap p hg
  have hgap:=prefix1_gap p hg
  rw [h0] at hgap
  have htail:=suffix8_ordered p hp inc
  rw [h0] at htail
  have hmod:=tail_complement_mod3 (suffix8 p) 3 (by decide) htail
  have hgaps : supportGap p=1 ∨ supportGap p=3 ∨ supportGap p=5 := by omega
  rcases hgaps with h|h|h
  · exfalso
    unfold Gap at hgap
    norm_num at hgap
    omega
  · exact Or.inl h
  · exact Or.inr h

theorem p3_second_bound (p : Powers 8) (hp : ∀ i,(p i).Prime)
    (inc : StrictMono p) (h0 : p 0=3)
    (hg : twiceComplement p<radical p) : p 1<32 := by
  have hgap:=prefix1_gap p hg
  rw [h0] at hgap
  have htail:=suffix8_ordered p hp inc
  have hq : ∀ q∈suffix8 p,p 1≤q := by
    intro q hm
    simp only [suffix8,List.mem_cons] at hm
    rcases hm with h|h
    · omega
    · exact (primeTail_all_gt _ _ (suffix7_ordered p hp inc) q h).le
  have h:=abundance_cutoff 3 4 (supportGap p) (p 1) (suffix8 p)
    (by decide) (positive_gap p hg) (hp 1).two_le hq hgap
  simpa [suffix8,suffix7] using h

/-- Remaining p=3,q≥7 supports must be exactly the unresolved g=3,
    q=7 or 11, conditional on the 13 independently checked empty trees. -/
theorem p3_tail_restriction_if_checked (p : Powers 8)
    (hp : ∀ i,(p i).Prime) (inc : StrictMono p)
    (h0 : p 0=3) (hg : twiceComplement p<radical p)
    (hsmall : 2*supportGap p<p 0+8) (h1 : 7≤p 1)
    (checked : CheckedClosed) :
    supportGap p=3 ∧ (p 1=7 ∨ p 1=11) := by
  have hbound:=p3_second_bound p hp inc h0 hg
  obtain h|h:=p3_gaps p hp inc h0 hg hsmall
  · refine ⟨h,?_⟩
    by_contra! bad
    have hprime:=hp 1
    interval_cases e:p 1 <;> first
    | omega
    | (norm_num at hprime; done)
    | exact pair_closed p hp inc hg (by rw [h0,e,h]; decide) checked
        (by simp [ClosedTriples,h0,e,h])
  · exfalso
    have hprefix:=prefix2_gap p hg
    have hd:=prefix_gcd_dvd _ _ _ _ hprefix
    have hprime:=hp 1
    interval_cases e:p 1 <;> first
    | (norm_num at hprime; done)
    | (rw [h0,h] at hd; norm_num [Nat.gcd] at hd; done)
    | exact pair_closed p hp inc hg (by rw [h0,e,h]; decide) checked
        (by simp [ClosedTriples,h0,e,h])

/-- Final statement about actual prime-factor supports, not just generated
    prime tuples. This is conditional only on the explicit 13 kernel emptiness
    certificates: their validity remains to be verified in a real Lean run. -/
theorem original_unresolved_if_checked (n : ℕ) (hn : PrimitiveNonDeficient n)
    (nine : n.primeFactors.card=9)
    (bad : ¬ ∃ p ∈ n.primeFactors,
      p^(n.factorization p+1)<2*∏ q ∈ n.primeFactors,q)
    (checked : CheckedClosed) :
    ∃ p a : Powers 8, value p a=n ∧ StrictMono p ∧
      (∀ i,p i∈n.primeFactors) ∧ (∀ q∈n.primeFactors,∃ i,p i=q) ∧
      p 0=3 ∧ (p 1=5 ∨ ((p 1=7 ∨ p 1=11) ∧ supportGap p=3)) := by
  obtain ⟨p,a,hp,inc,pos,eqn,mem,cover,prim,large,odd,hg,small⟩ :=
    original_counterexample_support n hn nine bad
  have sv := necessary hp inc.injective prim large
  have first : p 0=3 := by
    by_contra ne
    exact pmin_ge5_excluded_if_checked p hp inc sv hg small
      ((hp 0).five_le_of_ne_two_of_ne_three odd ne) checked
  refine ⟨p,a,eqn,inc,mem,cover,first,?_⟩
  by_cases second:p 1=5
  · exact Or.inl second
  · have h5 : 5≤p 1 := prime_after _ 3 5 (hp 1)
      (by simpa [first] using inc (show (0:Fin 9)<1 by decide)) (by decide)
    have h7 : 7≤p 1 := prime_after _ 5 7 (hp 1) (by omega) (by decide)
    obtain ⟨hgap,hsecond⟩ := p3_tail_restriction_if_checked p hp inc first hg small h7 checked
    exact Or.inr ⟨hsecond,hgap⟩

#print axioms original_unresolved_if_checked
#print axioms first_pair_if_ge5
#print axioms pair_closed
#print axioms pmin_ge5_excluded_if_checked
#print axioms p3_tail_restriction_if_checked
end Zelinsky.NineDraft
