/- UNCOMPILED generic exact finite support search with mathematical
   abundance cutoff. Not a rerun of nine-prime enumeration. No resource
   cap is used to silently exclude a branch. Correctness is independent of k. -/
import ZelinskyCutoffDraft
set_option autoImplicit false
namespace Zelinsky

def PrimeTail (last : ℕ) : List ℕ→Prop
  | [] => True
  | q::qs => last<q ∧ q.Prime ∧ PrimeTail q qs

theorem primeTail_all_gt (qs : List ℕ) :
    ∀ last : ℕ, PrimeTail last qs→∀ q∈qs,last<q := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    intro last h r hr
    rcases List.mem_cons.mp hr with he | he
    · simpa [he] using h.1
    · exact lt_trans h.1 (ih q h.2.2 r he)

theorem primeTail_all_prime (qs : List ℕ) :
    ∀ last : ℕ, PrimeTail last qs→∀ q∈qs,q.Prime := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    intro last h r hr
    rcases List.mem_cons.mp hr with he | he
    · simpa [he] using h.2.1
    · exact ih q h.2.2 r he

/-- Inclusive integer endpoint floor((r B-1)/(B-P)).
    For nonterminal steps, enforce lower prefix deficiency and gcd gap
    restriction; the terminal result remains exact rather than approximate. -/
def nextCandidates (g last P B r : ℕ) : List ℕ :=
  if P<B then
    (List.range ((r*B-1)/(B-P)+1)).filter (fun q =>
      decide (last<q ∧ q.Prime ∧ (r=1 ∨ B<(B-P)*q) ∧
        Nat.gcd (P*q) (B*(q-1)) ∣ g))
  else []

theorem candidate_sound {g last P B r q : ℕ} (h : q∈nextCandidates g last P B r) :
    last<q ∧ q.Prime := by
  by_cases hp : P<B
  · simp only [nextCandidates,if_pos hp,List.mem_filter,decide_eq_true_eq] at h
    exact ⟨h.2.1,h.2.2.1⟩
  · simp [nextCandidates,hp] at h

theorem candidate_complete (g last P B q : ℕ) (qs : List ℕ)
    (hg : 0<g) (hgB : g<B)
    (ht : PrimeTail last (q::qs)) (hgap : Gap P B g (q::qs)) :
    q∈nextCandidates g last P B (qs.length+1) := by
  have hq2 : 2≤q := ht.2.1.two_le
  have hall : ∀ v∈q::qs,2≤v := fun v hv =>
    (primeTail_all_prime (q::qs) last ht v hv).two_le
  have hPB := prefix_deficient P B g q qs hgB hall hgap
  have hmin : ∀ v∈q::qs,q≤v := by
    intro v hv
    rcases List.mem_cons.mp hv with he | he
    · omega
    · exact (primeTail_all_gt qs q ht.2.2 v he).le
  have hc := abundance_cutoff P B g q (q::qs) hPB hg hq2 hmin hgap
  have hA : 0<B-P := by omega
  have hupper : q≤((qs.length+1)*B-1)/(B-P) := by
    apply (Nat.le_div_iff_mul_le hA).mpr
    simp only [List.length_cons] at hc
    rw [Nat.mul_comm q (B-P)]
    omega
  have hgap' := (gap_cons P B g q qs).mp hgap
  have hd := prefix_gcd_dvd (P*q) (B*(q-1)) g qs hgap'
  have hlower : qs.length+1=1 ∨ B<(B-P)*q := by
    cases qs with
    | nil => exact Or.inl rfl
    | cons v rest =>
      right
      have hB' : g<B*(q-1) := by
        have hb1 : B*1≤B*(q-1) := Nat.mul_le_mul_left B (by omega)
        simp at hb1
        omega
      have ht2 : ∀ x∈v::rest,2≤x := fun x hx =>
        (primeTail_all_prime (v::rest) q ht.2.2 x hx).two_le
      have hnext := prefix_deficient (P*q) (B*(q-1)) g v rest hB' ht2 hgap'
      exact proper_next_lower P B q hPB (by omega) hnext
  simp only [nextCandidates,if_pos hPB,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨by omega,ht.1,ht.2.1,hlower,hd⟩

/-- Native finite list recursion on count of remaining factors.
    The base checks the exact gap, not a heuristic upper envelope. -/
def supportSearch (g : ℕ) : ℕ→ℕ→ℕ→ℕ→List (List ℕ)
  | 0, _, P, B => if P=B+g then [[]] else []
  | r+1, last, P, B =>
    (nextCandidates g last P B (r+1)).flatMap (fun q =>
      (supportSearch g r q (P*q) (B*(q-1))).map (fun qs=>q::qs))

/-- Every returned support has the correct length, increasing primes, and
    exact gap. This excludes fabricated candidates even without assumptions
    needed by completeness. -/
theorem supportSearch_sound (g r : ℕ) :
    ∀ (last P B : ℕ) (qs : List ℕ), qs∈supportSearch g r last P B→
      qs.length=r ∧ PrimeTail last qs ∧ Gap P B g qs := by
  induction r with
  | zero =>
    intro last P B qs hm
    by_cases he : P=B+g
    · simp [supportSearch,he] at hm
      subst qs
      simp [PrimeTail,Gap,complementProd,he]
    · simp [supportSearch,he] at hm
  | succ r ih =>
    intro last P B qs hm
    simp only [supportSearch] at hm
    obtain ⟨q,hq,hmap⟩ := List.mem_flatMap.mp hm
    obtain ⟨tail,htail,he⟩ := List.mem_map.mp hmap
    subst qs
    obtain ⟨hlen,ht,hgap⟩ := ih q (P*q) (B*(q-1)) tail htail
    have hp := candidate_sound hq
    refine ⟨by simp [hlen],⟨hp.1,hp.2,ht⟩,(gap_cons P B g q tail).mpr hgap⟩

/-- No support satisfying the strictly positive gap and g<B is pruned.
    The cutoff is mathematical and the recursion covers every next prime
    admitted by it. An implementation with an external budget cannot assert
    this theorem unless it proves the whole recursion completed. -/
theorem supportSearch_complete (g r : ℕ) (hg : 0<g) :
    ∀ (last P B : ℕ) (qs : List ℕ), g<B→qs.length=r→
      PrimeTail last qs→Gap P B g qs→qs∈supportSearch g r last P B := by
  induction r with
  | zero =>
    intro last P B qs hgB hlen ht hg0
    cases qs with
    | nil =>
      have he : P=B+g := by simpa [Gap,complementProd] using hg0
      simp [supportSearch,he]
    | cons q rest => simp at hlen
  | succ r ih =>
    intro last P B qs hgB hlen ht hgap
    cases qs with
    | nil => simp at hlen
    | cons q rest =>
      have hq := candidate_complete g last P B q rest hg hgB ht hgap
      have hlen' : rest.length=r := by simpa using hlen
      have hgB' : g<B*(q-1) := by
        have hq2 : 2≤q := ht.2.1.two_le
        have hb : B*1≤B*(q-1) := Nat.mul_le_mul_left B (by omega)
        simp at hb
        omega
      have hgap' := (gap_cons P B g q rest).mp hgap
      have hrest := ih q (P*q) (B*(q-1)) rest hgB' hlen' ht.2.2 hgap'
      simp only [supportSearch]
      exact List.mem_flatMap.mpr ⟨q,by simpa [hlen'] using hq,
        List.mem_map.mpr ⟨rest,hrest,rfl⟩⟩

theorem supportSearch_iff (g r last P B : ℕ) (qs : List ℕ) (hg : 0<g) (hgB : g<B) :
    qs∈supportSearch g r last P B ↔ qs.length=r ∧ PrimeTail last qs ∧ Gap P B g qs := by
  constructor
  · exact supportSearch_sound g r last P B qs
  · intro h
    exact supportSearch_complete g r hg last P B qs hgB h.1 h.2.1 h.2.2

/-- A finite empty result closes this entire mathematical state; the
    candidate itself never asserts the requested large branch is empty. -/
theorem empty_search_excludes (g r last P B : ℕ) (hg : 0<g) (hgB : g<B)
    (hempty : supportSearch g r last P B=[]) :
    ¬∃ qs : List ℕ, qs.length=r ∧ PrimeTail last qs ∧ Gap P B g qs := by
  intro h
  obtain ⟨qs,hlen,ht,hgap⟩ := h
  have hm := supportSearch_complete g r hg last P B qs hgB hlen ht hgap
  rw [hempty] at hm
  simp at hm

/- Small boundary controls, not the nine-prime historical enumeration.
   P=15,B=16,g=9, final prime 7; final 11 has a different gap. -/
theorem control_final_accept : [7]∈supportSearch 9 1 5 15 16 := by decide
theorem control_final_reject : [11]∉supportSearch 9 1 5 15 16 := by decide
theorem control_wrong_gap : [7]∉supportSearch 8 1 5 15 16 := by decide

#print axioms candidate_complete
#print axioms supportSearch_sound
#print axioms supportSearch_complete
#print axioms supportSearch_iff
#print axioms empty_search_excludes
#print axioms control_final_accept
#print axioms control_final_reject
end Zelinsky
