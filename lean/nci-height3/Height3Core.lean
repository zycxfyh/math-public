/- Lean-core qualification draft: scalar obligations and list-level next-move theorem.
   No Mathlib imports, no sorry, no native_decide. -/
import Init
set_option autoImplicit false

namespace NCIHeight3

theorem nonnegativeFitPrefix (N q t : Int)
    (_hN : 1 ≤ N) (hq0 : 0 ≤ q) (_hq1 : q ≤ N-1)
    (ht0 : 0 ≤ t) (_ht1 : t ≤ N-1) (hfit : q+t ≤ N-1) :
    0 ≤ q+t ∧ q+t ≤ N-1 := by omega

theorem zeroFitsAll (N t : Int) (h : t ≤ N-1) : 0+t ≤ N-1 := by omega

theorem zeroOnlyNegativesContradiction (N k s : Int)
    (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hs : s = -k) (hsum : s = N-1) : False := by omega

theorem nonnegativeRemainingNoFitContradiction (N q t s : Int)
    (_hN : 1 ≤ N) (_hq0 : 0 ≤ q) (_hq1 : q ≤ N-1)
    (_ht : 0 ≤ t) (hbad : N-1 < q+t)
    (hs : t ≤ s) (hsum : s = N-1-q) : False := by omega

theorem negativePrefix (N q : Int)
    (_hN : 1 ≤ N) (hq0 : 1 ≤ q) (hq1 : q ≤ N-1) :
    0 ≤ q-1 ∧ q-1 ≤ N-1 := by omega

theorem capacityFreeOutside (N q r i : Int)
    (_hN : 1 ≤ N) (_hr0 : 0 ≤ r) (_hr1 : r ≤ N)
    (_hq0 : 0 ≤ q) (hq1 : q ≤ N-r)
    (hi0 : 1 ≤ i) (_hi1 : i ≤ r) (_hi2 : i ≤ q)
    (_hout0 : 0 ≤ q-i) (hout1 : q-i ≤ N-r) :
    1 ≤ (N-r)-(q-i) := by omega

theorem swapArithmetic (N q : Int)
    (hq0 : 1 ≤ q) (hq1 : q ≤ N-1) :
    0 ≤ q+1 ∧ q+1 ≤ N ∧ (q+1)-1 = q ∧
    0 ≤ (q+1)-1 ∧ (q+1)-1 ≤ N := by omega

theorem coatomCounts (N q r qp : Int)
    (_hN : 1 ≤ N) (_hq0 : 0 ≤ q) (_hq1 : q ≤ N-1)
    (_hr0 : 0 ≤ r) (_hr1 : r ≤ N)
    (hqp : qp = q+r-1) (hqp0 : 0 ≤ qp) (hqp1 : qp ≤ N-1) :
    q ≤ N-r ∧ 1 ≤ q+r ∧ q+r ≤ N ∧ (q+r)-1 = qp := by omega

theorem finalCount (N qp k : Int)
    (hqp : qp = N-1) (hk : k = qp+1) : k = N := by omega

theorem linearMoveBound (N m s moves : Int)
    (hs : s = N+m-1) (hm : moves ≤ 2*s+2*m-1) :
    moves ≤ 2*N+4*m-3 := by omega

theorem bottomMuRearrangement (N m e d1 sumDegMinusOne mu0 : Int)
    (ha : sumDegMinusOne = (e+d1)-(N+d1))
    (hb : mu0 = m-1-sumDegMinusOne) : mu0 = m+N-1-e := by omega

theorem noSharedZeroMu (m e mu0 : Int)
    (he : e=0) (hmu : mu0=m-1-e) (hz : mu0=0) : m=1 := by omega

-- The next layer is list-level rather than repeating scalar SMT.
theorem sumNonnegative (xs : List Int) (h : ∀ t ∈ xs, 0 ≤ t) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha : 0 ≤ a := h a (by simp)
    have ht : ∀ t ∈ as, 0 ≤ t := by
      intro t ht
      exact h t (by simp [ht])
    have hs := ih ht
    simp only [List.sum_cons]
    omega

theorem sumAllMinusOne (xs : List Int) (h : ∀ t ∈ xs, t = -1) :
    xs.sum = -(xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha : a = -1 := h a (by simp)
    have ht : ∀ t ∈ as, t = -1 := by
      intro t ht
      exact h t (by simp [ht])
    have hs := ih ht
    simp only [List.sum_cons, List.length_cons, Int.natCast_add]
    omega

theorem nextGreedyChoice (N q : Int) (xs : List Int)
    (hN : 1 ≤ N) (hq0 : 0 ≤ q) (hq1 : q ≤ N-1)
    (hb : ∀ t ∈ xs, -1 ≤ t ∧ t ≤ N-1)
    (hsum : xs.sum = N-1-q) (hne : xs ≠ []) :
    (∃ t ∈ xs, 0 ≤ t ∧ q+t ≤ N-1) ∨ (1 ≤ q ∧ (-1 : Int) ∈ xs) := by
  classical
  by_cases hfit : ∃ t ∈ xs, 0 ≤ t ∧ q+t ≤ N-1
  · exact Or.inl hfit
  · right
    have hqpos : 1 ≤ q := by
      by_cases hp : 1 ≤ q
      · exact hp
      · have hz : q=0 := by omega
        have hall : ∀ t ∈ xs, t = -1 := by
          intro t ht
          have hbound := hb t ht
          by_cases heq : t = -1
          · exact heq
          · have hnonneg : 0 ≤ t := by omega
            exact False.elim (hfit ⟨t, ht, hnonneg, by omega⟩)
        have heq := sumAllMinusOne xs hall
        have hlen : 0 < xs.length := List.length_pos_iff.mpr hne
        omega
    have hneg : (-1 : Int) ∈ xs := by
      by_cases hm : (-1 : Int) ∈ xs
      · exact hm
      · have hnonneg : ∀ t ∈ xs, 0 ≤ t := by
          intro t ht
          have hbound := hb t ht
          by_cases hz : 0 ≤ t
          · exact hz
          · have heq : t = -1 := by omega
            exact False.elim (hm (heq ▸ ht))
        cases xs with
        | nil => exact False.elim (hne rfl)
        | cons a as =>
          have hmem : a ∈ a :: as := by simp
          have hn := hnonneg a hmem
          have hbig : N-1 < q+a := by
            by_cases hsmall : q+a ≤ N-1
            · exact False.elim (hfit ⟨a, hmem, hn, hsmall⟩)
            · omega
          have htail : ∀ t ∈ as, 0 ≤ t := by
            intro t ht
            exact hnonneg t (by simp [ht])
          have hs := sumNonnegative as htail
          simp only [List.sum_cons] at hsum
          exfalso
          omega
    exact ⟨hqpos, hneg⟩

#print axioms nonnegativeFitPrefix
#print axioms zeroFitsAll
#print axioms zeroOnlyNegativesContradiction
#print axioms nonnegativeRemainingNoFitContradiction
#print axioms negativePrefix
#print axioms capacityFreeOutside
#print axioms swapArithmetic
#print axioms coatomCounts
#print axioms finalCount
#print axioms linearMoveBound
#print axioms bottomMuRearrangement
#print axioms noSharedZeroMu
#print axioms sumNonnegative
#print axioms sumAllMinusOne
#print axioms nextGreedyChoice

end NCIHeight3
