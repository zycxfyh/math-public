/- P074: reverse classical Tutte bridge for ordinary zero-boundary flow.
   UNCOMPILED; no equivalence to all-boundaries group connectivity. -/
import P074IntegerFlow
import P074TruncatedCounter
namespace P074
open Finset SimpleGraph
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

theorem int_cast_nonzero_bounded (z : ℤ) (hz : -2≤z ∧ z≤2) :
    (z : Three)≠0 ↔ z≠0 := by
  rw [←fractional_iff_cast]
  unfold Fractional
  omega

theorem integer_nz3_to_mod3 (G : SimpleGraph V) (h : IntNZ3Skew G) :
    ∃ f : Assignment V,Skew f ∧ SupportedOn G Finset.univ f ∧
      (∀ v,divOn Finset.univ f v=0) := by
  obtain ⟨f,hf,hdiv,hfs⟩ := h
  let g : Assignment V := fun v w=>(f v w : Three)
  refine ⟨g,?_,?_,?_⟩
  · intro v w
    change (f w v : Three)=-(f v w : Three)
    rw [hf v w,Int.cast_neg]
  · intro v w
    change (f v w : Three)≠0 ↔ v∈Finset.univ ∧ w∈Finset.univ ∧ G.Adj v w
    simpa only [Finset.mem_univ,true_and] using
      (int_cast_nonzero_bounded (f v w) (hfs v w).2).trans (hfs v w).1
  · intro v
    change (∑ w : V,(f v w : Three))=0
    rw [←Int.cast_sum]
    change (intDiv f v : Three)=0
    simpa only [hdiv v,Int.cast_zero]

theorem integer_nz3_iff_mod3 (G : SimpleGraph V) :
    IntNZ3Skew G ↔ ∃ f : Assignment V,Skew f ∧ SupportedOn G Finset.univ f ∧
      (∀ v,divOn Finset.univ f v=0) := by
  constructor
  · exact integer_nz3_to_mod3 G
  · rintro ⟨f,hf,hfs,hdiv⟩
    exact mod3_to_integer_nz3 G f hf hfs hdiv

theorem int_oriented_to_skew (G : SimpleGraph V) (A : V→V→Prop)
    (hA : ExactOrientation G Finset.univ A) (h : IntegerNZ3On A) :
    IntNZ3Skew G := by
  classical
  obtain ⟨g,hg,hgb,hdiv⟩ := h
  let f : IntAssignment V := fun v w=>g v w-g w v
  have hadj : ∀ v w,(A v w ∨ A w v)↔G.Adj v w := fun v w=>by simpa using hA.1 v w
  refine ⟨f,?_,?_,?_⟩
  · intro v w
    change g w v-g v w=-(g v w-g w v)
    ring
  · intro v
    change (∑ w : V,(g v w-g w v))=0
    rw [Finset.sum_sub_distrib]
    exact hdiv v
  · intro v w
    by_cases ha:A v w
    · have hb : ¬ A w v := fun he=>hA.2 v w ⟨ha,he⟩
      have hzero : g w v=0 := by
        by_contra hn
        exact hb ((hg w v).mp hn)
      have hn := (hg v w).mpr ha
      have he := (hadj v w).mp (Or.inl ha)
      simp only [f,hzero,sub_zero]
      exact ⟨iff_of_true hn he,(hgb v w).1,(hgb v w).2⟩
    · have hzero : g v w=0 := by
        by_contra hn
        exact ha ((hg v w).mp hn)
      by_cases hb:A w v
      · have hn := (hg w v).mpr hb
        have he := (hadj v w).mp (Or.inr hb)
        have hgb' := hgb w v
        simp only [f,hzero,zero_sub]
        exact ⟨iff_of_true (neg_ne_zero.mpr hn) he,by omega,by omega⟩
      · have hzero' : g w v=0 := by
          by_contra hn
          exact hb ((hg w v).mp hn)
        have hno : ¬G.Adj v w := fun he=>((hadj v w).mpr he).elim ha hb
        simp [f,hzero,hzero',hno]

theorem ordinary_oriented_integer_iff_mod3 (G : SimpleGraph V) (A : V→V→Prop)
    (hA : ExactOrientation G Finset.univ A) :
    IntegerNZ3On A ↔ ∃ f : Assignment V,Skew f ∧ SupportedOn G Finset.univ f ∧
      (∀ v,divOn Finset.univ f v=0) := by
  constructor
  · intro h
    exact integer_nz3_to_mod3 G (int_oriented_to_skew G A hA h)
  · intro h
    exact int_skew_to_oriented G A hA ((integer_nz3_iff_mod3 G).mpr h)

theorem degree_three_triangle_no_integer_nz3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) (ha : G.degree a=3) (hb : G.degree b=3) (hc : G.degree c=3)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ¬ IntNZ3Skew G :=
  fun h=>degree_three_triangle_no_zero_flow G a b c ha hb hc hab hbc hca
    (integer_nz3_to_mod3 G h)

theorem trunc_no_ordinary_integer_flow : ¬ IntNZ3Skew truncGraph :=
  fun h=>trunc_no_zero_flow (integer_nz3_to_mod3 truncGraph h)

theorem trunc_no_oriented_integer_flow :
    ¬ ∃ A,ExactOrientation truncGraph Finset.univ A ∧ IntegerNZ3On A := by
  rintro ⟨A,hA,h⟩
  exact trunc_no_ordinary_integer_flow (int_oriented_to_skew truncGraph A hA h)

#print axioms integer_nz3_to_mod3
#print axioms integer_nz3_iff_mod3
#print axioms ordinary_oriented_integer_iff_mod3
#print axioms degree_three_triangle_no_integer_nz3
#print axioms trunc_no_ordinary_integer_flow
#print axioms trunc_no_oriented_integer_flow
end P074
