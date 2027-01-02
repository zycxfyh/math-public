import P022FGTerminal

namespace P022
open FirstOrder FirstOrder.Language
open scoped FirstOrder Filter commutatorElement

/-- This is a sufficient structural presentation for the Chernikov branch.
Every Chernikov group has such a presentation by its radicable finite residual
and periodicity. The presentation itself does not assert finite Prüfer rank. -/
structure PeriodicRadicableFiniteQuotient (G : Type*) [Group G] where
  subgroup : Subgroup G
  normal : subgroup.Normal
  finiteQuotient : Finite (G ⧸ subgroup)
  radicable : ∀ a ∈ subgroup, ∀ n : ℕ, 0 < n → ∃ b ∈ subgroup, b ^ n = a
  periodic : ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1

/-- In class two, the power formulas for commutators make any radicable
subgroup central in a periodic group. No finite carrier is assumed. -/
theorem periodic_radicable_central {G : Type*} [Group G]
    (D : PeriodicRadicableFiniteQuotient G) (hc : LiteralClassTwo G) :
    D.subgroup ≤ Subgroup.center G := by
  intro a ha
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨n,hn,hg⟩ := D.periodic g
  obtain ⟨x,_,hx⟩ := D.radicable a ha n hn
  have h₁ : ⁅⁅x,g⁆,x⁆ = 1 := by
    simpa only [gcom_eq_commutator] using hc x g x
  have h₂ : ⁅⁅x,g⁆,g⁆ = 1 := by
    simpa only [gcom_eq_commutator] using hc x g g
  have hL : Commute x ⁅x,g⁆ := (commutatorElement_eq_one_iff_commute.mp h₁).symm
  have hR : Commute g ⁅x,g⁆ := (commutatorElement_eq_one_iff_commute.mp h₂).symm
  have hk : ⁅a,g⁆ = 1 := calc
    ⁅a,g⁆ = ⁅x ^ n,g⁆ := by rw [hx]
    _ = ⁅x,g⁆ ^ n := (hL.commutatorElement_pow_left n).symm
    _ = ⁅x,g ^ n⁆ := hR.commutatorElement_pow_right n
    _ = 1 := by rw [hg, commutatorElement_one_right]
  exact (commutatorElement_eq_one_iff_mul_comm.mp hk).symm

/-- The same pair-of-cosets argument from the FG branch, now for an arbitrary
central finite-index subgroup, using the two accepted commutator invariance lemmas. -/
theorem finite_commutatorSet_of_central_quotient {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)]
    (hN : N ≤ Subgroup.center G) : Finite (commutatorSet G) := by
  classical
  let q : G →* (G ⧸ N) := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective N
  let r : G ⧸ N → G := fun a => Classical.choose (hq a)
  have hr (a : G ⧸ N) : q (r a) = a := Classical.choose_spec (hq a)
  let f : (G ⧸ N) × (G ⧸ N) → commutatorSet G := fun p =>
    ⟨⁅r p.1,r p.2⁆,commutator_mem_commutatorSet (r p.1) (r p.2)⟩
  apply Finite.of_surjective f
  intro z
  obtain ⟨x,y,hxy⟩ := mem_commutatorSet_iff.mp z.property
  refine ⟨(q x,q y),?_⟩
  apply Subtype.ext
  change ⁅r (q x),r (q y)⁆ = z.val
  obtain ⟨a,ha,heqa⟩ := (QuotientGroup.mk'_eq_mk' N).mp (hr (q x))
  obtain ⟨b,hb,heqb⟩ := (QuotientGroup.mk'_eq_mk' N).mp (hr (q y))
  calc
    ⁅r (q x),r (q y)⁆ =
      ⁅r (q x)*a,r (q y)⁆ := (commutator_append_center_left _ _ _ (hN ha)).symm
    _ = ⁅x,r (q y)⁆ := by rw [heqa]
    _ = ⁅x,r (q y)*b⁆ := (commutator_append_center_right _ _ _ (hN hb)).symm
    _ = z.val := by rw [heqb]; exact hxy

theorem periodic_radicable_not_witness {G : Type*} [Group G]
    (D : PeriodicRadicableFiniteQuotient G) (hc : LiteralClassTwo G) :
    ¬ G ⊨ witnessSentence := by
  intro h
  obtain ⟨u,v,hW⟩ := (witnessSentence_realize G).mp h
  letI : D.subgroup.Normal := D.normal
  letI : Finite (G ⧸ D.subgroup) := D.finiteQuotient
  letI : Finite (commutatorSet G) :=
    finite_commutatorSet_of_central_quotient D.subgroup (periodic_radicable_central D hc)
  letI : Finite {x : G // squareSet u v x} := finite_square_domain u v
  exact finite_domain_no_witness u v hW

/-- Each factor can independently have either structural presentation.
In particular this excludes ultraproducts mixing polycyclic and Chernikov groups. -/
theorem not_ultraproduct_fg_or_periodic_radicable {ι : Type*} (M : ι → Type*)
    [∀ i, Group (M i)]
    (hM : ∀ i, IsMulFG (M i) ∨ Nonempty (PeriodicRadicableFiniteQuotient (M i)))
    (U : Ultrafilter ι) :
    ¬ (Heisenberg ℚ ≅[groupLanguage] ((U : Filter ι).Product M)) := by
  intro he
  have heq := elementarilyEquivalent_iff.mp he
  have hs : ((U : Filter ι).Product M) ⊨ squareRootSentence :=
    (heq squareRootSentence).mp rational_squareRootSentence
  have hc : ((U : Filter ι).Product M) ⊨ classTwoSentence :=
    (heq classTwoSentence).mp rational_classTwoSentence
  have hw : ((U : Filter ι).Product M) ⊨ witnessSentence :=
    (heq witnessSentence).mp rational_realizes
  have es := (Ultraproduct.sentence_realize (M:=M) (u:=U) squareRootSentence).mp hs
  have ec := (Ultraproduct.sentence_realize (M:=M) (u:=U) classTwoSentence).mp hc
  have ew := (Ultraproduct.sentence_realize (M:=M) (u:=U) witnessSentence).mp hw
  have ef : ∀ᶠ i : ι in (U : Filter ι), False := ((es.and ec).and ew).mono (fun i h => by
    have hC := (classTwoSentence_realize (M i)).mp h.1.2
    rcases hM i with hfg | hper
    · letI : IsMulFG (M i) := hfg
      exact fg_class_two_square_surj_not_witness (M i)
        ((squareRootSentence_realize (M i)).mp h.1.1) hC h.2
    · obtain ⟨D⟩ := hper
      exact periodic_radicable_not_witness D hC h.2)
  exact (Ultrafilter.neBot U).ne (Filter.eventually_false_iff_eq_bot.mp ef)

theorem not_ultraproduct_periodic_radicable {ι : Type*} (M : ι → Type*)
    [∀ i, Group (M i)] (hM : ∀ i, Nonempty (PeriodicRadicableFiniteQuotient (M i)))
    (U : Ultrafilter ι) :
    ¬ (Heisenberg ℚ ≅[groupLanguage] ((U : Filter ι).Product M)) :=
  not_ultraproduct_fg_or_periodic_radicable M (fun i => Or.inr (hM i)) U

end P022
