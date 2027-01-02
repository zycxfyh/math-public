import P022ChernikovAudit
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Algebra.Group.Int.TypeTags

namespace P022
open FirstOrder FirstOrder.Language
open scoped FirstOrder Filter commutatorElement IsMulCommutative

/-- Concrete lattice-and-torsion-layer presentation supplied by every abelian
minimax group (original paper §2.4 and subgroup inheritance). The saturation
integer comes from a prime outside both the finite Prüfer-prime support and
the prime divisors of the finite summand of the Artinian quotient.
This does not assume the whole torsion subgroup is finite. -/
structure MinimaxAbelianPresentation (A : Type*) [CommGroup A] where
  lattice : Subgroup A
  rank : ℕ
  free : lattice ≃* (Fin rank → Multiplicative ℤ)
  torsionModulo : ∀ a : A, ∃ n : ℕ, 0 < n ∧ a^n ∈ lattice
  saturation : ∃ q : ℕ, 1 < q ∧ ∀ a : A, a^q ∈ lattice → a ∈ lattice
  finiteLayers : ∀ n : ℕ, 0 < n → Finite {a : A // a^n=1}

/-- Pure abelian obstruction. The proof uses only the displayed structural
data and finite scalar axioms, not a hidden field or finite torsion hypothesis. -/
theorem finite_minimax_of_scalar {A : Type*} [CommGroup A]
    (D : MinimaxAbelianPresentation A) (m : A → A → A) (e : A)
    (hu : ∀ b, m e b=b)
    (hm : ∀ a a' b, m (a*a') b=m a b*m a' b)
    (hs : ∀ a, a≠1 → Function.Surjective (m a)) : Finite A := by
  classical
  have hone (b : A) : m 1 b=1 := by
    have h := hm 1 1 b
    rw [one_mul] at h
    exact (mul_left_cancel (show m 1 b * 1 = m 1 b * m 1 b by simpa only [mul_one] using h)).symm
  have hp (n : ℕ) (b : A) : m (e^n) b=b^n := by
    induction n with
    | zero => simp [hone]
    | succ n ih => rw [pow_succ,hm,ih,hu,pow_succ]
  by_cases ht : ∃ n : ℕ, 0<n ∧ e^n=1
  · obtain ⟨n,hn,hne⟩ := ht
    have hk (b : A) : b^n=1 := by rw [←hp,hne,hone]
    letI := D.finiteLayers n hn
    exact Finite.of_injective (fun b : A => (⟨b,hk b⟩ : {a : A // a^n=1}))
      (fun _ _ h => congrArg Subtype.val h)
  · obtain ⟨q,hq,hSat⟩ := D.saturation
    have heq : e^q ≠ 1 := fun h => ht ⟨q,by omega,h⟩
    have hL (b : D.lattice) : ∃ a : D.lattice, a^q=b := by
      obtain ⟨x,hx⟩ := hs (e^q) heq b.val
      rw [hp] at hx
      refine ⟨⟨x,hSat x (hx.symm ▸ b.property)⟩,?_⟩
      exact Subtype.ext hx
    have hi (i : Fin D.rank) : False := by
      let t : Fin D.rank → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
      obtain ⟨a,ha⟩ := hL (D.free.symm t)
      have h : (D.free a)^q=t := by rw [←map_pow,ha,D.free.apply_symm_apply]
      have hh := congrArg (fun b : Fin D.rank → Multiplicative ℤ => (b i).toAdd) h
      change ((D.free a i)^q).toAdd=1 at hh
      rw [Int.toAdd_pow] at hh
      have hd : (q:ℤ) ∣ (1:ℤ) := ⟨(D.free a i).toAdd,by simpa [mul_comm] using hh.symm⟩
      have hn : q ∣ 1 := Int.natCast_dvd_natCast.mp hd
      have := Nat.dvd_one.mp hn
      omega
    have htriv (b : D.lattice) : b=1 := by
      apply D.free.injective
      funext i
      exact (hi i).elim
    obtain ⟨n,hn,hmem⟩ := D.torsionModulo e
    have he := htriv ⟨e^n,hmem⟩
    exact (ht ⟨n,hn,congrArg Subtype.val he⟩).elim

/-- A finite first-order presentation of the needed scalar graph. -/
def ScalarAxioms {G : Type*} [Group G] (u v e : G) : Prop :=
  let Z := Subgroup.center G
  e ∈ Z ∧ e ≠ 1 ∧
  (∀ a b, a∈Z → b∈Z → ∃ c, c∈Z ∧ productRel u v a b c) ∧
  (∀ a b c d, a∈Z → b∈Z → c∈Z → d∈Z →
    productRel u v a b c → productRel u v a b d → c=d) ∧
  (∀ b, b∈Z → productRel u v e b b) ∧
  (∀ a a' b x y c t, a∈Z → a'∈Z → b∈Z → x∈Z → y∈Z →
    c∈Z → t∈Z → c=a*a' → t=x*y →
    productRel u v a b x → productRel u v a' b y → productRel u v c b t) ∧
  (∀ a c, a∈Z → c∈Z → a≠1 → ∃ b, b∈Z ∧ productRel u v a b c)

theorem finite_center_of_scalar_minimax {G : Type*} [Group G]
    (D : MinimaxAbelianPresentation (Subgroup.center G)) (u v e : G)
    (h : ScalarAxioms u v e) : Finite (Subgroup.center G) := by
  classical
  obtain ⟨he,_,ht,hfun,hu,hm,hs⟩ := h
  let Z := Subgroup.center G
  let m (a b : Z) : Z :=
    ⟨Classical.choose (ht a.val b.val a.property b.property),
      (Classical.choose_spec (ht a.val b.val a.property b.property)).1⟩
  have hg (a b : Z) : productRel u v a.val b.val (m a b).val :=
    (Classical.choose_spec (ht a.val b.val a.property b.property)).2
  apply finite_minimax_of_scalar D m (⟨e,he⟩ : Z)
  · intro b
    apply Subtype.ext
    exact hfun e b.val (m ⟨e,he⟩ b).val b.val he b.property
      (m ⟨e,he⟩ b).property b.property (hg ⟨e,he⟩ b) (hu b.val b.property)
  · intro a a' b
    apply Subtype.ext
    exact hfun (a*a').val b.val (m (a*a') b).val (m a b*m a' b).val
      (a*a').property b.property (m (a*a') b).property (m a b*m a' b).property
      (hg (a*a') b)
      (hm a.val a'.val b.val (m a b).val (m a' b).val (a*a').val
        (m a b*m a' b).val a.property a'.property b.property
        (m a b).property (m a' b).property (a*a').property (m a b*m a' b).property
        rfl rfl (hg a b) (hg a' b))
  · intro a ha c
    obtain ⟨b,hb,hrel⟩ := hs a.val c.val a.property c.property
      (fun hz => ha (Subtype.ext hz))
    refine ⟨⟨b,hb⟩,?_⟩
    apply Subtype.ext
    exact hfun a.val b (m a ⟨b,hb⟩).val c.val a.property hb
      (m a ⟨b,hb⟩).property c.property (hg a ⟨b,hb⟩) hrel

/-- No central quotient of the ambient group is assumed. Class two ensures
the existing commutator witness domain lies in the now finite center. -/
theorem minimax_scalar_no_witness {G : Type*} [Group G]
    (D : MinimaxAbelianPresentation (Subgroup.center G))
    (u v e a b : G) (h : ScalarAxioms u v e)
    (hc : LiteralClassTwo G) : ¬InfiniteWitness a b := by
  letI : Finite (Subgroup.center G) := finite_center_of_scalar_minimax D u v e h
  have hZ := commutator_le_center_of_literal hc
  letI : Finite (commutatorSet G) :=
    Finite.of_injective
      (fun x : commutatorSet G => (⟨x.val,hZ (by rw [commutator_eq_closure]; exact Subgroup.subset_closure x.property)⟩ : Subgroup.center G))
      (fun _ _ h => Subtype.ext (congrArg (fun z : Subgroup.center G => z.val) h))
  letI := finite_square_domain a b
  exact finite_domain_no_witness a b

end P022
