import P022SquareObstruction
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Defs

namespace P022
open scoped commutatorElement

def SquareSurjective (G : Type*) [Group G] : Prop :=
  ∀ a : G, ∃ b : G, b * b = a

def LiteralClassTwo (G : Type*) [Group G] : Prop :=
  ∀ a b c : G, gcom (gcom a b) c = 1

theorem gcom_eq_commutator {G : Type*} [Group G] (a b : G) :
    gcom a b = ⁅a,b⁆ := rfl

/-- A square-surjective finitely generated abelian group has zero free rank. -/
theorem finite_commGroup_of_sqSurj (G : Type*) [CommGroup G] [IsMulFG G]
    (hs : SquareSurjective G) : Finite G := by
  classical
  obtain ⟨ι,j,hi,hj,p,hp,e,⟨f⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  letI : Fintype ι := hi
  letI : Fintype j := hj
  let B := (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))
  have hj0 (a : j) : False := by
    let t : B := (fun _ => Multiplicative.ofAdd (1 : ℤ), 1)
    obtain ⟨x,hx⟩ := hs (f.symm t)
    have h : f x * f x = t := by
      rw [← map_mul, hx, f.apply_symm_apply]
    have h' := congrArg (fun b : B => (b.1 a).toAdd) h
    change ((f x).1 a).toAdd + ((f x).1 a).toAdd = 1 at h'
    omega
  letI : ∀ i : ι, NeZero (p i ^ e i) :=
    fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  letI : ∀ i : ι, Fintype (Multiplicative (ZMod (p i ^ e i))) :=
    fun i => inferInstance
  apply Finite.of_injective (fun x : G => (f x).2)
  intro x y h
  apply f.injective
  apply Prod.ext
  · funext a
    exact (hj0 a).elim
  · exact h

theorem finite_abelianization {G : Type*} [Group G] [IsMulFG G]
    (hs : SquareSurjective G) : Finite (Group.Abelianization G) := by
  let f : G →* Group.Abelianization G := Group.Abelianization.of
  have hf : Function.Surjective f := Group.Abelianization.surjective_of G
  letI : IsMulFG (Group.Abelianization G) := IsMulFG.of_surjective f hf
  apply finite_commGroup_of_sqSurj
  intro a
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,hy⟩ := hs x
  exact ⟨f y, by rw [← map_mul, hy]⟩

theorem commutator_le_center_of_literal {G : Type*} [Group G]
    (hc : LiteralClassTwo G) : commutator G ≤ Subgroup.center G := by
  rw [commutator_eq_closure, Subgroup.closure_le]
  intro z hz
  obtain ⟨a,b,rfl⟩ := mem_commutatorSet_iff.mp hz
  apply Subgroup.mem_center_iff.mpr
  intro c
  have h : ⁅⁅a,b⁆,c⁆ = 1 := by
    simpa only [gcom_eq_commutator] using hc a b c
  exact (commutatorElement_eq_one_iff_mul_comm.mp h).symm

theorem commutator_append_center_left {G : Type*} [Group G]
    (x y z : G) (hz : z ∈ Subgroup.center G) :
    ⁅x*z,y⁆ = ⁅x,y⁆ := by
  have h : ⁅z,y⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp hz y).symm)
  simp [commutatorElement_mul_left_eq_conj_mul,h]

theorem commutator_append_center_right {G : Type*} [Group G]
    (x y z : G) (hz : z ∈ Subgroup.center G) :
    ⁅x,y*z⁆ = ⁅x,y⁆ := by
  have h : ⁅x,z⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz x)
  rw [commutatorElement_mul_right_eq_mul_conj]
  simp [h,mul_assoc]

/-- The image of all commutator pairs already factors through finite abelianization.
No finiteness assumption on the original carrier or Schur theorem is needed here. -/
theorem finite_commutatorSet_of_fg {G : Type*} [Group G] [IsMulFG G]
    (hs : SquareSurjective G) (hc : LiteralClassTwo G) :
    Finite (commutatorSet G) := by
  classical
  let A := Group.Abelianization G
  letI : Finite A := finite_abelianization hs
  let q : G →* A := Group.Abelianization.of
  have hq : Function.Surjective q := Group.Abelianization.surjective_of G
  let r : A → G := fun a => Classical.choose (hq a)
  have hr (a : A) : q (r a) = a := Classical.choose_spec (hq a)
  let g : A × A → commutatorSet G := fun p =>
    ⟨⁅r p.1,r p.2⁆, commutator_mem_commutatorSet (r p.1) (r p.2)⟩
  apply Finite.of_surjective g
  intro z
  obtain ⟨x,y,hxy⟩ := mem_commutatorSet_iff.mp z.property
  refine ⟨(q x,q y),?_⟩
  apply Subtype.ext
  change ⁅r (q x),r (q y)⁆ = z.val
  have hx : QuotientGroup.mk' (commutator G) (r (q x)) =
      QuotientGroup.mk' (commutator G) x := hr (q x)
  have hy : QuotientGroup.mk' (commutator G) (r (q y)) =
      QuotientGroup.mk' (commutator G) y := hr (q y)
  obtain ⟨a,ha,heqa⟩ := (QuotientGroup.mk'_eq_mk' (commutator G)).mp hx
  obtain ⟨b,hb,heqb⟩ := (QuotientGroup.mk'_eq_mk' (commutator G)).mp hy
  have hcen := commutator_le_center_of_literal hc
  calc
    ⁅r (q x),r (q y)⁆ =
      ⁅r (q x)*a,r (q y)⁆ := (commutator_append_center_left _ _ _ (hcen ha)).symm
    _ = ⁅x,r (q y)⁆ := by rw [heqa]
    _ = ⁅x,r (q y)*b⁆ := (commutator_append_center_right _ _ _ (hcen hb)).symm
    _ = z.val := by rw [heqb]; exact hxy

/-- Only the definable square domain needs to be finite for the existing
finite injection obstruction. Each element of this domain is a commutator. -/
theorem squareSet_mem_commutatorSet {G : Type*} [Group G]
    {u v t : G} (ht : squareSet u v t) : t ∈ commutatorSet G := by
  obtain ⟨z,x,y,_,_,_,_,h⟩ := ht
  exact mem_commutatorSet_iff.mpr ⟨x,y,(gcom_eq_commutator x y).symm.trans h⟩

theorem finite_square_domain {G : Type*} [Group G] [Finite (commutatorSet G)]
    (u v : G) : Finite {x : G // squareSet u v x} :=
  Finite.of_injective (fun x : {x : G // squareSet u v x} =>
    (⟨x.val,squareSet_mem_commutatorSet x.property⟩ : commutatorSet G))
    (fun _ _ h => Subtype.ext (congrArg (fun z : commutatorSet G => z.val) h))

theorem finite_domain_no_witness {G : Type*} [Group G] (u v : G)
    [Finite {x : G // squareSet u v x}] : ¬InfiniteWitness u v := by
  classical
  rintro ⟨_, ht, _, hi, z, hz, hn⟩
  let S := {x : G // squareSet u v x}
  let f : S → S := fun x =>
    ⟨Classical.choose (ht x.val x.property),
     (Classical.choose_spec (ht x.val x.property)).1⟩
  have hgraph (x : S) : sqRel u v x.val (f x).val :=
    (Classical.choose_spec (ht x.val x.property)).2
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact hi x.val y.val (f x).val x.property y.property (f x).property
      (hgraph x) (by rw [h]; exact hgraph y)
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hinj (⟨z,hz⟩ : S)
  have he : (f x).val = z := congrArg Subtype.val hx
  exact hn x.val x.property (he ▸ hgraph x)

end P022
