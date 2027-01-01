/- Static candidate only. The finite-definable-injection witness is a single
first-order group sentence, avoiding a general interpretation translator. -/
import P022HeisenbergInterpret
import Mathlib.Data.Rat.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace P022

section Abstract
variable {G : Type*} [Group G]
def gcom (x y : G) : G := x*y*x⁻¹*y⁻¹
def productRel (u v z w t : G) : Prop :=
  ∃ x y : G, gcom x u=1 ∧ gcom y v=1 ∧ gcom x v=z ∧
    gcom u y=w ∧ gcom x y=t
def sqRel (u v z t : G) : Prop := productRel u v z z t
def squareSet (u v t : G) : Prop := ∃ z, sqRel u v z t

/-- Explicit first-order properties; the literal syntactic bridge is a
separate obligation. No field axioms on an arbitrary group are assumed. -/
def InfiniteWitness (u v : G) : Prop :=
  gcom u v≠1 ∧
  (∀ x, squareSet u v x → ∃ y, squareSet u v y ∧ sqRel u v x y) ∧
  (∀ x y z, squareSet u v x → squareSet u v y → squareSet u v z →
    sqRel u v x y → sqRel u v x z → y=z) ∧
  (∀ x y z, squareSet u v x → squareSet u v y → squareSet u v z →
    sqRel u v x z → sqRel u v y z → x=y) ∧
  ∃ z, squareSet u v z ∧ ∀ x, squareSet u v x → ¬sqRel u v x z

theorem finite_no_witness [Finite G] (u v : G) : ¬InfiniteWitness u v := by
  classical
  rintro ⟨_, ht, hf, hi, z, hz, hn⟩
  let S := {x : G // squareSet u v x}
  letI : Finite S := Finite.of_injective (fun x : S => x.val) Subtype.val_injective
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
  have hsurj := Finite.surjective_of_injective hinj
  obtain ⟨x,hx⟩ := hsurj (⟨z,hz⟩ : S)
  have he : (f x).val=z := congrArg Subtype.val hx
  exact hn x.val x.property (he ▸ hgraph x)
end Abstract

namespace Heisenberg
variable {K : Type*} [Field K]
theorem productRel_eq (u v z w t : Heisenberg K) :
  productRel u v z w t ↔ ProductGraph u v z w t := Iff.rfl

theorem sqRel_central {u v z t : Heisenberg K} (h : sqRel u v z t) :
    (∃ a,z=central a) ∧ ∃ b,t=central b := by
  obtain ⟨x,y,_,_,hx,_,ht⟩ := h
  change comm x v=z at hx
  change comm x y=t at ht
  exact ⟨⟨det x v,hx.symm.trans (comm_formula x v)⟩,
    ⟨det x y,ht.symm.trans (comm_formula x y)⟩⟩

theorem squareSet_central (u v t : Heisenberg K) (h : squareSet u v t) :
    ∃ b,t=central b := by
  obtain ⟨z,hz⟩ := h
  exact (sqRel_central hz).2

def e1 : Heisenberg K := ⟨1,0,0⟩
def e2 : Heisenberg K := ⟨0,1,0⟩

theorem standard_det : det (e1:Heisenberg K) e2=1 := by simp [e1,e2,det]

theorem std_square (a b : K) :
    sqRel (e1:Heisenberg K) e2 (central a) (central b) ↔ a*a=b := by
  change ProductGraph e1 e2 (central a) (central a) (central b) ↔ _
  simpa [standard_det] using scaled_central_product
    (e1:Heisenberg K) e2 a a b (by rw [standard_det]; exact one_ne_zero)

theorem std_squareSet (a : K) :
    squareSet (e1:Heisenberg K) e2 (central a) ↔ ∃ t:K,t*t=a := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨b,rfl⟩ := (sqRel_central hz).1
    exact ⟨b,(std_square b a).mp hz⟩
  · rintro ⟨b,hb⟩
    exact ⟨central b,(std_square b a).mpr hb⟩

theorem rat_no_square_two : ¬∃ a : ℚ,a*a=2 := by
  rw [Rat.exists_mul_self]
  decide +kernel

theorem rat_no_square_neg_two : ¬∃ a : ℚ,a*a=(-2) := by
  rintro ⟨a,ha⟩
  nlinarith [sq_nonneg a]

theorem rational_witness : InfiniteWitness
    (e1:Heisenberg ℚ) e2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change comm e1 e2≠1
    rw [delta_noncommuting,standard_det]
    exact one_ne_zero
  · intro x hx
    obtain ⟨a,rfl⟩ := squareSet_central _ _ _ hx
    exact ⟨central (a*a),(std_squareSet _).mpr ⟨a,rfl⟩,(std_square _ _).mpr rfl⟩
  · intro x y z hx hy hz hxy hxz
    obtain ⟨a,rfl⟩ := squareSet_central _ _ _ hx
    obtain ⟨b,rfl⟩ := squareSet_central _ _ _ hy
    obtain ⟨c,rfl⟩ := squareSet_central _ _ _ hz
    exact congrArg central (((std_square a b).mp hxy).symm.trans ((std_square a c).mp hxz))
  · intro x y z hx hy hz hxz hyz
    obtain ⟨a,rfl⟩ := squareSet_central _ _ _ hx
    obtain ⟨b,rfl⟩ := squareSet_central _ _ _ hy
    obtain ⟨c,rfl⟩ := squareSet_central _ _ _ hz
    obtain ⟨p,hp⟩ := (std_squareSet a).mp hx
    obtain ⟨q,hq⟩ := (std_squareSet b).mp hy
    have ha : 0≤a := hp ▸ mul_self_nonneg p
    have hb : 0≤b := hq ▸ mul_self_nonneg q
    have hsq := ((std_square a c).mp hxz).trans ((std_square b c).mp hyz).symm
    have hp0 : (a-b)*(a+b)=0 := by nlinarith
    have he : a=b := by
      rcases mul_eq_zero.mp hp0 with h0|h0
      · exact sub_eq_zero.mp h0
      · linarith
    exact congrArg central he
  · refine ⟨central 4,(std_squareSet 4).mpr ⟨2,by norm_num⟩,?_⟩
    intro x hx h
    obtain ⟨a,rfl⟩ := squareSet_central _ _ _ hx
    obtain ⟨b,hb⟩ := (std_squareSet a).mp hx
    have ha := (std_square a 4).mp h
    have hprod : (a-2)*(a+2)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h1|h2
    · have e : a=2 := sub_eq_zero.mp h1
      exact rat_no_square_two ⟨b,hb.trans e⟩
    · have e : a=(-2) := by linarith
      exact rat_no_square_neg_two ⟨b,hb.trans e⟩

#print axioms finite_no_witness
#print axioms rational_witness
end Heisenberg
end P022

