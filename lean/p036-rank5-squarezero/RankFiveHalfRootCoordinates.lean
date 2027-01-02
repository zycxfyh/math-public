import RankFiveHalfRootDimTwo
import RankFiveDimThreeGenetic
import RankFiveDimThreeStructural
import Mathlib.Tactic.Module

/-! UNCOMPILED. Reuse the previously accepted split algebra and monogenic
cyclic span, not a new coordinate model. Exact fixed half-root cubic
relation gives the full necessary pencil identity. -/
namespace RankFiveHalfRoot
open RankFiveAmbientRank RankFiveGeneralBlock RankFiveCyclicPencil
variable {K U W : Type*} [Field K] [CharZero K]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

abbrev HalfRootCubic (d : Data K U W) : Prop :=
  CubicRelation d (-(3/2):K) (3/4:K) (-(1/8):K)

def halfShift (d : Data K U W) : Module.End K U :=
  d.E-(1/2:K) • 1

def halfJVector (d : Data K U W) : U := halfShift d d.a

def halfZ (d : Data K U W) : Module.End K W :=
  d.B-(1/2:K) • 1

def halfP (d : Data K U W) : Module.End K W := d.A d.a
def halfR (d : Data K U W) : Module.End K W := d.A (halfJVector d)

theorem fixed_cubic_from_differences (m : Mul K (Space K U W))
    (d : Data K U W) (hm : ∀ x y,m x y=formula d x y)
    (h : DifferencesFive m weight (-(3/2):K) (3/4:K) (-(1/8):K)) :
    HalfRootCubic d := by
  intro u w
  have hx:=h (xone u w) (by simp [weight,xone])
  rw [difference_coordinates m d hm u w 3,difference_coordinates m d hm u w 2,
    difference_coordinates m d hm u w 1,difference_coordinates m d hm u w 0] at hx
  have hh:=congrArg Prod.snd hx
  simpa [nIn] using hh

/-- The exact polynomial Q(E)=(E-1/2 I)^3. -/
theorem half_shift_cube (d : Data K U W) :
    (halfShift d)^3=RankFiveCubicCoefficient.Q d.E (-(3/2):K) (3/4:K) (-(1/8):K) := by
  simp only [halfShift,RankFiveCubicCoefficient.Q,pow_succ,pow_zero,sub_mul,mul_sub,
    smul_mul_assoc,mul_smul_comm,smul_smul,smul_sub,mul_one,one_mul,mul_assoc]
  module

/-- The quotient Jordan span follows from actual monogenicity and
dimension two, not a supplied generator basis. -/
theorem half_root_cyclic_two [FiniteDimensional K U]
    (m : Mul K (Space K U W)) (d : Data K U W)
    (hm : ∀ x y,m x y=formula d x y) (hg : Generated m)
    (hd : Module.finrank K U=2) (h : HalfRootCubic d) :
    (halfShift d)*(halfShift d)=0 ∧
      Submodule.span K ({d.a,halfJVector d}:Set U)=⊤ ∧ halfJVector d≠0 := by
  have hspan := RankFiveCyclicPencil.cyclic_three m d hm hg
    (-(3/2):K) (3/4:K) (-(1/8):K) h
  have hQ := RankFiveDimThreeGenetic.quotient_Q_zero d
    (-(3/2):K) (3/4:K) (-(1/8):K) h hspan
  have h3 : (halfShift d)^3=0 := by rw [half_shift_cube,hQ]
  have h4 : (halfShift d)^4=0 := by
    rw [show (4:ℕ)=3+1 by decide,pow_succ,h3,zero_mul]
  have h2 := dim_two_nilpotent_square_zero (halfShift d) (by omega : Module.finrank K U≤2) h4
  have h2' (x : U) : halfShift d (halfShift d x)=0 :=
    congrArg (fun F : Module.End K U=>F x) h2
  let j := halfJVector d
  have hE (x : U) : d.E x=halfShift d x+(1/2:K) • x := by
    change d.E x=(d.E x-(1/2:K) • x)+(1/2:K) • x
    abel
  have hEa : d.E d.a=j+(1/2:K) • d.a := hE d.a
  have hEEa : d.E (d.E d.a)=j+(1/4:K) • d.a := by
    rw [hE (d.E d.a),hEa,map_add,map_smul]
    change halfShift d (halfShift d d.a)+(1/2:K) • j+
      (1/2:K) • (j+(1/2:K) • d.a)=j+(1/4:K) • d.a
    rw [h2' d.a]
    module
  let S:=Submodule.span K ({d.a,j}:Set U)
  have haS : d.a∈S := Submodule.subset_span (by simp)
  have hjS : j∈S := Submodule.subset_span (by simp)
  have hspan2 : S=⊤ := by
    apply top_unique
    rw [←hspan]
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact haS
    · rw [hEa]
      exact S.add_mem hjS (S.smul_mem _ haS)
    · rw [hEEa]
      exact S.add_mem hjS (S.smul_mem _ haS)
  have hj0 : j≠0 := by
    intro hj
    have hh : S=Submodule.span K {d.a} := by
      change Submodule.span K ({d.a,j}:Set U)=Submodule.span K {d.a}
      rw [hj]
      apply le_antisymm
      · apply Submodule.span_le.mpr
        intro x hx
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
        rcases hx with rfl|rfl
        · exact Submodule.mem_span_singleton_self _
        · exact Submodule.zero_mem _
      · apply Submodule.span_mono
        simp
    have hs : Submodule.span K {d.a}=⊤ := hh.symm.trans hspan2
    by_cases ha0 : d.a=0
    · have hb : (⊥ : Submodule K U)=⊤ := by simpa [ha0] using hs
      have hdim := congrArg (fun T : Submodule K U=>Module.finrank K T) hb
      simp [hd] at hdim
    · have hdim := finrank_span_singleton (K:=K) ha0
      rw [hs,finrank_top,hd] at hdim
      omega
  exact ⟨h2,hspan2,hj0⟩

/-- The old exact cubic-difference expression in shifted coordinates.
This is an ordered polynomial expansion in endomorphisms. -/
theorem shifted_delta_expansion (T F₀ F₁ F₂ : Module.End K W) :
    let z := (2:K) • T-1
    let H := T-(1/2:K) • 1
    T*T*T*z+(-(3/2):K) • (T*T*z)+(3/4:K) • (T*z)+(-(1/8):K) • z+
      T*T*F₀+T*F₁+F₂+(-(3/2):K) • (T*F₀+F₁)+(3/4:K) • F₀ =
      (2:K) • H^4+H*H*F₀+H*(F₁-(1/2:K) • F₀)+
        (F₂-F₁+(1/4:K) • F₀) := by
  dsimp
  simp only [pow_succ,pow_zero,sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_sub,smul_smul,mul_one,one_mul,mul_assoc]
  module

/-- Actual multiplication maps on W satisfy the full pencil equation.
The only root restriction here is the literal half-root cubic. -/
theorem full_pencil_from_half_relation (d : Data K U W)
    (h : HalfRootCubic d) (h2 : halfShift d * halfShift d=0) :
    ∀ a b : K,let H := halfZ d+a • halfP d+b • halfR d
      (2:K) • H^4+H*H*halfP d+(2*a) • (H*H*halfR d)+H*halfR d=0 := by
  intro a b
  let j:=halfJVector d
  let y:=a • d.a+b • j
  let T:=D d y
  let H:=T-(1/2:K) • 1
  let α₀:=α d y
  let F₀:=d.A α₀
  let F₁:=d.A (d.E α₀)
  let F₂:=d.A (d.E (d.E α₀))
  let z:=(2:K) • T-1
  have hdlt : T*T*T*z+(-(3/2):K) • (T*T*z)+(3/4:K) • (T*z)+(-(1/8):K) • z+
      T*T*F₀+T*F₁+F₂+(-(3/2):K) • (T*F₀+F₁)+(3/4:K) • F₀=0 := by
    ext w
    have hh:=cubic_delta d (-(3/2):K) (3/4:K) (-(1/8):K) h y w
    simpa [T,z,F₀,F₁,F₂,α₀,Module.End.mul_apply,Module.End.one_apply] using hh
  have hf := shifted_delta_expansion T F₀ F₁ F₂
  change T*T*T*z+(-(3/2):K) • (T*T*z)+(3/4:K) • (T*z)+(-(1/8):K) • z+
      T*T*F₀+T*F₁+F₂+(-(3/2):K) • (T*F₀+F₁)+(3/4:K) • F₀ =
      (2:K) • H^4+H*H*F₀+H*(F₁-(1/2:K) • F₀)+(F₂-F₁+(1/4:K) • F₀) at hf
  rw [hdlt] at hf
  have hJ2 (x : U) : halfShift d (halfShift d x)=0 :=
    congrArg (fun F : Module.End K U=>F x) h2
  have hE (x : U) : d.E x=halfShift d x+(1/2:K) • x := by
    change d.E x=(d.E x-(1/2:K) • x)+(1/2:K) • x
    abel
  have hJy : halfShift d y=a • j := by
    dsimp [y]
    rw [map_add,map_smul,map_smul]
    change a • j+b • halfShift d (halfShift d d.a)=a • j
    rw [hJ2,smul_zero,add_zero]
  have hα : α₀=d.a+(2*a) • j := by
    dsimp [α₀,α]
    rw [hE y,hJy]
    module
  have hJα : halfShift d α₀=j := by
    rw [hα,map_add,map_smul]
    change j+(2*a) • halfShift d (halfShift d d.a)=j
    rw [hJ2,smul_zero,add_zero]
  have hF₀ : F₀=halfP d+(2*a) • halfR d := by
    dsimp [F₀,halfP,halfR]
    rw [hα,map_add,map_smul] <;> rfl
  have hF₁ : F₁-(1/2:K) • F₀=halfR d := by
    dsimp [F₁,F₀,halfR]
    rw [hE α₀,hJα,map_add,map_smul]
    change d.A j+(1/2:K) • d.A α₀-(1/2:K) • d.A α₀=d.A j
    abel
  have hE2 : d.E (d.E α₀)=j+(1/4:K) • α₀ := by
    rw [hE (d.E α₀),hE α₀,hJα,map_add,map_smul]
    rw [hJα]
    change halfShift d (halfShift d d.a)+(1/2:K) • j+
      (1/2:K) • (j+(1/2:K) • α₀)=j+(1/4:K) • α₀
    rw [hJ2 d.a]
    module
  have hF₂ : F₂-F₁+(1/4:K) • F₀=0 := by
    dsimp [F₂,F₁,F₀]
    rw [hE2,hE α₀,hJα]
    simp only [map_add,map_smul]
    module
  have hH : H=halfZ d+a • halfP d+b • halfR d := by
    dsimp [H,T,D,y,halfZ,halfP,halfR]
    simp only [map_add,map_smul]
    abel
  rw [hF₂,hF₁,hF₀,add_zero,mul_add,mul_smul_comm,hH] at hf
  simpa only [add_assoc] using hf.symm

/-- Actual common annihilation on W applies to every weight-zero x of the
original split multiplication, since the monogenic quotient span is full. -/
theorem actual_kernel_from_three_maps
    (m : Mul K (Space K U W)) (d : Data K U W)
    (hm : ∀ x y,m x y=formula d x y)
    (hspan : Submodule.span K ({d.a,halfJVector d}:Set U)=⊤)
    (w : W) (hz : halfZ d w=0) (hp : halfP d w=0) (hr : halfR d w=0) :
    m e (RankFiveDimThreeStructural.wIn w) =
      (1/2:K) • RankFiveDimThreeStructural.wIn w ∧
    ∀ x∈LinearMap.ker weight,m x (RankFiveDimThreeStructural.wIn w)=0 := by
  have hB : d.B w=(1/2:K) • w := by
    change d.B w-(1/2:K) • w=0 at hz
    exact sub_eq_zero.mp hz
  have hA : ∀ u : U,d.A u w=0 := by
    let f : U→ₗ[K] W :=
      { toFun := fun u=>d.A u w
        map_add' := by intro u v; simp [map_add]
        map_smul' := by intro c u; simp [map_smul] }
    have hs : Submodule.span K ({d.a,halfJVector d}:Set U)≤LinearMap.ker f := by
      apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact hp
      · exact hr
    rw [hspan] at hs
    intro u
    exact hs Submodule.mem_top
  constructor
  · rw [hm]
    ext <;> simp [formula,e,RankFiveDimThreeStructural.wIn,hB]
  · intro x hx
    have hx' : x.1=0 := hx
    rw [hm]
    ext <;> simp [formula,RankFiveDimThreeStructural.wIn,hx',hA]

-- #print axioms fixed_cubic_from_differences
-- #print axioms half_root_cyclic_two
-- #print axioms shifted_delta_expansion
-- #print axioms full_pencil_from_half_relation
-- #print axioms actual_kernel_from_three_maps
end RankFiveHalfRoot
