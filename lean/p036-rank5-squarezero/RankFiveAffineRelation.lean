import RankFiveRelationBridge
import Mathlib.Tactic.Module

namespace RankFiveAffineRelation
open RankFiveBlockModel RankFiveRelationBridge
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The degree-two quotient of the cubic relation, as a native endomorphism. -/
def quad (T : Module.End K W) (b1 b0 : K) : Module.End K W :=
  T*T + b1 • T + b0 • 1

def cross (T : Module.End K W) (ε : K) : Module.End K W :=
  (T-ε • 1)*((2:K) • T-1)

def tail (d : Data K W) (β : K) (w : W) : W :=
  (stepMinus d β w (defect d β w)).2

theorem quad_apply (T : Module.End K W) (b1 b0 : K) (w : W) :
    quad T b1 b0 w=T (T w)+b1 • T w+b0 • w := by
  simp [quad,Module.End.mul_apply]

theorem cross_apply (T : Module.End K W) (ε : K) (w : W) :
    cross T ε w=T ((2:K) • T w-w)-ε • ((2:K) • T w-w) := by
  simp [cross,Module.End.mul_apply]

/-- Split the actual degree-five train relation; unlike the older
cube-zero specialization this proof imposes no nilpotent pencil. -/
theorem quad_tail_zero (d : Data K W) (q2 q1 q0 : K) (ha : d.a≠0)
    (hr : CubicRelation d q2 q1 q0) (β : K) (w : W) :
    quad (D d β) (q2+d.ε) (q1+d.ε*(q2+d.ε)) (tail d β w)=0 := by
  have hs := cubic_split (stepL d β w) (defect d β w) d.ε q2 q1 q0
    (scalar_root_of_relation d q2 q1 q0 ha hr) (hr β w)
  dsimp at hs
  have hy : stepL d β w (defect d β w)-d.ε • defect d β w=stepMinus d β w (defect d β w) :=
    (stepMinus_exact d β w (defect d β w)).symm
  rw [hy] at hs
  have h := congrArg Prod.snd hs
  simpa [quad_apply,tail,stepL_apply,step,stepMinus,defect] using h

theorem tail_difference (d : Data K W) (β : K) (w : W) :
    tail d β w-tail d β 0 =
      alpha d β • d.A w+cross (D d β) d.ε w := by
  simp [tail,cross_apply,stepMinus,defect,col,defectY,map_add,map_sub,map_smul,smul_add,smul_sub]
  abel

/-- The actual train-derived operator identity (★), pointwise.
All subsequent subspace operations depend on this proposition alone. -/
theorem affine_relation_of_train (d : Data K W) (q2 q1 q0 : K) (ha : d.a≠0)
    (hr : CubicRelation d q2 q1 q0) :
    ∀β : K,∀w : W,
      quad (D d β) (q2+d.ε) (q1+d.ε*(q2+d.ε))
        (alpha d β • d.A w+cross (D d β) d.ε w)=0 := by
  intro β w
  rw [←tail_difference,map_sub,quad_tail_zero d q2 q1 q0 ha hr β w,
    quad_tail_zero d q2 q1 q0 ha hr β 0,sub_zero]

/-- Isolate the nilpotence from the weight-zero fifth-power identity.
The ambient coordinate expansion is a separate, exact bridge. -/
theorem four_zero_of_weight_zero (A : Module.End K W) (w0 : W)
    (hTwo : (2:K)≠0)
    (h : ∀w : W,A (A (A w0)) + (2:K) • A (A (A (A w)))=0) :
    ∀w : W,A (A (A (A w)))=0 := by
  have h0 : A (A (A w0))=0 := by simpa using h 0
  intro w
  have hw := h w
  rw [h0,zero_add] at hw
  exact (smul_eq_zero.mp hw).resolve_left hTwo

def Affine (A B : Module.End K W) (a ε b1 b0 : K) : Prop :=
  ∀β : K,∀w : W,quad (B+β • A) b1 b0
    ((a+(2*ε-1)*β) • A w+cross (B+β • A) ε w)=0

theorem affine_of_coordinates (d : Data K W) (q2 q1 q0 : K) (ha : d.a≠0)
    (hr : CubicRelation d q2 q1 q0) :
    Affine d.A d.B d.a d.ε (q2+d.ε) (q1+d.ε*(q2+d.ε)) :=
  affine_relation_of_train d q2 q1 q0 ha hr

theorem quad_commutes (T : Module.End K W) (b1 b0 : K) (w : W) :
    quad T b1 b0 (T w)=T (quad T b1 b0 w) := by
  simp [quad_apply,map_add,map_smul]

theorem cross_commutes (T : Module.End K W) (ε : K) (w : W) :
    cross T ε (T w)=T (cross T ε w) := by
  simp [cross_apply,map_sub,map_smul]

theorem quad_cross_commutes (T : Module.End K W) (b1 b0 ε : K) (w : W) :
    quad T b1 b0 (cross T ε w)=cross T ε (quad T b1 b0 w) := by
  simp only [cross_apply,map_sub,map_smul,quad_commutes]

/-- Case II: a nontrivial kernel of the actual polynomial in one pencil
member is a common invariant space. No characteristic polynomial needed. -/
theorem invariant_kernel (A B : Module.End K W) (a ε b1 b0 β : K)
    (hα : a+(2*ε-1)*β≠0) (h : Affine A B a ε b1 b0) :
    let T:=B+β • A
    let P:=quad T b1 b0
    ∀w : W,P w=0 → P (A w)=0 ∧ P (B w)=0 := by
  dsimp
  intro w hw
  have h' := h β w
  rw [map_add,map_smul,quad_cross_commutes,hw,map_zero,add_zero] at h'
  have ha := (smul_eq_zero.mp h').resolve_left hα
  have hd : quad (B+β • A) b1 b0 ((B+β • A) w)=0 := by
    rw [quad_commutes,hw,map_zero]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,ha,smul_zero,add_zero] at hd
  exact ⟨ha,hd⟩

/-- Case I needs only injectivity of P. The strong invertibility result in
finite dimension is therefore not needed in this core lemma. -/
theorem commute_of_injective (A B : Module.End K W) (a ε b1 b0 β : K)
    (hα : a+(2*ε-1)*β≠0) (h : Affine A B a ε b1 b0)
    (hinj : Function.Injective (quad (B+β • A) b1 b0)) :
    ∀w : W,A (B w)=B (A w) := by
  let T:=B+β • A
  let α:=a+(2*ε-1)*β
  have he (w : W) : α • A w+cross T ε w=0 := hinj (by
    simpa [T,α] using h β w)
  intro w
  have h1:=he (T w)
  have h2:=congrArg T (he w)
  simp only [map_add,map_smul,map_zero] at h2
  rw [cross_commutes] at h1
  have ha : α • (A (T w)-T (A w))=0 := by
    rw [smul_sub]
    calc
      _ = (α • A (T w)+T (cross T ε w))-
          (α • T (A w)+T (cross T ε w)) := by abel
      _=0 := by rw [h1,h2,sub_zero]
  have hh:= sub_eq_zero.mp ((smul_eq_zero.mp ha).resolve_left hα)
  change A (B w+β • A w)=B (A w)+β • A (A w) at hh
  rw [map_add,map_smul] at hh
  exact add_right_cancel hh

/-- Compare three zero pencil values; the generic-point selection is
handled by scalar infinitude outside this finite algebraic lemma. -/
theorem quadratic_difference (A B : Module.End K W) (b1 b0 β : K)
    (h0 : ∀w,quad B b1 b0 w=0)
    (hβ : ∀w,quad (B+β • A) b1 b0 w=0) :
    ∀w,β • (A (B w)+B (A w)+b1 • A w+β • A (A w))=0 := by
  intro w
  calc
    _=quad (B+β • A) b1 b0 w-quad B b1 b0 w := by
      simp [quad_apply,map_add,map_smul,smul_add,smul_smul]
      module
    _=0 := by rw [hβ,h0,sub_zero]

theorem zero_pencil_anticommute (A B : Module.End K W) (b1 b0 β γ : K)
    (hb : β≠0) (hc : γ≠0) (hbc : β≠γ)
    (h0 : ∀w,quad B b1 b0 w=0)
    (hβ : ∀w,quad (B+β • A) b1 b0 w=0)
    (hγ : ∀w,quad (B+γ • A) b1 b0 w=0) :
    (∀w,A (A w)=0) ∧ (∀w,A (B w)+B (A w)+b1 • A w=0) := by
  have he (w : W) := (smul_eq_zero.mp (quadratic_difference A B b1 b0 β h0 hβ w)).resolve_left hb
  have hf (w : W) := (smul_eq_zero.mp (quadratic_difference A B b1 b0 γ h0 hγ w)).resolve_left hc
  have hA (w : W) : A (A w)=0 := by
    have hz : (β-γ) • A (A w)=0 := by
      rw [sub_smul]
      calc
        _=(A (B w)+B (A w)+b1 • A w+β • A (A w))-
           (A (B w)+B (A w)+b1 • A w+γ • A (A w)) := by abel
        _=0 := by rw [he,hf,sub_zero]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hbc)
  refine ⟨hA,?_⟩
  intro w
  simpa [hA w] using he w

theorem anticommuting_kernel_invariant (A B : Module.End K W) (b1 : K)
    (h : ∀w,A (B w)+B (A w)+b1 • A w=0) :
    ∀w,A w=0→A (B w)=0 := by
  intro w hw
  simpa [hw] using h w

#print axioms quad_tail_zero
#print axioms tail_difference
#print axioms affine_relation_of_train
#print axioms four_zero_of_weight_zero
#print axioms affine_of_coordinates
#print axioms quad_cross_commutes
#print axioms invariant_kernel
#print axioms commute_of_injective
#print axioms zero_pencil_anticommute
#print axioms anticommuting_kernel_invariant
end RankFiveAffineRelation
