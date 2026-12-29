import RankFiveSharpThreeNormalize
import RankFiveInvariantTransfer
import RankFiveFullFlag
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Module

noncomputable section
namespace RankFiveQ1SpectralSquare
open RankFiveBlockModel RankFiveRelationBridge RankFiveAffineRelation
open RankFiveInvariantTransfer RankFiveAmbientCoordinates RankFiveAmbientRank
open scoped BigOperators
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- Native coefficient uniqueness for a finite vector polynomial over an
infinite field; coordinate evaluation uses the existing polynomial kernel. -/
theorem coefficients_zero [Infinite K] [FiniteDimensional K W] {n:ℕ}
    (c:Fin n→W) (h:∀t:K,∑i,t^i.val • c i=0) (i:Fin n) : c i=0 := by
  classical
  let b:=Module.finBasis K W
  apply b.repr.injective
  ext j
  let p:Polynomial K:=∑t:Fin n,Polynomial.C (b.repr (c t) j)*Polynomial.X^t.val
  have hp:p=0:=by
    apply Polynomial.funext
    intro x
    have hh:=congrArg (b.coord j) (h x)
    simp only [map_sum,map_smul,map_zero,Module.Basis.coord_apply,smul_eq_mul] at hh
    simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_zero]
    simp only [Polynomial.eval_mul_X_pow,Polynomial.eval_C]
    rw [←hh]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hh:=congrArg (fun r:Polynomial K=>r.coeff i.val) hp
  change p.coeff i.val=(0:Polynomial K).coeff i.val at hh
  have he (t:Fin n):(i.val=t.val)↔i=t:=Fin.ext_iff.symm
  simp only [p,Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero,he] at hh
  simpa [←Fin.ext_iff] using hh

def y1 (d:Data K W) : W := (2:K) • d.B d.v-d.v+d.w0
def y2 (d:Data K W) : W := d.B d.w0+(d.ε-1) • d.w0+(2:K) • d.A d.v
def y3 (d:Data K W) : W := d.A d.w0
def mixed (d:Data K W) (b1:K) : Module.End K W :=
  d.B*d.A+d.A*d.B+b1 • d.A

theorem normalized_tail (d:Data K W) (ha:d.a=1) (hd0:d.d0=0) (t:K) :
    tail d t 0=d.v+t • y1 d+t^2 • y2 d+t^3 • y3 d := by
  simp [tail,stepMinus,defect,defectY,baseY,col,alpha,D,y1,y2,y3,ha,hd0,
      LinearMap.add_apply,LinearMap.smul_apply,map_add,map_sub,map_smul,
      smul_add,smul_sub,smul_smul] <;> module

def tailCoeffs (d:Data K W) (b1 b0:K) : Fin 6→W :=
  ![quad d.B b1 b0 d.v,
    quad d.B b1 b0 (y1 d)+mixed d b1 d.v,
    quad d.B b1 b0 (y2 d)+mixed d b1 (y1 d)+d.A (d.A d.v),
    quad d.B b1 b0 (y3 d)+mixed d b1 (y2 d)+d.A (d.A (y1 d)),
    mixed d b1 (y3 d)+d.A (d.A (y2 d)),d.A (d.A (y3 d))]

theorem tail_expand (d:Data K W) (b1 b0 t:K) :
    ∑i,t^i.val • tailCoeffs d b1 b0 i =
      quad (D d t) b1 b0 (d.v+t • y1 d+t^2 • y2 d+t^3 • y3 d) := by
  simp [tailCoeffs,quad_apply,D,mixed,Fin.sum_univ_succ,Module.End.mul_apply,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_add,smul_smul] <;> module

theorem first_coefficients [Infinite K] [FiniteDimensional K W]
    (d:Data K W) (ha:d.a=1) (hd0:d.d0=0) (q2 q1 q0:K)
    (hc:CubicRelation d q2 q1 q0) :
    let b1:=q2+d.ε
    let b0:=q1+d.ε*b1
    quad d.B b1 b0 d.v=0 ∧
      quad d.B b1 b0 (y1 d)+mixed d b1 d.v=0 := by
  dsimp
  have hnon:d.a≠0:=by rw [ha]; exact one_ne_zero
  let b1:=q2+d.ε
  let b0:=q1+d.ε*b1
  have h(t:K):∑i,t^i.val • tailCoeffs d b1 b0 i=0:=by
    rw [tail_expand,←normalized_tail d ha hd0 t]
    exact quad_tail_zero d q2 q1 q0 hnon hc t 0
  exact ⟨coefficients_zero _ h 0,coefficients_zero _ h 1⟩

/-- No new generated-word framework: a stable submodule containing the
two actual W generators equals W by original monogenicity. -/
theorem generated_W (m:Mul K (Space K W)) (d:Data K W)
    (ht:Table m d) (hg:Generated m) (hd0:d.d0=0)
    (S:Submodule K W) (hS:Stable d.A d.B S)
    (hv:d.v∈S) (hw:d.w0∈S) : S=⊤ := by
  let pr:Space K W→ₗ[K] W:=(LinearMap.snd K K W).comp (LinearMap.snd K K (K×W))
  let T:=S.comap pr
  have he:e∈T:=by
    change (0:W)∈S
    exact Submodule.zero_mem _
  have hT:T=⊤ := by
    apply hg T he
    intro x hx y hy
    change x.2.2∈S at hx
    change y.2.2∈S at hy
    change (m x y).2.2∈S
    rw [exact_product m d ht]
    change (x.1*y.1) • d.d0+(x.1*y.2.1+y.1*x.2.1) • d.v+
      x.1 • d.B y.2.2+y.1 • d.B x.2.2+(x.2.1*y.2.1) • d.w0+
      x.2.1 • d.A y.2.2+y.2.1 • d.A x.2.2∈S
    rw [hd0,smul_zero,zero_add]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.smul_mem _ hv) (S.smul_mem _ (hS.2 _ hy)))
      (S.smul_mem _ (hS.2 _ hx))) (S.smul_mem _ hw))
      (S.smul_mem _ (hS.1 _ hy))) (S.smul_mem _ (hS.1 _ hx))
  apply top_unique
  intro x _
  have hx:(wIn x:Space K W)∈T:=by rw [hT]; exact Submodule.mem_top
  exact hx

/-- Core spectral square lemma with explicit train-derived hypotheses.
P=quad(B) annihilates v, and P² annihilates ALL W. This avoids the
large commuting-case primary decomposition. -/
theorem spectral_square (m:Mul K (Space K W)) (d:Data K W)
    (ht:Table m d) (hg:Generated m) (hd0:d.d0=0)
    (b1 b0:K) (hA:Affine d.A d.B 1 d.ε b1 b0)
    (hv:quad d.B b1 b0 d.v=0)
    (hY:quad d.B b1 b0 (y1 d)+mixed d b1 d.v=0) :
    ∀x:W,quad d.B b1 b0 (quad d.B b1 b0 x)=0 := by
  let P:=quad d.B b1 b0
  have hs:Stable d.A d.B (LinearMap.ker P):=by
    simpa [P] using kernel_stable d.A d.B 1 d.ε b1 b0 0 (by simp) hA
  have hPv:d.v∈LinearMap.ker P:=hv
  have hR:mixed d b1 d.v∈LinearMap.ker P:=by
    simp only [mixed,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hs.2 _ (hs.1 _ hPv)) (hs.1 _ (hs.2 _ hPv)))
      (Submodule.smul_mem _ _ (hs.1 _ hPv))
  let S:Submodule K W:=LinearMap.ker (P.comp P)
  have hPA(x:W):P (d.A x)=-cross d.B d.ε (P x):=by
    have hh:=hA 0 x
    simp only [zero_smul,mul_zero,add_zero,one_smul,map_add, RankFiveAffineRelation.quad_cross_commutes] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hS:Stable d.A d.B S:=by
    constructor
    · intro x hx
      change P (P x)=0 at hx
      change P (P (d.A x))=0
      rw [hPA,map_neg,quad_cross_commutes,hx,map_zero,neg_zero]
    · intro x hx
      change P (P x)=0 at hx
      change P (P (d.B x))=0
      rw [quad_commutes,quad_commutes,hx,map_zero]
  have hvS:d.v∈S:=by change P (P d.v)=0; rw [hv,map_zero]
  have hwS:d.w0∈S:=by
    change P (P d.w0)=0
    have hh:=congrArg P hY
    change P (P (y1 d)+mixed d b1 d.v)=P 0 at hh
    rw [map_add,map_zero] at hh
    have hR':P (mixed d b1 d.v)=0:=hR
    rw [hR',add_zero] at hh
    have hv':P d.v=0:=hv
    have hBv:P (d.B d.v)=0:=by
      change quad d.B b1 b0 (d.B d.v)=0
      rw [quad_commutes,hv,map_zero]
    simp only [y1,map_add,map_sub,map_smul,hv',hBv,map_zero,smul_zero,sub_zero,zero_add] at hh
    exact hh
  have htop:=generated_W m d ht hg hd0 S hS hvS hwS
  intro x
  have hx:x∈S:=by rw [htop]; exact Submodule.mem_top
  exact hx

#print axioms coefficients_zero
#print axioms first_coefficients
#print axioms generated_W
#print axioms spectral_square
end RankFiveQ1SpectralSquare
