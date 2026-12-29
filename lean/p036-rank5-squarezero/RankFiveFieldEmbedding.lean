import RankFiveFieldPolynomial
import RankFiveMatrixBaseChange
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace RankFiveFieldEmbedding
open RankFiveFieldPolynomial RankFiveAmbientRank RankFiveMatrixBaseChange
open scoped BigOperators
variable {K L V ι:Type*} [Field K] [Field L] [AddCommGroup V] [Module K V]
  [Fintype ι] [DecidableEq ι]

def coeff (b:Module.Basis ι K V) (m:Mul K V) : Coeff K ι :=
  fun i j k=>b.repr (m (b i) (b j)) k
def weights (b:Module.Basis ι K V) (ω:V→ₗ[K] K) : ι→K :=
  fun i=>ω (b i)

theorem coord_product (b:Module.Basis ι K V) (m:Mul K V) (x y:V) :
    b.equivFun (m x y)=coordMul (coeff b m) (b.equivFun x) (b.equivFun y) := by
  funext k
  have hh:m x y=∑ i,∑ j,b.repr x i • b.repr y j • m (b i) (b j) := by
    symm
    simpa [Finsupp.sum_fintype] using (LinearMap.sum_repr_mul_repr_mul b b (B:=m) x y)
  rw [hh]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    coordMul_apply,vMul,coeff,Module.Basis.equivFun_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem coord_weight (b:Module.Basis ι K V) (ω:V→ₗ[K] K) (x:V) :
    ω x=coordWeight (weights b ω) (b.equivFun x) := by
  calc
    _=ω (∑ i,b.repr x i • b i) := by rw [b.sum_repr]
    _=_ := by
      simp only [map_sum,map_smul,smul_eq_mul,coordWeight,LinearMap.coe_mk,
        AddHom.coe_mk,weights,Module.Basis.equivFun_apply]
      apply Finset.sum_congr rfl; intro i _; ring

theorem coord_pp (b:Module.Basis ι K V) (m:Mul K V) (x:V) (r:ℕ) :
    b.equivFun (pp m x r)=pp (coordMul (coeff b m)) (b.equivFun x) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pp_succ,coord_product,ih,pp_succ]

theorem coord_rank (b:Module.Basis ι K V) (m:Mul K V) (ω:V→ₗ[K] K)
    (h:RankAtMostFive m ω) :
    RankAtMostFive (coordMul (coeff b m)) (coordWeight (weights b ω)) := by
  obtain ⟨r,hr,c,hc⟩:=h
  refine ⟨r,hr,c,?_⟩
  intro x
  obtain ⟨v,rfl⟩:=b.equivFun.surjective x
  have hh:=congrArg b.equivFun.toLinearMap (hc v)
  simp only [map_add,map_sum,map_smul,map_zero,LinearEquiv.coe_coe] at hh
  rw [←coord_weight b ω v]
  simpa only [coord_pp] using hh

/-- The existing exact coefficient lift, packaged as a semilinear map. -/
def embed (φ:K→+*L) (b:Module.Basis ι K V) : V→ₛₗ[φ](ι→L) where
  toFun x:=liftVec φ b x
  map_add' := liftVec_add φ b
  map_smul' := liftVec_smul φ b

theorem embed_injective (φ:K→+*L) (b:Module.Basis ι K V) :
    Function.Injective (embed φ b) := liftVec_injective φ b

theorem embed_basis (φ:K→+*L) (b:Module.Basis ι K V) (i:ι) :
    embed φ b (b i)=Pi.single i (1:L) := by
  funext k
  simp [embed,liftVec,Module.Basis.repr_self,Finsupp.single_apply,Pi.single_apply]

theorem embed_spans (φ:K→+*L) (b:Module.Basis ι K V) :
    Submodule.span L (Set.range (embed φ b))=⊤ := by
  let S:=Submodule.span L (Set.range (embed φ b))
  have hi (i:ι):Pi.single i (1:L)∈S:=Submodule.subset_span ⟨b i,embed_basis φ b i⟩
  apply top_unique
  intro x _
  have hh:(∑i:ι,x i • Pi.single i (1:L))=x := by funext j; simp [Pi.single_apply]
  rw [←hh]
  exact S.sum_mem (fun i _=>S.smul_mem _ (hi i))

def extendedMul (φ:K→+*L) (b:Module.Basis ι K V) (m:Mul K V) : Mul L (ι→L) :=
  coordMul (mapCoeff φ (coeff b m))
def extendedWeight (φ:K→+*L) (b:Module.Basis ι K V) (ω:V→ₗ[K] K) : (ι→L)→ₗ[L] L :=
  coordWeight (mapWeight φ (weights b ω))

theorem embed_product (φ:K→+*L) (b:Module.Basis ι K V) (m:Mul K V) (x y:V) :
    embed φ b (m x y)=extendedMul φ b m (embed φ b x) (embed φ b y) := by
  funext k
  have hh:=congrArg (fun v:ι→K=>φ (v k)) (coord_product b m x y)
  simpa [embed,liftVec,extendedMul,mapCoeff,coordMul_apply,vMul,map_sum,map_mul,
    Module.Basis.equivFun_apply] using hh

theorem embed_weight (φ:K→+*L) (b:Module.Basis ι K V) (ω:V→ₗ[K] K) (x:V) :
    extendedWeight φ b ω (embed φ b x)=φ (ω x) := by
  have hh:=congrArg φ (coord_weight b ω x)
  simpa [embed,liftVec,extendedWeight,coordWeight,mapWeight,weights,map_sum,map_mul,
    Module.Basis.equivFun_apply] using hh.symm

theorem extended_rank (φ:K→+*L) (b:Module.Basis ι K V) (m:Mul K V) (ω:V→ₗ[K] K)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) (h:RankAtMostFive m ω) :
    RankAtMostFive (extendedMul φ b m) (extendedWeight φ b ω) :=
  train_base_change φ (coeff b m) (weights b ω) hTwo hThree (coord_rank b m ω h)

#print axioms coord_product
#print axioms coord_weight
#print axioms coord_rank
#print axioms embed_spans
#print axioms embed_product
#print axioms embed_weight
#print axioms extended_rank
end RankFiveFieldEmbedding
