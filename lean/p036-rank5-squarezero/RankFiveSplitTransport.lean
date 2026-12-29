import RankFiveGonshorFlag
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module

namespace RankFiveSplitTransport
open RankFiveBlockModel RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveGonshorFlag
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Geometric form of W codimension one in N=ker ω:
n∉W and N is W plus its line. These are equivalent to one-dimensional
N/W by the ordinary quotient spanning property. -/
structure Split (ω : V→ₗ[K] K) (E N : V) (W : Submodule K V) : Prop where
  weightE : ω E=1
  weightN : ω N=0
  Wker : W≤LinearMap.ker ω
  n_not : N∉W
  spanN : Submodule.span K {N}⊔W=LinearMap.ker ω

def splitMap (E N : V) (W : Submodule K V) : Space K W→ₗ[K] V where
  toFun x:=x.1 • E+x.2.1 • N+x.2.2.1
  map_add' := by
    intro x y
    rcases x with ⟨t,b,w⟩
    rcases y with ⟨s,c,v⟩
    simp [add_smul] <;> abel
  map_smul' := by
    intro α x
    rcases x with ⟨t,b,w⟩
    simp [smul_add,smul_smul,smul_eq_mul]

theorem split_weight (ω : V→ₗ[K] K) (E N : V) (W : Submodule K V)
    (h : Split ω E N W) (x : Space K W) : ω (splitMap E N W x)=weight x := by
  rcases x with ⟨t,b,w⟩
  have hw : ω w.1=0:=h.Wker w.2
  simp [splitMap,weight,map_add,map_smul,smul_eq_mul,h.weightE,h.weightN,hw]

theorem split_zero (ω : V→ₗ[K] K) (E N : V) (W : Submodule K V)
    (h : Split ω E N W) (x : Space K W) (hx : splitMap E N W x=0) : x=0 := by
  have ht := congrArg ω hx
  rw [split_weight ω E N W h,map_zero] at ht
  rcases x with ⟨t,b,w⟩
  change t=0 at ht
  subst t
  have hv : b • N+w.1=0 := by simpa [splitMap] using hx
  have hb : b=0 := by
    by_contra hb
    have hm : b • N∈W := by
      rw [eq_neg_of_add_eq_zero_left hv]
      exact W.neg_mem w.2
    have hmem : N∈W := (W.smul_mem_iff hb).mp hm
    exact h.n_not hmem
  subst b
  have hw : w.1=0 := by simpa using hv
  have hz : w=0 := Subtype.ext hw
  rw [hz]
  rfl

theorem split_injective (ω : V→ₗ[K] K) (E N : V) (W : Submodule K V)
    (h : Split ω E N W) : Function.Injective (splitMap E N W) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply split_zero ω E N W h
  rw [map_sub,hxy,sub_self]

theorem split_surjective (ω : V→ₗ[K] K) (E N : V) (W : Submodule K V)
    (h : Split ω E N W) : Function.Surjective (splitMap E N W) := by
  intro y
  have hz : y-ω y • E∈LinearMap.ker ω := by
    change ω (y-ω y • E)=0
    rw [map_sub,map_smul,h.weightE]
    simp [smul_eq_mul]
  rw [←h.spanN] at hz
  obtain ⟨u,hu,w,hw,hadd⟩:=Submodule.mem_sup.mp hz
  obtain ⟨b,rfl⟩:=Submodule.mem_span_singleton.mp hu
  refine ⟨(ω y,b,⟨w,hw⟩),?_⟩
  change ω y • E+b • N+w=y
  rw [add_assoc,hadd]
  abel

noncomputable def splitEquiv (ω : V→ₗ[K] K) (E N : V) (W : Submodule K V)
    (h : Split ω E N W) : Space K W ≃ₗ[K] V :=
  LinearEquiv.ofBijective (splitMap E N W)
    ⟨split_injective ω E N W h,split_surjective ω E N W h⟩

theorem splitEquiv_apply (ω : V→ₗ[K] K) (E N : V) (W : Submodule K V)
    (h : Split ω E N W) (x : Space K W) :
    splitEquiv ω E N W h x=splitMap E N W x := rfl

theorem splitEquiv_e (ω : V→ₗ[K] K) (E N : V) (W : Submodule K V)
    (h : Split ω E N W) : splitEquiv ω E N W h e=E := by
  simp [splitEquiv_apply,splitMap,e]

theorem splitEquiv_n (ω : V→ₗ[K] K) (E N : V) (W : Submodule K V)
    (h : Split ω E N W) : splitEquiv ω E N W h n=N := by
  simp [splitEquiv_apply,splitMap,n]

theorem splitEquiv_w (ω : V→ₗ[K] K) (E N : V) (W : Submodule K V)
    (h : Split ω E N W) (w : W) : splitEquiv ω E N W h (wIn w)=w.1 := by
  simp [splitEquiv_apply,splitMap,wIn]

variable {W : Type*} [AddCommGroup W] [Module K W]
/-- Transport the native nonassociative bilinear multiplication through
the actual linear equivalence. No new ring laws are asserted. -/
def transport (m : RankFiveAmbientRank.Mul K V) (L : Space K W ≃ₗ[K] V) :
    RankFiveAmbientRank.Mul K (Space K W) where
  toFun x:=L.symm.toLinearMap.comp ((m (L x)).comp L.toLinearMap)
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change L.symm (m (L (x+y)) (L z)) =
      L.symm (m (L x) (L z))+L.symm (m (L y) (L z))
    simp [map_add]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    change L.symm (m (L (c • x)) (L z)) =
      c • L.symm (m (L x) (L z))
    simp [map_smul]

theorem transport_apply (m : RankFiveAmbientRank.Mul K V) (L : Space K W ≃ₗ[K] V)
    (x y : Space K W) : L (transport m L x y)=m (L x) (L y) := by
  simp [transport]

theorem transport_pp (m : RankFiveAmbientRank.Mul K V) (L : Space K W ≃ₗ[K] V)
    (x : Space K W) (i : ℕ) : L (pp (transport m L) x i)=pp m (L x) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pp_succ,pp_succ,transport_apply,ih]

theorem transport_train (m : RankFiveAmbientRank.Mul K V) (ω : V→ₗ[K] K)
    (L : Space K W ≃ₗ[K] V) (hw : ∀x,ω (L x)=weight x)
    (r : ℕ) (h : TrainAt m ω r) : TrainAt (transport m L) weight r := by
  obtain ⟨c,hc⟩:=h
  refine ⟨c,?_⟩
  intro x
  apply L.injective
  simpa [transport_pp m L x,hw,LinearEquiv.map_add,LinearEquiv.map_smul,map_sum] using hc (L x)

def OriginalGenerated (m : RankFiveAmbientRank.Mul K V) (E : V) : Prop :=
  ∀S : Submodule K V,E∈S →
    (∀x∈S,∀y∈S,m x y∈S) → S=⊤

theorem transport_generated (m : RankFiveAmbientRank.Mul K V) (E : V)
    (L : Space K W ≃ₗ[K] V) (he : L e=E) (h : OriginalGenerated m E) :
    Generated (transport m L) := by
  intro S heS hs
  let T:=Submodule.map L.toLinearMap S
  have heT : E∈T := ⟨e,heS,he⟩
  have hclosed : ∀x∈T,∀y∈T,m x y∈T := by
    rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩
    exact ⟨transport m L u v,hs u hu v hv,transport_apply m L u v⟩
  have ht:=h T heT hclosed
  apply top_unique
  intro x hx
  have hxT : L x∈T := by rw [ht]; exact Submodule.mem_top
  obtain ⟨u,hu,heq⟩:=hxT
  exact (L.injective heq) ▸ hu

#print axioms split_zero
#print axioms split_injective
#print axioms split_surjective
#print axioms transport_pp
#print axioms transport_train
#print axioms transport_generated
end RankFiveSplitTransport
