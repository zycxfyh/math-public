import RankFiveDimThreeStructural
import Mathlib.LinearAlgebra.Projection

namespace RankFiveDimThreeAmbient
open RankFiveGeneralBlock RankFiveAmbientRank
open RankFiveDimThreeStructural
variable {K V C:Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup C] [Module K C]

def baseSplit (ω:V →ₗ[K] K) (e:V) (he:ω e=1) : (K×LinearMap.ker ω) ≃ₗ[K] V where
  toFun x:=x.1 • e+x.2.1
  invFun x:=(ω x,⟨x-ω x • e,by simp [map_sub,map_smul,he,smul_eq_mul]⟩)
  left_inv x:=by
    obtain ⟨t,n⟩:=x
    have hn:ω n.1=0:=n.2
    ext <;> simp [map_add,map_smul,he,hn,smul_eq_mul] <;> module
  right_inv x:=by simp
  map_add' x y:=by simp [add_smul]; module
  map_smul' t x:=by simp [smul_add,smul_smul]

noncomputable def split (ω:V →ₗ[K] K) (e:V) (he:ω e=1)
    (T S:Submodule K (LinearMap.ker ω)) (hc:IsCompl T S) :
    Space K T S ≃ₗ[K] V :=
  ((LinearEquiv.refl K K).prodCongr (T.prodEquivOfIsCompl S hc)).trans (baseSplit ω e he)

theorem split_apply (ω:V →ₗ[K] K) (e:V) (he:ω e=1)
    (T S:Submodule K (LinearMap.ker ω)) (hc:IsCompl T S) (x:Space K T S) :
    split ω e he T S hc x=x.1 • e+x.2.1.1.1+x.2.2.1.1 := by
  simp [split,baseSplit,Submodule.coe_prodEquivOfIsCompl',add_assoc]

def transport (m:Mul K V) (L:C ≃ₗ[K] V) : Mul K C where
  toFun x:=L.symm.toLinearMap.comp ((m (L x)).comp L.toLinearMap)
  map_add' := by
    intro x y; apply LinearMap.ext; intro z
    change L.symm (m (L (x+y)) (L z))=
      L.symm (m (L x) (L z))+L.symm (m (L y) (L z))
    simp [map_add]
  map_smul' := by
    intro c x; apply LinearMap.ext; intro z
    change L.symm (m (L (c • x)) (L z))=c • L.symm (m (L x) (L z))
    simp [map_smul]
theorem transport_apply (m:Mul K V) (L:C ≃ₗ[K] V) (x y:C) :
    L (transport m L x y)=m (L x) (L y) := by simp [transport]
theorem transport_pp (m:Mul K V) (L:C ≃ₗ[K] V) (x:C) (i:ℕ) :
    L (pp (transport m L) x i)=pp m (L x) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pp_succ,pp_succ,transport_apply,ih]

def Generated (m:Mul K V) (e:V) :=
  ∀S:Submodule K V,e∈S → (∀x∈S,∀y∈S,m x y∈S) → S=⊤

theorem transport_train (m:Mul K V) (ω:V →ₗ[K] K) (η:C →ₗ[K] K)
    (L:C ≃ₗ[K] V) (hw:∀x,ω (L x)=η x)
    (r:ℕ) (h:TrainAt m ω r) : TrainAt (transport m L) η r := by
  obtain ⟨c,hc⟩:=h
  refine ⟨c,?_⟩
  intro x
  apply L.injective
  simpa [transport_pp m L x,hw,LinearEquiv.map_add,LinearEquiv.map_smul,map_sum] using hc (L x)

theorem transport_generated (m:Mul K V) (L:C ≃ₗ[K] V)
    (e:V) (e':C) (he:L e'=e) (h:Generated m e) :
    Generated (transport m L) e' := by
  intro S heS hs
  let T:=Submodule.map L.toLinearMap S
  have heT:e∈T:=⟨e',heS,he⟩
  have hclosed:∀x∈T,∀y∈T,m x y∈T := by
    rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩
    exact ⟨transport m L u v,hs u hu v hv,transport_apply m L u v⟩
  have ht:=h T heT hclosed
  apply top_unique
  intro x _
  have hxT:L x∈T:=by rw [ht]; exact Submodule.mem_top
  obtain ⟨u,hu,heq⟩:=hxT
  exact (L.injective heq) ▸ hu

theorem flag_transport (m:Mul K V) (ω:V →ₗ[K] K) (η:C →ₗ[K] K)
    (E:V) (e':C) (L:C ≃ₗ[K] V) (he:L e'=E) (hw:∀x,ω (L x)=η x)
    (h:RankFiveGonshorFlag.GeneticFlag (transport m L) η e') :
    RankFiveGonshorFlag.GeneticFlag m ω E := by
  obtain ⟨hE,k,F,hzero,htop,hstep,hstable,hlower⟩:=h
  have hker:Submodule.map L.toLinearMap (LinearMap.ker η)=LinearMap.ker ω := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change ω (L z)=0
      rw [hw]
      exact hz
    · intro hx
      let z:=L.symm x
      refine ⟨z,?_,L.apply_symm_apply x⟩
      change η z=0
      rw [←hw z]
      simpa [z] using hx
  let G:ℕ→Submodule K V:=fun i=>Submodule.map L.toLinearMap (F i)
  refine ⟨?_,k,G,?_,?_,?_,?_,?_⟩
  · rw [←he,hw]; exact hE
  · change Submodule.map L.toLinearMap (F 0)=⊥
    rw [hzero,Submodule.map_bot]
  · change Submodule.map L.toLinearMap (F k)=LinearMap.ker ω
    rw [htop,hker]
  · intro i hi
    obtain ⟨z,hz,hh⟩:=hstep i hi
    refine ⟨L z,?_,?_⟩
    · rintro ⟨u,hu,heq⟩
      exact hz ((L.injective heq) ▸ hu)
    · change Submodule.map L.toLinearMap (F (i+1))=
        Submodule.map L.toLinearMap (F i)⊔Submodule.span K {L z}
      rw [hh,Submodule.map_sup,Submodule.map_span]; simp
  · intro i hi x hx
    obtain ⟨u,hu,rfl⟩:=hx
    refine ⟨transport m L e' u,hstable i hi u hu,?_⟩
    change L (transport m L e' u)=m E (L u)
    rw [transport_apply m L,he]
  · intro i hi x hx y hy
    obtain ⟨v,hv,rfl⟩:=hy
    let u:=L.symm x
    have hu:u∈LinearMap.ker η := by
      change η u=0
      rw [←hw u]
      simpa [u] using hx
    refine ⟨transport m L u v,hlower i hi u hu v hv,?_⟩
    change L (transport m L u v)=m x (L v)
    rw [transport_apply m L]; simp [u]

#print axioms baseSplit
#print axioms split_apply
#print axioms transport_train
#print axioms transport_generated
#print axioms flag_transport
end RankFiveDimThreeAmbient
