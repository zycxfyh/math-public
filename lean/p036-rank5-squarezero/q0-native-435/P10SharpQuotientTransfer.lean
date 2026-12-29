import Q0NativeUpper
import Mathlib.Algebra.Module.Submodule.Map

/-! UNCOMPILED: literal original Conditions transport through a surjective
multiplicative linear map. No quotient algebra typeclass is required. -/
noncomputable section
namespace P10SharpQuotient
open Q0Native
open scoped BigOperators
variable {K V U:Type*}[Field K][AddCommGroup V][Module K V][AddCommGroup U][Module K U]

theorem pp_map (m:Mul K V)(m':Mul K U)(f:V→ₗ[K]U)
    (hm:∀x y,f (m x y)=m' (f x) (f y))(x:V)(i:ℕ):
    f (pp m x i)=pp m' (f x) i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [pp_succ,pp_succ,hm,ih]

theorem plenary_map (m:Mul K V)(m':Mul K U)(f:V→ₗ[K]U)
    (hm:∀x y,f (m x y)=m' (f x) (f y))(x:V)(i:ℕ):
    f (plenary m x i)=plenary m' (f x) i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [plenary,plenary,hm,ih]

theorem train_map (m:Mul K V)(m':Mul K U)(f:V→ₗ[K]U)
    (hm:∀x y,f (m x y)=m' (f x) (f y))(hs:Function.Surjective f)
    (w:V→ₗ[K]K)(w':U→ₗ[K]K)(hw:∀x,w x=w' (f x))
    (r:ℕ)(h:TrainAt m w r):TrainAt m' w' r:=by
  obtain ⟨c,hc⟩:=h
  refine ⟨c,?_⟩
  intro y
  obtain ⟨x,rfl⟩:=hs y
  have hz:=congrArg f (hc x)
  simpa only [map_add,map_sum,map_smul,map_zero,pp_map m m' f hm,hw] using hz

theorem split_map (f:V→ₗ[K]U)(hs:Function.Surjective f)
    (w:V→ₗ[K]K)(w':U→ₗ[K]K)(hw:∀x,w x=w' (f x))
    (E N:V)(S:Submodule K V)(h:Split w E N S)(hn:f N∉S.map f):
    Split w' (f E) (f N) (S.map f):=by
  have hW:S.map f≤LinearMap.ker w':=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Submodule.mem_map.mp hy
    change w' (f x)=0
    rw [←hw x]
    exact h.Wker hx
  refine ⟨by rw [←hw E];exact h.weightE,by rw [←hw N];exact h.weightN,hW,hn,?_⟩
  apply le_antisymm
  · apply sup_le _ hW
    apply Submodule.span_le.mpr
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    change w' (f N)=0
    rw [←hw N]
    exact h.weightN
  · intro y hy
    obtain ⟨x,rfl⟩:=hs y
    have hx:x∈LinearMap.ker w:=by
      change w x=0
      rw [hw x]
      exact hy
    rw [←h.spanN] at hx
    obtain ⟨u,hu,z,hz,hadd⟩:=Submodule.mem_sup.mp hx
    obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hu
    apply Submodule.mem_sup.mpr
    refine ⟨f (a • N),?_,f z,Submodule.mem_map_of_mem hz,?_⟩
    · rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [←map_add,hadd]

theorem generated_map (m:Mul K V)(m':Mul K U)(f:V→ₗ[K]U)
    (hm:∀x y,f (m x y)=m' (f x) (f y))(hs:Function.Surjective f)
    (E:V)(h:OriginalGenerated m E):OriginalGenerated m' (f E):=by
  intro L hE hc
  have htop:L.comap f=⊤:=h (L.comap f) hE (by
    intro x hx y hy
    change f (m x y)∈L
    rw [hm]
    exact hc _ hx _ hy)
  apply top_unique
  intro y hy
  obtain ⟨x,rfl⟩:=hs y
  have hx:x∈L.comap f:=by rw [htop];exact Submodule.mem_top
  exact hx

/-- Full original guard transports, provided the marked quotient
direction remains outside the transported square-zero subspace. -/
theorem conditions_map (m:Mul K V)(m':Mul K U)(f:V→ₗ[K]U)
    (hm:∀x y,f (m x y)=m' (f x) (f y))(hs:Function.Surjective f)
    (w:V→ₗ[K]K)(w':U→ₗ[K]K)(hw:∀x,w x=w' (f x))
    (E N:V)(S:Submodule K V)(h:Conditions m w E N S)(hn:f N∉S.map f):
    Conditions m' w' (f E) (f N) (S.map f):=by
  refine ⟨split_map f hs w w' hw E N S h.split hn,?_,?_,?_,?_,?_,
    generated_map m m' f hm hs E h.gen,?_⟩
  · intro a b
    obtain ⟨x,rfl⟩:=hs a
    obtain ⟨y,rfl⟩:=hs b
    rw [←hm x y,←hm y x,h.comm x y]
  · intro a b
    obtain ⟨x,rfl⟩:=hs a
    obtain ⟨y,rfl⟩:=hs b
    rw [←hm x y,←hw (m x y),h.baric x y,hw x,hw y]
  · intro a ha
    obtain ⟨x,hx,rfl⟩:=Submodule.mem_map.mp ha
    rw [←hm]
    exact Submodule.mem_map_of_mem (h.eStable x hx)
  · intro a ha b hb
    obtain ⟨x,rfl⟩:=hs a
    obtain ⟨y,rfl⟩:=hs b
    have hx:x∈LinearMap.ker w:=by change w x=0;rw [hw x];exact ha
    have hy:y∈LinearMap.ker w:=by change w y=0;rw [hw y];exact hb
    rw [←hm]
    exact Submodule.mem_map_of_mem (h.Nsquare x hx y hy)
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩:=Submodule.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩:=Submodule.mem_map.mp hb
    rw [←hm,h.Wsquare x hx y hy,map_zero]
  · obtain ⟨r,hr,ht⟩:=h.rank
    exact ⟨r,hr,train_map m m' f hm hs w w' hw r ht⟩

#print axioms pp_map
#print axioms plenary_map
#print axioms train_map
#print axioms conditions_map
end P10SharpQuotient
