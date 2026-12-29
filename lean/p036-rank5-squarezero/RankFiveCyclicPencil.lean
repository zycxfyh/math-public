import RankFiveSuttlesOriginal
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace RankFiveCyclicPencil
open RankFiveGeneralBlock RankFiveSuttlesBridge RankFiveSuttlesOriginal
open RankFiveSuttles RankFiveAmbientRank
variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]
abbrev X (K:Type*) := Fin 2 → K

/-- The actual quotient component of the padded train identity. -/
theorem quotient_cubic (d : Data K U W) (q2 q1 q0:K)
    (h:CubicRelation d q2 q1 q0) :
    d.E (d.E (d.E d.a))+q2 • d.E (d.E d.a)+q1 • d.E d.a+q0 • d.a=0 := by
  have hh:=congrArg Prod.fst (h 0 0)
  simpa [diffIter,step,defect,α] using hh

/-- Monogenicity is literal for any quotient dimension here; no cyclic
hypothesis is silently assumed. -/
def Generated (m:Mul K (Space K U W)) : Prop :=
  ∀ S:Submodule K (Space K U W),e∈S →
    (∀x∈S,∀y∈S,m x y∈S) → S=⊤

theorem cyclic_three (m:Mul K (Space K U W)) (d:Data K U W)
    (h:∀x y,m x y=formula d x y) (hg:Generated m)
    (q2 q1 q0:K) (hc:CubicRelation d q2 q1 q0) :
    Submodule.span K {d.a,d.E d.a,d.E (d.E d.a)}=⊤ := by
  let S:=Submodule.span K {d.a,d.E d.a,d.E (d.E d.a)}
  have ha : d.a∈S := Submodule.subset_span (by simp)
  have he : d.E d.a∈S := Submodule.subset_span (by simp)
  have hee : d.E (d.E d.a)∈S := Submodule.subset_span (by simp)
  have heee : d.E (d.E (d.E d.a))∈S := by
    have hh:=quotient_cubic d q2 q1 q0 hc
    have hEq : d.E (d.E (d.E d.a))=
        -(q2 • d.E (d.E d.a)+q1 • d.E d.a+q0 • d.a) := by
      apply eq_neg_iff_add_eq_zero.mpr
      calc
        _=d.E (d.E (d.E d.a))+q2 • d.E (d.E d.a)+q1 • d.E d.a+q0 • d.a := by module
        _=0 := hh
    rw [hEq]
    exact S.neg_mem (S.add_mem (S.add_mem (S.smul_mem _ hee) (S.smul_mem _ he)) (S.smul_mem _ ha))
  have hstable : ∀x∈S,d.E x∈S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with rfl|rfl|rfl
      · exact he
      · exact hee
      · exact heee
    | zero => simpa using S.zero_mem
    | add x y hx hy ihx ihy => simpa only [map_add] using S.add_mem ihx ihy
    | smul r x hx ih => simpa only [map_smul] using S.smul_mem r ih
  let proj : Space K U W →ₗ[K] U :=
    {toFun:=fun x=>x.2.1,map_add':=fun _ _=>rfl,map_smul':=fun _ _=>rfl}
  let T:=S.comap proj
  have heT:e∈T := by exact S.zero_mem
  have hclosed : ∀x∈T,∀y∈T,m x y∈T := by
    intro x hx y hy
    change x.2.1∈S at hx
    change y.2.1∈S at hy
    change (m x y).2.1∈S
    rw [h]
    exact S.add_mem (S.add_mem (S.smul_mem _ ha)
      (S.smul_mem _ (hstable _ hy))) (S.smul_mem _ (hstable _ hx))
  have ht:=hg T heT hclosed
  apply top_unique
  intro u _
  have hu : (0,u,0)∈T := by rw [ht]; exact Submodule.mem_top
  exact hu

def obs (B:Matrix (Fin 3) (Fin 3) K) (x y r s:K) :
    Matrix (Fin 3) (Fin 3) K :=
  pencil x y*pencil x y*B*pencil x y+
  pencil x y*B*pencil x y*pencil x y+
  pencil x y*pencil x y*pencil r s

theorem obstruction_10 (B:Matrix (Fin 3) (Fin 3) K) (r s:K)
    (h:obs B 1 0 r s=0) : s=0 := by
  have h1:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M 1 2) h
  have h2:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M 0 1) h
  have hr : obs B 1 0 r s 1 2=B 2 0 := by
    simp only [obs,pencil,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
    simp <;> ring
  have hc : obs B 1 0 r s 0 1= -B 2 0-s := by
    simp only [obs,pencil,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
    simp <;> ring
  rw [hr,Matrix.zero_apply] at h1
  rw [hc,h1,neg_zero,zero_sub,Matrix.zero_apply] at h2
  exact neg_eq_zero.mp h2

theorem obstruction_01 (B:Matrix (Fin 3) (Fin 3) K) (r s:K)
    (h:obs B 0 1 r s=0) : r=0 := by
  have h1:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M 1 0) h
  have h2:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M 2 1) h
  have hr : obs B 0 1 r s 1 0=B 0 2 := by
    simp only [obs,pencil,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
    simp <;> ring
  have hc : obs B 0 1 r s 2 1=B 0 2+r := by
    simp only [obs,pencil,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
    simp <;> ring
  rw [hr,Matrix.zero_apply] at h1
  rw [hc,h1,zero_add,Matrix.zero_apply] at h2
  exact h2

theorem obstruction_11 (B:Matrix (Fin 3) (Fin 3) K) (r s:K)
    (h:obs B 1 1 r s=0) : r=s := by
  have h1:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M 1 0) h
  have h2:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M 0 1) h
  have hr : obs B 1 1 r s 1 0=B 0 0+B 0 2-B 2 0-B 2 2 := by
    simp only [obs,pencil,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
    simp <;> ring
  have hc : obs B 1 1 r s 0 1=
      B 0 0+B 0 2-B 2 0-B 2 2+(r-s) := by
    simp only [obs,pencil,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ]
    simp <;> ring
  rw [hr,Matrix.zero_apply] at h1
  rw [hc,h1,zero_add,Matrix.zero_apply] at h2
  exact sub_eq_zero.mp h2

/-- Surjective pencil parameters are not assumed to be the whole U.
The three coefficient tests force E to induce a scalar on parameter
space, including when U has a nonzero kernel. -/
theorem parameter_scalar (B:Matrix (Fin 3) (Fin 3) K)
    (E:Module.End K U) (l:U →ₗ[K] X K) (hl:Function.Surjective l)
    (h:∀u,obs B (l u 0) (l u 1) (l (E u) 0) (l (E u) 1)=0) :
    ∃c:K,∀u,l (E u)=c • l u := by
  obtain ⟨u₁,hu₁⟩:=hl ![1,0]
  obtain ⟨u₂,hu₂⟩:=hl ![0,1]
  have h₁ : l (E u₁) 1=0 := by
    apply obstruction_10 B (l (E u₁) 0)
    simpa [hu₁] using h u₁
  have h₂ : l (E u₂) 0=0 := by
    apply obstruction_01 B _ (l (E u₂) 1)
    simpa [hu₂] using h u₂
  have h₁₂ : l (E u₁) 0=l (E u₂) 1 := by
    have hh:=h (u₁+u₂)
    simp [map_add,hu₁,hu₂,Pi.add_apply,h₁,h₂] at hh
    exact obstruction_11 B _ _ hh
  have hk : ∀v,l v=0 → l (E v)=0 := by
    intro v hv
    have ha:=h (u₁+v)
    have hb:=h (u₂+v)
    have ha' : l (E v) 1=0 := by
      have hh:=obstruction_10 B (l (E (u₁+v)) 0) (l (E (u₁+v)) 1)
        (by simpa [map_add,hu₁,hv] using ha)
      simpa [map_add,Pi.add_apply,h₁] using hh
    have hb' : l (E v) 0=0 := by
      have hh:=obstruction_01 B (l (E (u₂+v)) 0) (l (E (u₂+v)) 1)
        (by simpa [map_add,hu₂,hv] using hb)
      simpa [map_add,Pi.add_apply,h₂] using hh
    funext i; fin_cases i <;> simp [ha',hb']
  refine ⟨l (E u₁) 0,?_⟩
  intro u
  let v:=u-(l u 0) • u₁-(l u 1) • u₂
  have hv:l v=0 := by
    funext i
    fin_cases i <;> simp [v,map_sub,map_smul,hu₁,hu₂,Pi.sub_apply,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail]
  have hh:=hk v hv
  funext i
  have hp:=congrFun hh i
  fin_cases i <;> simp [v,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,h₁,h₂,h₁₂] at hp ⊢ <;>
    linear_combination hp

/-- A cyclic quotient cannot map onto a two-dimensional scalar quotient. -/
theorem no_scalar_cyclic (E:Module.End K U) (a:U)
    (hspan:Submodule.span K {a,E a,E (E a)}=⊤)
    (l:U →ₗ[K] X K) (hl:Function.Surjective l)
    (h:∃c:K,∀u,l (E u)=c • l u) : False := by
  obtain ⟨c,hc⟩:=h
  let S:=Submodule.span K {l a}
  have ha:l a∈S := Submodule.subset_span (by simp)
  have h₁:l (E a)∈S := by rw [hc]; exact S.smul_mem _ ha
  have h₂:l (E (E a))∈S := by rw [hc]; exact S.smul_mem _ h₁
  have ht : Submodule.span K {a,E a,E (E a)}≤S.comap l := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ha
    · exact h₁
    · exact h₂
  rw [hspan] at ht
  have hs:S=⊤ := by
    apply top_unique
    intro z _
    obtain ⟨u,rfl⟩:=hl z
    exact ht Submodule.mem_top
  have hd:Module.finrank K S≤1 := by
    classical
    simpa [S] using (finrank_span_le_card (R:=K) ({l a}:Set (X K)))
  rw [hs,finrank_top,Module.finrank_fintype_fun_eq_card] at hd
  norm_num at hd

#print axioms quotient_cubic
#print axioms cyclic_three
#print axioms parameter_scalar
#print axioms no_scalar_cyclic
end RankFiveCyclicPencil
