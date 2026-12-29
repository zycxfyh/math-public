import RankFiveSuttles
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace RankFiveNil3
open scoped Matrix
variable {K:Type*} [Field K]
abbrev M3 (K:Type*) := Matrix (Fin 3) (Fin 3) K
def J : M3 K := !![0,1,0;0,0,1;0,0,0]
def L : M3 K := !![0,0,0;1,0,0;0,-1,0]
def mixed1 (X Y:M3 K) := X*X*Y+X*Y*X+Y*X*X
def mixed2 (X Y:M3 K) := X*Y*Y+Y*X*Y+Y*Y*X

/-- The two mixed cube coefficients follow from just ±, independent of
trace, determinant, field cardinality or characteristic three. -/
theorem mixed_zero (X Y:M3 K) (hTwo:(2:K)≠0)
    (hx:X*X*X=0) (hy:Y*Y*Y=0)
    (hp:(X+Y)*(X+Y)*(X+Y)=0) (hm:(X-Y)*(X-Y)*(X-Y)=0) :
    mixed1 X Y=0 ∧ mixed2 X Y=0 := by
  have hp' : mixed1 X Y+mixed2 X Y=0 := by
    calc
      _=(X+Y)*(X+Y)*(X+Y)-X*X*X-Y*Y*Y := by unfold mixed1 mixed2; noncomm_ring
      _=0 := by rw [hp,hx,hy]; simp
  have hm' : -(mixed1 X Y)+mixed2 X Y=0 := by
    calc
      _=(X-Y)*(X-Y)*(X-Y)-X*X*X+Y*Y*Y := by unfold mixed1 mixed2; noncomm_ring
      _=0 := by rw [hm,hx,hy]; simp
  have h1 : (2:K) • mixed1 X Y=0 := by
    calc
      _=(mixed1 X Y+mixed2 X Y)-(-(mixed1 X Y)+mixed2 X Y) := by module
      _=0 := by rw [hp',hm',sub_zero]
  have h1':mixed1 X Y=0 := (smul_eq_zero.mp h1).resolve_left hTwo
  exact ⟨h1',by simpa [h1'] using hp'⟩

theorem Jcube : (J:M3 K)*J*J=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [J,Matrix.mul_apply,Fin.sum_univ_succ] <;> simp
theorem Lcube : (L:M3 K)*L*L=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [L,Matrix.mul_apply,Fin.sum_univ_succ] <;> simp

theorem J_entries (X:M3 K) (h:mixed1 J X=0) :
    X 2 0=0 ∧ X 2 1= -X 1 0 ∧ X 0 0+X 1 1+X 2 2=0 := by
  have h0:mixed1 J X 0 0=X 2 0 := by
    simp only [mixed1,J,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ]
    simp <;> ring
  have h1:mixed1 J X 0 1=X 2 1+X 1 0 := by
    simp only [mixed1,J,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ]
    simp <;> ring
  have h2:mixed1 J X 0 2=X 0 0+X 1 1+X 2 2 := by
    simp only [mixed1,J,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ]
    simp <;> ring
  rw [h,Matrix.zero_apply] at h0 h1 h2
  exact ⟨h0.symm,eq_neg_iff_add_eq_zero.mpr h1.symm,h2.symm⟩

theorem J_equal_diag (X:M3 K) (h1:mixed1 J X=0) (h2:mixed2 J X=0)
    (hf:X 1 0≠0) : X 0 0=X 2 2 := by
  obtain ⟨h20,h21,ht⟩:=J_entries X h1
  have he:mixed2 J X 0 0=X 1 0*(2*X 0 0+X 1 1) := by
    simp only [mixed2,J,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ]
    simp [h20,h21] <;> ring
  rw [h2,Matrix.zero_apply] at he
  have hh:2*X 0 0+X 1 1=0 := (mul_eq_zero.mp he.symm).resolve_left hf
  linear_combination hh-ht

theorem normalized_cube (d b c f g:K) :
    let X:M3 K:=!![d,b,c;f,-2*d,g;0,-f,d]
    (X*X*X) 1 0=f*(3*d^2+f*(b-g)) ∧ (X*X*X) 0 0=d^3-f^2*c := by
  dsimp
  constructor <;> simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;> simp <;> ring

theorem L_entries (Y:M3 K) (h:mixed1 L Y=0) : Y 0 2=0 ∧ Y 0 1=Y 1 2 := by
  have h0:mixed1 L Y 0 0= -Y 0 2 := by
    simp only [mixed1,L,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ]
    simp <;> ring
  have h1:mixed1 L Y 1 0=Y 0 1-Y 1 2 := by
    simp only [mixed1,L,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ]
    simp <;> ring
  rw [h,Matrix.zero_apply] at h0 h1
  exact ⟨neg_eq_zero.mp h0.symm,sub_eq_zero.mp h1.symm⟩

def StrictUpper (X:M3 K) : Prop :=
  X 0 0=0 ∧ X 1 1=0 ∧ X 2 2=0 ∧
  X 1 0=0 ∧ X 2 0=0 ∧ X 2 1=0

theorem strict_if_lower_zero (X:M3 K) (h:mixed1 J X=0) (hc:X*X*X=0)
    (hf:X 1 0=0) : StrictUpper X := by
  obtain ⟨h20,h21,ht⟩:=J_entries X h
  have h21':X 2 1=0 := by simp [h21,hf]
  have hdiag (i:Fin 3) : (X*X*X) i i=(X i i)^3 := by
    fin_cases i <;> simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;>
      simp [h20,h21',hf] <;> ring
  have hd (i:Fin 3) : X i i=0 := by
    have hh:=hdiag i
    rw [hc,Matrix.zero_apply] at hh
    exact eq_zero_of_pow_eq_zero hh.symm
  exact ⟨hd 0,hd 1,hd 2,hf,h20,h21'⟩

/-- Explicit unipotent similarity centralising J. -/
def P (s:K) : M3 K := !![1,s,0;0,1,s;0,0,1]
def Pi (s:K) : M3 K := !![1,-s,s^2;0,1,-s;0,0,1]
theorem P_inverse (s:K) : P s*Pi s=1 ∧ Pi s*P s=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [P,Pi,Matrix.mul_apply,Fin.sum_univ_succ] <;> simp <;> ring

theorem P_fixes_J (s:K) : P s*J*Pi s=J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [P,Pi,J,Matrix.mul_apply,Fin.sum_univ_succ] <;> simp <;> ring

theorem conjugate_cube (s:K) (X:M3 K) (h:X*X*X=0) :
    let Y:=P s*X*Pi s
    Y*Y*Y=0 := by
  dsimp
  have hi:Pi s*P s=1:=(P_inverse s).2
  calc
    _=P s*X*(Pi s*P s)*X*(Pi s*P s)*X*Pi s := by noncomm_ring
    _=0 := by rw [hi]; simp only [mul_one]; rw [show P s*X*X*X=P s*(X*X*X) by simp [mul_assoc],h,mul_zero,zero_mul]

theorem conjugate_pivot (s:K) (X:M3 K) (h20:X 2 0=0) :
    (P s*X*Pi s) 0 0=X 0 0+s*X 1 0 ∧
    (P s*X*Pi s) 1 0=X 1 0 := by
  constructor <;> simp only [P,Pi,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    simp [h20] <;> ring

/-- If the nilpotent space contains J and L, each member already has
the two-dimensional pencil shape. This closes the nontriangular
normal-form argument without assuming an external classification. -/
theorem span_of_JL (S:Submodule K (M3 K)) (hS:∀X∈S,X*X*X=0)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) (hJ:J∈S) (hL:L∈S) :
    ∀Y∈S, ∃b f:K,Y=b • J+f • L := by
  intro Y hy
  have hj:=mixed_zero J Y hTwo (hS _ hJ) (hS _ hy)
    (hS _ (S.add_mem hJ hy)) (hS _ (S.sub_mem hJ hy))
  have hl:=mixed_zero L Y hTwo (hS _ hL) (hS _ hy)
    (hS _ (S.add_mem hL hy)) (hS _ (S.sub_mem hL hy))
  obtain ⟨h20,h21,ht⟩:=J_entries Y hj.1
  obtain ⟨h02,h01⟩:=L_entries Y hl.1
  have hd:Y 0 0=Y 2 2 := by
    by_cases hf:Y 1 0=0
    · have hZ:=S.add_mem hL hy
      have hz:=mixed_zero J (L+Y) hTwo (hS _ hJ) (hS _ hZ)
          (hS _ (S.add_mem hJ hZ)) (hS _ (S.sub_mem hJ hZ))
      have he:=J_equal_diag (L+Y) hz.1 hz.2 (by simp [L,hf])
      simpa [L,Matrix.add_apply] using he
    · exact J_equal_diag Y hj.1 hj.2 hf
  have h11:Y 1 1= -2*Y 0 0 := by linear_combination ht+hd
  have hz:Y=!![Y 0 0,Y 0 1,Y 0 2;Y 1 0,-2*Y 0 0,Y 1 2;0,-Y 1 0,Y 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h20,h21,h11,hd]
  have hh:=normalized_cube (Y 0 0) (Y 0 1) (Y 0 2) (Y 1 0) (Y 1 2)
  dsimp at hh
  rw [←hz,hS Y hy,Matrix.zero_apply,Matrix.zero_apply,h02, mul_zero,sub_zero] at hh
  have hzero:Y 0 0=0 := eq_zero_of_pow_eq_zero hh.2.symm
  refine ⟨Y 0 1,Y 1 0,?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [J,L,hzero,h11,h20,h21,h02,h01,←hd]

#print axioms mixed_zero
#print axioms J_entries
#print axioms J_equal_diag
#print axioms normalized_cube
#print axioms strict_if_lower_zero
#print axioms P_inverse
#print axioms conjugate_cube
#print axioms conjugate_pivot
#print axioms span_of_JL
/-- The entire family is transported by the same invertible matrix,
not separately triangularized member by member. -/
def conjLinear (s:K) : M3 K →ₗ[K] M3 K where
  toFun X:=P s*X*Pi s
  map_add' X Y := by simp [mul_add,add_mul]
  map_smul' c X := by simp [Algebra.mul_smul_comm,Algebra.smul_mul_assoc]

theorem classification_at_J (S:Submodule K (M3 K)) (hS:∀X∈S,X*X*X=0)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0) (hJ:J∈S) :
    (∀X∈S,StrictUpper X) ∨
    ∃s:K, S.map (conjLinear s)=Submodule.span K {J,L} := by
  by_cases hlow:∀X∈S,X 1 0=0
  · left
    intro X hx
    have hmix:=mixed_zero J X hTwo (hS _ hJ) (hS _ hx)
      (hS _ (S.add_mem hJ hx)) (hS _ (S.sub_mem hJ hx))
    exact strict_if_lower_zero X hmix.1 (hS _ hx) (hlow X hx)
  · right
    push_neg at hlow
    obtain ⟨X,hx,hf⟩:=hlow
    let s:K:= -X 0 0/X 1 0
    let S':=S.map (conjLinear s)
    let Y:=conjLinear s X
    have hS':∀Z∈S',Z*Z*Z=0 := by
      rintro Z ⟨x,hx,rfl⟩
      exact conjugate_cube s x (hS x hx)
    have hJ':J∈S' := ⟨J,hJ,P_fixes_J s⟩
    have hY:Y∈S' := ⟨X,hx,rfl⟩
    have hm:=mixed_zero J X hTwo (hS _ hJ) (hS _ hx)
      (hS _ (S.add_mem hJ hx)) (hS _ (S.sub_mem hJ hx))
    have hp:=conjugate_pivot s X (J_entries X hm.1).1
    have hY0:Y 0 0=0 := by
      change (P s*X*Pi s) 0 0=0
      rw [hp.1]
      dsimp [s]
      field_simp <;> ring
    have hYf:Y 1 0≠0 := by
      change (P s*X*Pi s) 1 0≠0
      rw [hp.2]
      exact hf
    have hmy:=mixed_zero J Y hTwo (hS' _ hJ') (hS' _ hY)
      (hS' _ (S'.add_mem hJ' hY)) (hS' _ (S'.sub_mem hJ' hY))
    obtain ⟨h20,h21,ht⟩:=J_entries Y hmy.1
    have hd:=J_equal_diag Y hmy.1 hmy.2 hYf
    have h22:Y 2 2=0 := hd.symm.trans hY0
    have h11:Y 1 1=0 := by simpa [hY0,h22] using ht
    have hz:Y=!![0,Y 0 1,Y 0 2;Y 1 0,-2*0,Y 1 2;0,-Y 1 0,0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h20,h21,hY0,h22,h11]
    have hh:=normalized_cube (0:K) (Y 0 1) (Y 0 2) (Y 1 0) (Y 1 2)
    dsimp at hh
    rw [←hz,hS' Y hY] at hh
    simp only [Matrix.zero_apply,zero_pow (by decide : (2:ℕ)≠0),
      zero_pow (by decide : (3:ℕ)≠0),mul_zero,zero_add,zero_sub] at hh
    have hb : Y 0 1=Y 1 2 := by
      have hh1: Y 1 0*(Y 1 0*(Y 0 1-Y 1 2))=0:=hh.1.symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hh1).resolve_left hYf)).resolve_left hYf)
    have hc : Y 0 2=0 := by
      have hh2:(Y 1 0)^2*Y 0 2=0 := neg_eq_zero.mp hh.2.symm
      exact (mul_eq_zero.mp hh2).resolve_left (pow_ne_zero _ hYf)
    have heq:Y=(Y 0 1) • J+(Y 1 0) • L := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J,L,h20,h21,hY0,h22,h11,hb,hc]
    have hL':L∈S' := by
      have hh:=S'.smul_mem (Y 1 0)⁻¹ (S'.sub_mem hY (S'.smul_mem (Y 0 1) hJ'))
      have hdiff:Y-(Y 0 1) • J=(Y 1 0) • L := by
        calc
          _=(Y 0 1) • J+(Y 1 0) • L-(Y 0 1) • J := by rw [←heq]
          _=_ := by abel
      rw [hdiff,smul_smul,inv_mul_cancel₀ hYf,one_smul] at hh
      exact hh
    refine ⟨s,?_⟩
    change S'=Submodule.span K {J,L}
    apply le_antisymm
    · intro Z hZ
      obtain ⟨b,f,rfl⟩:=span_of_JL S' hS' hTwo hThree hJ' hL' Z hZ
      exact (Submodule.span K {J,L}).add_mem
        ((Submodule.span K {J,L}).smul_mem b (Submodule.subset_span (by simp)))
        ((Submodule.span K {J,L}).smul_mem f (Submodule.subset_span (by simp)))
    · apply Submodule.span_le.mpr
      intro Z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl
      · exact hJ'
      · exact hL'

#print axioms classification_at_J

end RankFiveNil3
