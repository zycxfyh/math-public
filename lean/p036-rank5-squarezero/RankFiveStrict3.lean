import RankFiveNil3
import RankFiveCyclicPencil
import RankFiveCubicCoefficient

namespace RankFiveStrict3
open RankFiveNil3 RankFiveCubicCoefficient
variable {K U:Type*} [Field K] [AddCommGroup U] [Module K U]

def F (B:M3 K) (q2 q1 q0:K) := Q B q2 q1 q0*((2:K) • B-1)
def rem (B X Y Z:M3 K) (q2 q1:K) :=
  B*B*X+B*Y+Z+q2 • (B*X+Y)+q1 • X

theorem Fcomm (B:M3 K) (q2 q1 q0:K) : F B q2 q1 q0 * B = B*F B q2 q1 q0 := by
  simp only [F,Q,sub_eq_add_neg,add_mul,mul_add,mul_neg,neg_mul,one_mul,mul_one,
    Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_add,←mul_assoc] <;> module

theorem pivot_entries (B Z:M3 K) (hz:StrictUpper Z)
    (h:J*J*B*J+J*B*J*J+J*J*Z=0) :
    B 2 0=0 ∧ B 2 1= -B 1 0 := by
  obtain ⟨z00,z11,z22,z10,z20,z21⟩:=hz
  have h1:=congrArg (fun M:M3 K=>M 0 1) h
  have h2:=congrArg (fun M:M3 K=>M 0 2) h
  have hh1:((J*J*B*J+J*B*J*J+J*J*Z):M3 K) 0 1=B 2 0 := by
    simp only [J,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ]
    simp [z20,z21,z22] <;> ring
  have hh2:((J*J*B*J+J*B*J*J+J*J*Z):M3 K) 0 2=B 2 1+B 1 0 := by
    simp only [J,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ]
    simp [z20,z21,z22] <;> ring
  rw [hh1,Matrix.zero_apply] at h1
  rw [hh2,Matrix.zero_apply] at h2
  exact ⟨h1,eq_neg_iff_add_eq_zero.mpr h2⟩

theorem rem_col0 (B X Y Z:M3 K) (q2 q1:K)
    (hX:StrictUpper X) (hY:StrictUpper Y) (hZ:StrictUpper Z) (i:Fin 3) :
    rem B X Y Z q2 q1 i 0=0 := by
  rcases hX with ⟨x00,x11,x22,x10,x20,x21⟩
  rcases hY with ⟨y00,y11,y22,y10,y20,y21⟩
  rcases hZ with ⟨z00,z11,z22,z10,z20,z21⟩
  simp only [rem,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Fin.sum_univ_succ]
  fin_cases i <;> simp [x00,x10,x20,y00,y10,y20,z00,z10,z20]

/-- Three cyclic column coordinates suffice; no determinant or
characteristic polynomial argument. -/
theorem cyclic_col_matrix_zero (B C:M3 K) (hcomm:C*B=B*C)
    (hb20:B 2 0=0) (hb21:B 2 1= -B 1 0) (hf:B 1 0≠0)
    (h0:∀i,C i 0=0) : C=0 := by
  have h1:∀i,(C*B) i 0=0 := by
    intro i
    rw [hcomm]
    simp [Matrix.mul_apply,Fin.sum_univ_succ,h0]
  have h01:∀i,C i 1=0 := by
    intro i
    have hh:=h1 i
    simp [Matrix.mul_apply,Fin.sum_univ_succ,h0,hb20] at hh
    exact hh.resolve_right hf
  have h2:∀i,(C*B*B) i 0=0 := by
    intro i
    rw [hcomm,mul_assoc]
    simp [Matrix.mul_apply,Fin.sum_univ_succ,h1]
  have h02:∀i,C i 2=0 := by
    intro i
    have hh:=h2 i
    simp only [Matrix.mul_apply,Fin.sum_univ_succ] at hh
    simpa [h0,h01,hb20,hb21,hf] using hh
  ext i j
  fin_cases j <;> simp [h0,h01,h02]

/-- For strict upper X,Y,Z, the three entries in column 1 encode the
three cyclic coefficients without any basis determinant. -/
theorem rem_col1 (B X Y Z:M3 K) (q2 q1:K)
    (hX:StrictUpper X) (hY:StrictUpper Y) (hZ:StrictUpper Z)
    (hb20:B 2 0=0) (hb21:B 2 1= -B 1 0)
    (h:rem B X Y Z q2 q1=0) (hf:B 1 0≠0) :
    X 0 1=0 ∧ Y 0 1=0 ∧ Z 0 1=0 := by
  rcases hX with ⟨x00,x11,x22,x10,x20,x21⟩
  rcases hY with ⟨y00,y11,y22,y10,y20,y21⟩
  rcases hZ with ⟨z00,z11,z22,z10,z20,z21⟩
  have hx : rem B X Y Z q2 q1 2 1= -(B 1 0)^2*X 0 1 := by
    simp only [rem,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Fin.sum_univ_succ]
    simp [x11,x21,y11,y21,z21,hb20,hb21,smul_eq_mul] <;> ring <;> simp
  rw [h,Matrix.zero_apply] at hx
  have hx0:X 0 1=0 := (mul_eq_zero.mp hx.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hf))
  have hy : rem B X Y Z q2 q1 1 1=B 1 0*Y 0 1 := by
    simp only [rem,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Fin.sum_univ_succ]
    simp [hx0,x11,x21,y11,y21,z11,smul_eq_mul] <;> ring
  rw [h,Matrix.zero_apply] at hy
  have hy0:Y 0 1=0 := (mul_eq_zero.mp hy.symm).resolve_left hf
  have hz : rem B X Y Z q2 q1 0 1=Z 0 1 := by
    simp only [rem,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Fin.sum_univ_succ]
    simp [hx0,hy0,x11,x21,y11,y21,smul_eq_mul] <;> ring
  rw [h,Matrix.zero_apply] at hz
  exact ⟨hx0,hy0,hz.symm⟩

/-- The exact cubic relation at generator e and the coefficient at the
rank-two triangular direction together force the common ideal line. -/
theorem invariant_first_line (A:U →ₗ[K] M3 K) (E:Module.End K U) (a:U)
    (B:M3 K) (q2 q1 q0:K) (u0:U)
    (hJ:A u0=J) (hstrict:∀u,StrictUpper (A u))
    (hcyc:Submodule.span K {a,E a,E (E a)}=⊤)
    (hcoeff:A u0*A u0*B*A u0+A u0*B*A u0*A u0+A u0*A u0*A (E u0)=0)
    (hdelta:F B q2 q1 q0+rem B (A a) (A (E a)) (A (E (E a))) q2 q1=0) :
    B 2 0=0 ∧ B 1 0=0 := by
  rw [hJ] at hcoeff
  obtain ⟨hb20,hb21⟩:=pivot_entries B _ (hstrict _) hcoeff
  refine ⟨hb20,?_⟩
  by_contra hf
  have h0:∀i,F B q2 q1 q0 i 0=0 := by
    intro i
    have hh:=congrArg (fun M:M3 K=>M i 0) hdelta
    simp [Matrix.add_apply,rem_col0 B _ _ _ q2 q1 (hstrict _) (hstrict _) (hstrict _)] at hh
    exact hh
  have hF:=cyclic_col_matrix_zero B _ (Fcomm B q2 q1 q0) hb20 hb21 hf h0
  rw [hF,zero_add] at hdelta
  obtain ⟨ha,he,hee⟩:=rem_col1 B _ _ _ q2 q1 (hstrict _) (hstrict _) (hstrict _) hb20 hb21 hdelta hf
  let l : U →ₗ[K] K :=
    {toFun:=fun u=>A u 0 1,map_add':=by intro x y; simp [map_add,Matrix.add_apply],
      map_smul':=by intro c x; simp [map_smul,Matrix.smul_apply]}
  have hk : (Submodule.span K {a,E a,E (E a)})≤LinearMap.ker l := by
    apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ha
    · exact he
    · exact hee
  rw [hcyc] at hk
  have hu:l u0=0 := hk Submodule.mem_top
  change A u0 0 1=0 at hu
  rw [hJ] at hu
  exact (one_ne_zero : (1:K)≠0) (by simpa [J] using hu)

#print axioms Fcomm
#print axioms pivot_entries
#print axioms cyclic_col_matrix_zero
#print axioms rem_col1
#print axioms invariant_first_line
end RankFiveStrict3
