import RankFiveQ1IdempotentWitness

noncomputable section
namespace RankFiveQ1IdempotentLower
open MvPolynomial RankFivePlenaryDegree RankFiveQ1AmbientDegree
open RankFiveQ1IdempotentWitness
open scoped BigOperators
variable {n:ℕ}

def onLine (t:ℚ):Fin 1 ⊕ Fin n→ℚ:=Sum.elim (fun _=>t) (fun _=>0)
def delta3 (p:P ℚ 1 n):ℚ:=
  eval (onLine 3) p-3*eval (onLine 2) p+3*eval (onLine 1) p-eval (onLine 0) p

/-- Every genuine quadratic polynomial restricts to a quadratic on the
input line; the third finite difference is zero.  Proof uses native
support monomials, so this is independent of coordinate basis. -/
theorem quadratic_delta_zero (p:P ℚ 1 n)(hp:p.totalDegree≤2):delta3 p=0:=by
  classical
  have hmon (d:(Fin 1 ⊕ Fin n)→₀ℕ)(hd:d∈p.support):delta3 (monomial d (p.coeff d))=0:=by
    by_cases hw:∃j:Fin n,d (Sum.inr j)≠0
    · obtain ⟨j,hj⟩:=hw
      have hz(t:ℚ):eval (onLine t) (monomial d (p.coeff d))=0:=by
        rw [eval_monomial,Finsupp.prod]
        have hmem:Sum.inr j∈d.support:=Finsupp.mem_support_iff.mpr hj
        have hprod:∏i∈d.support,(onLine t i)^d i=0:=
          Finset.prod_eq_zero hmem (by simp [onLine,hj])
        rw [hprod,mul_zero]
      simp [delta3,hz]
    · have he:d=Finsupp.single (Sum.inl (0:Fin 1)) (d (Sum.inl 0)):=by
        ext i
        rcases i with i|i
        · have hi:i=0:=Subsingleton.elim _ _
          subst i; simp
        · have hi:d (Sum.inr i)=0:=not_ne_iff.mp (fun h=>hw ⟨i,h⟩)
          simp [hi]
      have hdeg: d (Sum.inl (0:Fin 1))≤2:=by
        have hh: (d.sum fun _ e=>e)≤2:=(le_totalDegree hd).trans hp
        have es:(d.sum fun _ e=>e)=d (Sum.inl (0:Fin 1)):=by
          nth_rw 1 [he]
          simp [Finsupp.sum_single_index]
        rwa [es] at hh
      let e:=d (Sum.inl (0:Fin 1))
      have hcoe:∀t:ℚ,eval (onLine t) (monomial d (p.coeff d))=(p.coeff d)*t^e:=by
        intro t
        rw [eval_monomial]
        have hprod:d.prod (fun i k=>onLine t i ^ k)=t^e:=by
          rw [he]
          simp [e,onLine,Finsupp.prod_single_index]
        rw [hprod]
      have he3:e≤2:=hdeg
      unfold delta3
      rw [hcoe,hcoe,hcoe,hcoe]
      interval_cases e <;> ring
  have hsum:∑d∈p.support,delta3 (monomial d (p.coeff d))=0:=
    Finset.sum_eq_zero fun d hd=>hmon d hd
  have he(t:ℚ):∑d∈p.support,eval (onLine t) (monomial d (p.coeff d))=eval (onLine t) p:=by
    rw [←MvPolynomial.eval_sum,←p.as_sum]
  unfold delta3 at hsum ⊢
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,he] at hsum
  exact hsum

/-- Actual repeated squares of the original rational table, no chosen
coordinate witness polynomial here. The third difference is 24. -/
theorem actual_line_delta :
    (ambientPlenary m (E+(3:ℚ) • N) 2) 3-
    3*(ambientPlenary m (E+(2:ℚ) • N) 2) 3+
    3*(ambientPlenary m (E+(1:ℚ) • N) 2) 3-
    (ambientPlenary m (E+(0:ℚ) • N) 2) 3=24 := by
  rw [actual_line,actual_line,actual_line,actual_line]
  norm_num
/-- No change of basis on W can make all weight-one coordinates quadratic.
Indeed, any putative quadratic coordinate family gives a quadratic literal
w2-coordinate on the fixed line E+t N, contradicting 24≠0. -/
theorem no_quadratic_any_basis
    (B:Module.Basis (Fin (Module.finrank ℚ Sflat)) ℚ Sflat)
    (f:P ℚ 1 (Module.finrank ℚ Sflat))
    (g:Fin (Module.finrank ℚ Sflat)→P ℚ 1 (Module.finrank ℚ Sflat))
    (hd:∀i,(g i).totalDegree≤2)
    (h:∀u:ℚ,∀w:Sflat,
      let η:Fin 1 ⊕ Fin (Module.finrank ℚ Sflat)→ℚ:=Sum.elim (fun _=>u) (B.equivFun w)
      ambientPlenary m (E+u • N+w.1) 2=
        E+eval η f • N+∑i,eval η (g i) • (B i).1):False:=by
  let q:P ℚ 1 (Module.finrank ℚ Sflat):=∑i,C ((B i).1 3)*g i
  have hq:q.totalDegree≤2:=by
    apply totalDegree_finsetSum_le
    intro i _
    exact deg_const_mul_le _ (hd i)
  have he(u:ℚ):eval (onLine u) q=(ambientPlenary m (E+u • N) 2) 3:=by
    have hh:=congrArg (fun x:V=>x 3) (h u 0)
    change (ambientPlenary m (E+u • N+(0:Sflat).1) 2) 3=
      (E+eval (Sum.elim (fun _=>u) (B.equivFun 0)) f • N+
        ∑i,eval (Sum.elim (fun _=>u) (B.equivFun 0)) (g i) • (B i).1) 3 at hh
    simp only [Submodule.coe_zero,add_zero,map_zero] at hh
    change (ambientPlenary m (E+u • N) 2) 3=
      (E+eval (onLine u) f • N+∑i,eval (onLine u) (g i) • (B i).1) 3 at hh
    simp [q,MvPolynomial.eval_sum,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,E,N,b] at hh ⊢
    rw [hh]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hz:=quadratic_delta_zero q hq
  unfold delta3 at hz
  rw [he,he,he,he,actual_line_delta] at hz
  norm_num at hz

#print axioms quadratic_delta_zero
#print axioms actual_line_delta
#print axioms no_quadratic_any_basis
end RankFiveQ1IdempotentLower
