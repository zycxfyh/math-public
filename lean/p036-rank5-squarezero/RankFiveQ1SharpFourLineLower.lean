import RankFiveQ1SharpFourWitnessBridge

noncomputable section
namespace RankFiveQ1SharpFourLineLower
open MvPolynomial RankFivePlenaryDegree RankFiveQ1AmbientDegree
open RankFiveSharpFourWitness RankFiveQ1SharpFourWitnessBridge
open scoped BigOperators
variable {n:ℕ}

def onLine (t:ℚ):Fin 1 ⊕ Fin n→ℚ:=Sum.elim (fun _=>t) (fun _=>0)
def delta4 (p:P ℚ 1 n):ℚ:=
  eval (onLine 4) p-4*eval (onLine 3) p+6*eval (onLine 2) p-4*eval (onLine 1) p+eval (onLine 0) p

/-- Every genuine cubic polynomial restricts to a cubic on the
input line; the fourth finite difference is zero.  Proof uses native
support monomials, so this is independent of coordinate basis. -/
theorem cubic_delta_zero (p:P ℚ 1 n)(hp:p.totalDegree≤3):delta4 p=0:=by
  classical
  have hmon (d:(Fin 1 ⊕ Fin n)→₀ℕ)(hd:d∈p.support):delta4 (monomial d (p.coeff d))=0:=by
    by_cases hw:∃j:Fin n,d (Sum.inr j)≠0
    · obtain ⟨j,hj⟩:=hw
      have hz(t:ℚ):eval (onLine t) (monomial d (p.coeff d))=0:=by
        rw [eval_monomial,Finsupp.prod]
        have hmem:Sum.inr j∈d.support:=Finsupp.mem_support_iff.mpr hj
        have hprod:∏i∈d.support,(onLine t i)^d i=0:=
          Finset.prod_eq_zero hmem (by simp [onLine,hj])
        rw [hprod,mul_zero]
      simp [delta4,hz]
    · have he:d=Finsupp.single (Sum.inl (0:Fin 1)) (d (Sum.inl 0)):=by
        ext i
        rcases i with i|i
        · have hi:i=0:=Subsingleton.elim _ _
          subst i; simp
        · have hi:d (Sum.inr i)=0:=not_ne_iff.mp (fun h=>hw ⟨i,h⟩)
          simp [hi]
      have hdeg: d (Sum.inl (0:Fin 1))≤3:=by
        have hh: (d.sum fun _ e=>e)≤3:=(le_totalDegree hd).trans hp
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
      have he3:e≤3:=hdeg
      unfold delta4
      rw [hcoe,hcoe,hcoe,hcoe,hcoe]
      interval_cases e <;> ring
  have hsum:∑d∈p.support,delta4 (monomial d (p.coeff d))=0:=
    Finset.sum_eq_zero fun d hd=>hmon d hd
  have he(t:ℚ):∑d∈p.support,eval (onLine t) (monomial d (p.coeff d))=eval (onLine t) p:=by
    rw [←MvPolynomial.eval_sum,←p.as_sum]
  unfold delta4 at hsum ⊢
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,he] at hsum
  exact hsum

/-- Actual repeated squares of the original rational table, no chosen
coordinate witness polynomial here. The fourth difference is 96. -/
theorem actual_line_delta :
    (ambientPlenary m (b 0+(4:ℚ) • b 1) 3) 7-
    4*(ambientPlenary m (b 0+(3:ℚ) • b 1) 3) 7+
    6*(ambientPlenary m (b 0+(2:ℚ) • b 1) 3) 7-
    4*(ambientPlenary m (b 0+(1:ℚ) • b 1) 3) 7+
    (ambientPlenary m (b 0+(0:ℚ) • b 1) 3) 7=96 := by
  norm_num [ambientPlenary,m_apply,prod,b,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail]

/-- No change of basis on W can make all weight-one coordinates cubic.
Indeed, any putative cubic coordinate family gives a cubic literal
z-coordinate on the fixed line e+t n, contradicting 96≠0. -/
theorem no_cubic_any_basis
    (B:Module.Basis (Fin (Module.finrank ℚ Sflat)) ℚ Sflat)
    (f:P ℚ 1 (Module.finrank ℚ Sflat))
    (g:Fin (Module.finrank ℚ Sflat)→P ℚ 1 (Module.finrank ℚ Sflat))
    (hd:∀i,(g i).totalDegree≤3)
    (h:∀u:ℚ,∀w:Sflat,
      let η:Fin 1 ⊕ Fin (Module.finrank ℚ Sflat)→ℚ:=Sum.elim (fun _=>u) (B.equivFun w)
      ambientPlenary m (b 0+u • b 1+w.1) 3=
        b 0+eval η f • b 1+∑i,eval η (g i) • (B i).1):False:=by
  let q:P ℚ 1 (Module.finrank ℚ Sflat):=∑i,C ((B i).1 7)*g i
  have hq:q.totalDegree≤3:=by
    apply totalDegree_finsetSum_le
    intro i _
    exact deg_const_mul_le _ (hd i)
  have he(u:ℚ):eval (onLine u) q=(ambientPlenary m (b 0+u • b 1) 3) 7:=by
    have hh:=congrArg (fun x:V=>x 7) (h u 0)
    change (ambientPlenary m (b 0+u • b 1+(0:Sflat).1) 3) 7=
      (b 0+eval (Sum.elim (fun _=>u) (B.equivFun 0)) f • b 1+
        ∑i,eval (Sum.elim (fun _=>u) (B.equivFun 0)) (g i) • (B i).1) 7 at hh
    simp only [Submodule.coe_zero,add_zero,map_zero] at hh
    change (ambientPlenary m (b 0+u • b 1) 3) 7=
      (b 0+eval (onLine u) f • b 1+∑i,eval (onLine u) (g i) • (B i).1) 7 at hh
    simp [q,MvPolynomial.eval_sum,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,b] at hh ⊢
    rw [hh]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hz:=cubic_delta_zero q hq
  unfold delta4 at hz
  rw [he,he,he,he,he,actual_line_delta] at hz
  norm_num at hz

#print axioms cubic_delta_zero
#print axioms actual_line_delta
#print axioms no_cubic_any_basis
end RankFiveQ1SharpFourLineLower
