import RankFiveJordanChain
import RankFiveStrict3
import RankFiveCyclicPencil

namespace RankFiveRegular3
open RankFiveNil3 RankFiveCyclicPencil RankFiveSuttles
open RankFiveSuttlesBridge RankFiveStrict3
variable {K U W:Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

theorem conj_mul (s:K) (X Y:M3 K) :
    conjLinear s (X*Y)=conjLinear s X*conjLinear s Y := by
  change P s*(X*Y)*Pi s=(P s*X*Pi s)*(P s*Y*Pi s)
  calc
    _=P s*X*1*Y*Pi s := by noncomm_ring
    _=P s*X*(Pi s*P s)*Y*Pi s := by rw [(P_inverse s).2]
    _=_ := by noncomm_ring

def H:M3 K:=!![1,0,0;0,1,0;0,0,-1]
theorem Hsquare : (H:M3 K)*H=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [H,Matrix.mul_apply,Fin.sum_univ_succ] <;> simp
def signConj : M3 K →ₗ[K] M3 K where
  toFun X:=H*X*H
  map_add' X Y:=by simp [add_mul,mul_add]
  map_smul' c X:=by simp [Algebra.smul_mul_assoc,Algebra.mul_smul_comm]

theorem sign_mul (X Y:M3 K) :
    signConj (X*Y)=signConj X*signConj Y := by
  change H*(X*Y)*H=(H*X*H)*(H*Y*H)
  calc
    _=H*X*1*Y*H := by noncomm_ring
    _=H*X*(H*H)*Y*H := by rw [Hsquare]
    _=_ := by noncomm_ring

theorem signed_pencil (b f:K) : signConj (b • J+f • L)=pencil b f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [signConj,LinearMap.coe_mk,AddHom.coe_mk,H,J,L,pencil,Matrix.mul_apply,
      Matrix.add_apply,Matrix.smul_apply,Fin.sum_univ_succ] <;> simp [smul_eq_mul] <;> ring

/-- A nontriangular pencil range is impossible for a cyclic E, even if
dim U=3 or the pencil parameter map has a kernel. -/
theorem nontriangular_impossible (Am:U →ₗ[K] M3 K) (E:Module.End K U)
    (a:U) (Bm:M3 K) (s:K) (hTwo:(2:K)≠0) (hThree:(3:K)≠0)
    (hspan:(LinearMap.range Am).map (conjLinear s)=Submodule.span K {J,L})
    (hcycle:Submodule.span K {a,E a,E (E a)}=⊤)
    (hn:∀u,Am u*Am u*Am u=0)
    (hcoeff:∀u,Am u*Am u*Bm*Am u+Am u*Bm*Am u*Am u+Am u*Am u*Am (E u)=0) : False := by
  let S:=(LinearMap.range Am).map (conjLinear s)
  have hS:∀Y∈S,Y*Y*Y=0 := by
    rintro Y ⟨X,⟨u,rfl⟩,rfl⟩
    exact conjugate_cube s _ (hn u)
  have hJ:J∈S := by change J∈(LinearMap.range Am).map (conjLinear s); rw [hspan]; exact Submodule.subset_span (by simp)
  have hL:L∈S := by change L∈(LinearMap.range Am).map (conjLinear s); rw [hspan]; exact Submodule.subset_span (by simp)
  let l : U →ₗ[K] X K :=
    { toFun u := ![(conjLinear s (Am u)) 0 1,(conjLinear s (Am u)) 1 0]
      map_add' u v := by
        funext i; fin_cases i <;> simp [map_add,Matrix.add_apply]
      map_smul' c u := by
        funext i; fin_cases i <;> simp [map_smul,Matrix.smul_apply] }
  have hshape:∀u,conjLinear s (Am u)=(l u 0) • J+(l u 1) • L := by
    intro u
    have hu:conjLinear s (Am u)∈S:=⟨_,⟨u,rfl⟩,rfl⟩
    obtain ⟨b,f,he⟩:=span_of_JL S hS hTwo hThree hJ hL _ hu
    have h0:l u 0=b := by change (conjLinear s (Am u)) 0 1=b; rw [he]; simp [J,L]
    have h1:l u 1=f := by change (conjLinear s (Am u)) 1 0=f; rw [he]; simp [J,L]
    rw [h0,h1,he]
  obtain ⟨_,⟨uJ,rfl⟩,heJ⟩:=hJ
  obtain ⟨_,⟨uL,rfl⟩,heL⟩:=hL
  have hlJ:l uJ=![1,0] := by
    funext i; fin_cases i <;> simp [l,heJ,J]
  have hlL:l uL=![0,1] := by
    funext i; fin_cases i <;> simp [l,heL,L]
  have hl:Function.Surjective l := by
    intro x; refine ⟨x 0 • uJ+x 1 • uL,?_⟩
    rw [map_add,map_smul,map_smul,hlJ,hlL]
    funext i
    fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail]
  have hp:∀u,signConj (conjLinear s (Am u))=pencil (l u 0) (l u 1) := by
    intro u; rw [hshape,signed_pencil]
  have ho:∀u,obs (signConj (conjLinear s Bm)) (l u 0) (l u 1) (l (E u) 0) (l (E u) 1)=0 := by
    intro u
    have hh:=congrArg (fun X:M3 K=>signConj (conjLinear s X)) (hcoeff u)
    simpa only [map_add,map_zero,conj_mul,sign_mul,hp,obs] using hh
  exact no_scalar_cyclic E a hcycle l hl (parameter_scalar _ E l hl ho)

/-- If the pencil contains a regular Jordan block, the common line
exists in the actual native basis chosen by the Jordan chain theorem. -/
theorem regular_eigenline [FiniteDimensional K W]
    (E:Module.End K U) (a:U) (B:Module.End K W)
    (A:U →ₗ[K] Module.End K W) (q2 q1 q0:K)
    (hTwo:(2:K)≠0) (hThree:(3:K)≠0)
    (hd:Module.finrank K W≤3) (hn:∀u,A u^3=0)
    (hcycle:Submodule.span K {a,E a,E (E a)}=⊤)
    (hδ:∀u,deltaOp E a B A q2 q1 q0 u=0)
    (u0:U) (hreg:A u0 ^2≠0) :
    ∃w:W,w≠0 ∧ (∀u,A u w=0) ∧ ∃lam:K,B w=lam • w := by
  obtain ⟨b,hJ⟩:=RankFiveJordanChain.rank_two_basis (A u0) (hn u0) hreg hd
  let f:=LinearMap.toMatrixAlgEquiv b
  let Am:=f.toLinearMap.comp A
  let Bm:=f B
  have hnM:∀u,Am u*Am u*Am u=0 := by
    intro u
    have hh:=congrArg f (hn u)
    simpa [Am,pow_succ] using hh
  have hJM:Am u0=J:=hJ
  have hcoeff:∀u,Am u*Am u*Bm*Am u+Am u*Bm*Am u*Am u+Am u*Am u*Am (E u)=0 := by
    intro u
    have hcube:∀u,A u*A u*A u=0 := by intro u; simpa [pow_succ] using hn u
    have hh:=congrArg f (pencil_coefficient E a B A q2 q1 q0 hTwo hThree hδ hcube u)
    simpa [Am,Bm] using hh
  have hspan:=classification_at_J (LinearMap.range Am)
    (fun X ⟨u,hu⟩=>by rw [←hu]; exact hnM u) hTwo hThree ⟨u0,hJM⟩
  rcases hspan with hstrict|⟨s,hs⟩
  · have hstr:∀u,StrictUpper (Am u):=fun u=>hstrict _ ⟨u,rfl⟩
    have hδ0:=congrArg f (hδ 0)
    have hrem:F Bm q2 q1 q0+rem Bm (Am a) (Am (E a)) (Am (E (E a))) q2 q1=0 := by
      simpa [deltaOp,F,rem,Am,Bm,RankFiveCubicCoefficient.Q,map_add,map_sub,add_assoc] using hδ0
    obtain ⟨hb20,hb10⟩:=invariant_first_line Am E a Bm q2 q1 q0 u0 hJM hstr hcycle (hcoeff u0) hrem
    refine ⟨b 0,b.ne_zero 0,?_,Bm 0 0,?_⟩
    · intro u
      obtain ⟨h00,_,_,h10,h20,_⟩:=hstr u
      apply b.repr.injective
      ext i
      have hh : b.repr (A u (b 0)) i=Am u i 0 := by
        simp [Am,f,LinearMap.toMatrixAlgEquiv_apply]
      rw [hh]
      fin_cases i <;> simp [h00,h10,h20]
    · apply b.repr.injective
      ext i
      have hh:b.repr (B (b 0)) i=Bm i 0 := by simp [Bm,f,LinearMap.toMatrixAlgEquiv_apply]
      rw [hh]
      fin_cases i <;> simp [hb20,hb10]
  · exact False.elim (nontriangular_impossible Am E a Bm s hTwo hThree hs hcycle hnM hcoeff)

#print axioms nontriangular_impossible
#print axioms regular_eigenline
end RankFiveRegular3
