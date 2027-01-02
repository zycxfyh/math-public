import RankFiveHalfRootDimTwo

/-! UNCOMPILED. The square-zero rank-two R branch. A is the restriction of
P to im R=ker R, D is the induced map through the native quotient,
C=RZ on this range. This realizes the block proof without choosing a
basis or assuming block form. -/
namespace RankFiveHalfRoot
open LinearMap Submodule
variable {K W : Type*} [Field K] [CharZero K]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem common_kernel_R_square_zero_rank_two (Z P R : Module.End K W)
    (hd : Module.finrank K W≤4) (hrank : imageRank R=2)
    (hZ : Z^4=0) (hP : P^4=0) (hZP : (Z+P)^4=0)
    (hR2 : R*R=0) (hRPR : R*P*R=0)
    (hb : (Z*R+R*Z)*P=0)
    (hab : (P*R+R*P)*P+(2:K) • ((Z*R+R*Z)*R)=0) :
    ∃ w : W,w≠0 ∧ Z w=0 ∧ P w=0 ∧ R w=0 := by
  let L := LinearMap.range R
  have hLd : Module.finrank K L=2 := hrank
  have hRR (x : W) : R (R x)=0 := congrArg (fun f : Module.End K W=>f x) hR2
  have hRPR' (x : W) : R (P (R x))=0 :=
    congrArg (fun f : Module.End K W=>f x) hRPR
  have hle : L≤LinearMap.ker R := by
    rintro x ⟨v,rfl⟩
    exact hRR v
  have hdim := R.finrank_range_add_finrank_ker
  change Module.finrank K L+Module.finrank K (LinearMap.ker R)=Module.finrank K W at hdim
  have hLker : L=LinearMap.ker R :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hpStable : ∀x∈L,P x∈L := by
    rintro x ⟨v,rfl⟩
    rw [hLker]
    exact hRPR' v
  let r : W→ₗ[K] L := R.rangeRestrict
  have hrs : Function.Surjective r := by
    rintro ⟨x,v,rfl⟩
    exact ⟨v,rfl⟩
  let A : Module.End K L := LinearMap.codRestrict L (P.comp L.subtype)
    (fun x=>hpStable x x.property)
  let C : Module.End K L := r.comp (Z.comp L.subtype)
  let F : (W ⧸ LinearMap.ker R)→ₗ[K] L :=
    (LinearMap.ker R).liftQ (r.comp P) (by
      intro x hx
      change r (P x)=0
      apply Subtype.ext
      change R (P x)=0
      exact hle (hpStable x (by rwa [hLker])))
  let D : Module.End K L := F.comp R.quotKerEquivRange.symm.toLinearMap
  have hDr (x : W) : D (r x)=r (P x) := by
    change F (R.quotKerEquivRange.symm (R.rangeRestrict x))=r (P x)
    have he : R.quotKerEquivRange.symm (R.rangeRestrict x) = (LinearMap.ker R).mkQ x :=
      R.quotKerEquivRange_symm_apply_image x (R.mem_range_self x)
    rw [he]
    rfl
  have hA4 : A^4=0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (P^4) x.val=0
    exact congrArg (fun f : Module.End K W=>f x.val) hP
  have hD4 : D^4=0 := by
    ext x
    obtain ⟨v,rfl⟩ := hrs x
    have h := congrArg (fun f : Module.End K W=>r (f v)) hP
    simpa [pow_succ,mul_apply_eq_comp,hDr,map_zero] using h
  have hD2 := dim_two_nilpotent_square_zero D (by omega : Module.finrank K L≤2) hD4
  have hCA : C*A=0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change R (Z (P x.val))=0
    have hh := congrArg (fun f : Module.End K W=>f x.val) hb
    have hx : R (P x.val)=0 := hle (hpStable x.val x.property)
    simpa [mul_apply_eq_comp,hx,map_zero] using hh
  have hADC : A*D+(2:K) • C=0 := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := hrs x
    apply Subtype.ext
    have hh := congrArg (fun f : Module.End K W=>f v) hab
    have hhD : R (P (P v))=0 := by
      have hh' := congrArg (fun f : Module.End K L=>(f (r v)).val) hD2
      simpa [mul_apply_eq_comp,hDr,r] using hh'
    change (A (D (r v))).val+(2:K) • R (Z (R v))=0
    rw [hDr]
    change P (R (P v))+(2:K) • R (Z (R v))=0
    simpa [mul_apply_eq_comp,hRR v,hhD,map_zero] using hh
  have hADA : A*D*A=0 := by
    ext x
    have hh := congrArg (fun f : Module.End K L=>f (A x)) hADC
    have hhC := congrArg (fun f : Module.End K L=>f x) hCA
    simpa [mul_apply_eq_comp,show C (A x)=0 from hhC] using hh
  have hAD := dim_two_ada_zero A D (by omega : Module.finrank K L≤2) hA4 hD4 hADA
  have hC : C=0 := by
    apply LinearMap.ext
    intro x
    have hh := congrArg (fun f : Module.End K L=>f x) hADC
    rw [hAD,zero_add] at hh
    exact (smul_eq_zero.mp (show (2:K) • C x=0 from hh)).resolve_left (by norm_num)
  have hzStable : ∀x∈L,Z x∈L := by
    intro x hx
    rw [hLker]
    have hh := congrArg (fun f : Module.End K L=>(f ⟨x,hx⟩).val) hC
    exact hh
  let B : Module.End K L := LinearMap.codRestrict L (Z.comp L.subtype)
    (fun x=>hzStable x x.property)
  have hB4 : B^4=0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (Z^4) x.val=0
    exact congrArg (fun f : Module.End K W=>f x.val) hZ
  have hAB4 : (A+B)^4=0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((P+Z)^4) x.val=0
    rw [add_comm P Z]
    exact congrArg (fun f : Module.End K W=>f x.val) hZP
  obtain ⟨v,hv,hav,hbv⟩ := dim_two_common_kernel A B
    (by omega : 0<Module.finrank K L) (by omega : Module.finrank K L≤2)
    hA4 hB4 hAB4
  refine ⟨v,fun hh=>hv (Subtype.ext hh),?_,?_,hle v.property⟩
  · exact congrArg Subtype.val hbv
  · exact congrArg Subtype.val hav

-- #print axioms common_kernel_R_square_zero_rank_two
end RankFiveHalfRoot
