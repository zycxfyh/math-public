import RankFiveQ1FullBlocks
import RankFiveQ1MinProbe

noncomputable section
namespace RankFiveQ1MinDistinctScalar
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]

/-- No zero-cross root can simultaneously have lambda=0, unless
it is the half root and equals epsilon. -/
theorem exceptional (ε r:K)(hc:(r-ε)*(2*r-1)=0)(hl:r+ε-1=0):
    ε=r ∧ 2*r-1=0:=by
  rcases mul_eq_zero.mp hc with h|h
  · have he:=sub_eq_zero.mp h
    exact ⟨he.symm,by linear_combination hl+h⟩
  · exact ⟨by linear_combination hl-h,h⟩

theorem lambda_two_nonzero (ε r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)
    (hr:(r-ε)*(2*r-1)=0)(hs:(s-ε)*(2*s-1)=0):
    r+ε-1≠0∧s+ε-1≠0:=by
  have first (r s:K)(hrs:r≠s)(hr:(r-ε)*(2*r-1)=0)(hs:(s-ε)*(2*s-1)=0):r+ε-1≠0:=by
    intro h
    obtain ⟨he,hh⟩:=exceptional ε r hr h
    rcases mul_eq_zero.mp hs with hs'|hs'
    · exact hrs (he.symm.trans (sub_eq_zero.mp hs').symm)
    · apply hrs
      apply (mul_left_cancel₀ hTwo)
      linear_combination hh-hs'
  exact ⟨first r s hrs hr hs,first s r hrs.symm hs hr⟩

/-- Scalar consequences in the 4+1 (also 3+1) generalized root
case. The vector p=U z can be independent of the vector t=Xu. -/
theorem one_dim_other (ε r s α β c:K)(t p:W)(hrs:r≠s)
    (hc:(r-ε)*(2*r-1)=0)
    (h3:((r+ε-1)*(r-s)) • ((ε-r) • t-(α/(r-s)) • p)+
       ((2*r-1)*α) • p+c • p=0)
    (h4z:(r+ε-1)*(ε-r)*β=0)
    (h4p:((r+ε-1)*c+β) • p=0)
    (h5:(ε-r) • (β • p)=0):
    β • p=0 ∧ (ε-r)*β=0 ∧ c • p=0:=by
  have hδ:r-s≠0:=sub_ne_zero.mpr hrs
  have hbp:β • p=0:=by
    by_contra h
    have he:ε=r:=sub_eq_zero.mp ((smul_eq_zero.mp h5).resolve_right h)
    subst ε
    have hcancel:((r+r-1)*(r-s))*(α/(r-s))=(2*r-1)*α:=by field_simp [hδ] <;> ring
    have hh:=h3
    simp only [sub_self,zero_smul,zero_sub,smul_neg,smul_smul,hcancel,neg_add_cancel_left] at hh
    have hcp:c • p=0:=by
      linear_combination (norm:=module) hh
    apply h
    have hh:=h4p
    rw [add_smul,mul_smul,hcp,smul_zero,zero_add] at hh
    exact hh
  have hb:(ε-r)*β=0:=by
    rcases mul_eq_zero.mp h4z with h|h
    · rcases mul_eq_zero.mp h with hh|hh
      · obtain ⟨he,_⟩:=exceptional ε r hc hh
        rw [he,sub_self,zero_mul]
      · rw [hh,zero_mul]
    · rw [h,mul_zero]
  have hcp:c • p=0:=by
    by_cases hl:r+ε-1=0
    · obtain ⟨_,hr⟩:=exceptional ε r hc hl
      simpa [hl,hr] using h3
    · have hh:=h4p
      rw [add_smul,mul_smul,hbp,add_zero] at hh
      exact (smul_eq_zero.mp hh).resolve_left hl
  exact ⟨hbp,hb,hcp⟩

/-- 3+2 case when the second diagonal is zero. Its only possibly
nonzero third-A path h*z2 is excluded by the actual cubic OPERATOR
coefficient (not just the source coefficients). -/
theorem two_dim_other_zero (ε r s h b fc fw fv:K)(z2:W)(hrs:r≠s)
    (hc:(r-ε)*(2*r-1)=0)
    (hb:b=ε-r-h/(r-s))
    (h2:fv • z2=0)
    (h3r:(r+ε-1)*(r-s)*b+(2*r-1)*h+fc=0)
    (h3s:(r-ε+b+(2*s-1)*fv+fw) • z2=0)
    (h4r:(r+ε-1)*fc=0)
    (h4s:((r+ε-1)*b+(s+ε-1)*fw+2*h) • z2=0)
    (h5:fc • z2=0)
    (hop:((r+s-1)*h) • z2=0):
    fc=0 ∧ b • z2=0 ∧ fw • z2=0 ∧ h • z2=0:=by
  have hδ:r-s≠0:=sub_ne_zero.mpr hrs
  by_cases hz:z2=0
  · have hf:fc=0:=by
      by_cases hl:r+ε-1=0
      · obtain ⟨_,hr⟩:=exceptional ε r hc hl
        simpa [hl,hr] using h3r
      · exact (mul_eq_zero.mp h4r).resolve_left hl
    simp [hz,hf]
  have hfv:fv=0:=(smul_eq_zero.mp h2).resolve_right hz
  have hfc:fc=0:=(smul_eq_zero.mp h5).resolve_right hz
  have hs3: r-ε+b+(2*s-1)*fv+fw=0:=(smul_eq_zero.mp h3s).resolve_right hz
  have hs4: (r+ε-1)*b+(s+ε-1)*fw+2*h=0:=(smul_eq_zero.mp h4s).resolve_right hz
  have hfw:fw=h/(r-s):=by
    rw [hfv,mul_zero,add_zero,hb] at hs3
    linear_combination hs3
  have heq:h=(r-ε)*(r+ε-1):=by
    rw [hb,hfw] at hs4
    have hx:(r-s)*(h-(r-ε)*(r+ε-1))=0:=by
      field_simp [hδ] at hs4 ⊢
      linear_combination hs4
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hδ)
  have hh:h=0:=by
    by_contra hn
    have hε:r-ε≠0:=by intro hy; rw [hy,zero_mul] at heq; exact hn heq
    have hl:r+ε-1≠0:=by intro hy; rw [hy,mul_zero] at heq; exact hn heq
    have hr:2*r-1=0:=(mul_eq_zero.mp hc).resolve_left hε
    have hb0:b=0:=by
      rw [hr,hfc,zero_mul,add_zero,add_zero] at h3r
      exact (mul_eq_zero.mp h3r).resolve_left (mul_ne_zero hl hδ)
    have htail:h=(ε-r)*(r-s):=by
      have hj:=hb; rw [hb0] at hj
      field_simp [hδ] at hj
      linear_combination hj
    have hprod:(ε-r)*(s-ε)=0:=by
      linear_combination htail-heq-(r-ε)*hr
    have hs':s=ε:=sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (sub_ne_zero.mp hε).symm))
    have hc':r+s-1≠0:=by
      intro hy; rw [hs'] at hy
      apply hε
      linear_combination hr-hy
    have hh':(r+s-1)*h=0:=(smul_eq_zero.mp hop).resolve_right hz
    exact hn ((mul_eq_zero.mp hh').resolve_left hc')
  have hfw0:fw=0:=by simp [hfw,hh]
  have hb0:b=0:=by
    rw [hfw0,hh,mul_zero,mul_zero,add_zero,add_zero] at hs4
    rcases mul_eq_zero.mp hs4 with h|h
    · obtain ⟨he,_⟩:=exceptional ε r hc h
      simp [hb,he,hh]
    · exact h
  simp [hfc,hb0,hfw0,hh]

/-- The nonzero second diagonal case. Kernel line geometry supplies
the implication "z2 nonzero -> f kills ker Y"; it is a distinct
native dimension obligation, not assumed from nilpotence alone. -/
theorem two_dim_other_nonzero (ε r s b:K)(Y:Module.End K W)(f:W→ₗ[K]K)
    (z1 z2 vs ws c:W)(hrs:r≠s)(hTwo:(2:K)≠0)
    (hr:(r-ε)*(2*r-1)=0)(hs:(s-ε)*(2*s-1)=0)
    (hy1:Y z1=0)(hy2:Y z2=0)(hyv:Y vs=0)(hyc:Y c=0)
    (hyY:∀x,Y (Y x)=0)
    (hker:z2≠0→∀x,Y x=0→f x=0)
    (h2:f vs • z2=(r-s) • Y ws)
    (h4r:(r+ε-1)*f c+(s+ε-1)*f (Y ws)=0)
    (h4s:((r+ε-1)*b+(s+ε-1)*f ws+2*f z1) • z2+(s+ε-1) • Y c=0)
    (h5:(f c+f (Y ws)) • z2=0):
    f c=0 ∧ f (Y ws)=0 ∧ b • z2=0 ∧ f ws • z2=0 ∧ f z1 • z2=0 ∧
    (∀x,f (Y x) • z2=0):=by
  obtain ⟨hl,hm⟩:=lambda_two_nonzero ε r s hrs hTwo hr hs
  have hδ:r-s≠0:=sub_ne_zero.mpr hrs
  by_cases hz:z2=0
  · have hyw:Y ws=0:=by
      rw [hz,smul_zero] at h2
      exact (smul_eq_zero.mp h2.symm).resolve_left hδ
    rw [hyw,map_zero,mul_zero,add_zero] at h4r
    have hfc: f c=0:=(mul_eq_zero.mp h4r).resolve_left hl
    simp [hfc,hyw,hz]
  have fv:f vs=0:=hker hz _ hyv
  have f1:f z1=0:=hker hz _ hy1
  have fY(x:W):f (Y x)=0:=hker hz _ (hyY x)
  have hyw:Y ws=0:=by
    rw [fv,zero_smul] at h2
    exact (smul_eq_zero.mp h2.symm).resolve_left hδ
  have fw:f ws=0:=hker hz _ hyw
  have fc:f c=0:=hker hz _ hyc
  have hb:b=0:=by
    simp only [fw,f1,hyc,mul_zero,smul_zero,add_zero,mul_smul] at h4s
    exact (smul_eq_zero.mp ((smul_eq_zero.mp h4s).resolve_left hl)).resolve_right hz
  simp [fc,fY,hb,fw,f1]

#print axioms exceptional
#print axioms lambda_two_nonzero
#print axioms one_dim_other
#print axioms two_dim_other_zero
#print axioms two_dim_other_nonzero
end RankFiveQ1MinDistinctScalar