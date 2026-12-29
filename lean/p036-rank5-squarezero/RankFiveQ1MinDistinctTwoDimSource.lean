import RankFiveQ1MinDistinctScalar
import RankFiveQ1MinDistinctPaths

noncomputable section
namespace RankFiveQ1MinDistinctTwoDimSource
open RankFiveAffineRelation RankFiveQ1MinDistinctScalar
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- Explicit reduction of the four vector-source equations in the
3+2 root frame. Q is the semisimple other-root projector. The high
operator equation is separate; it excludes the spurious 3-A path. -/
theorem source_32 (A B C D Q Y:E)(f:W→ₗ[K]K)(ε r s:K)
    (u t wr vs ws z1 z2 c X:W)(hrs:r≠s)(ht:t≠0)
    (hc:(r-ε)*(2*r-1)=0)
    (hQu:Q u=0)(hQt:Q t=0)(hQX:Q X=0)
    (hQv:Q vs=vs)(hQw:Q ws=ws)(hQ1:Q z1=z1)(hQ2:Q z2=z2)(hQc:Q c=c)
    (hQY:∀x,Q (Y x)=Y x)
    (hAu:A u=t+z1)(hAt:A t=z2)(hAw:A wr=X+c)
    (hAq:∀y,Q y=y→A y=f y • t+Y y)
    (hYv:Y vs=0)(hY1:Y z1=0)(hY2:Y z2=0)(hf2:f z2=0)(hYY:∀x,Y (Y x)=0)
    (hBu:B u=r • u)(hBt:B t=r • t)(hBw:B wr=r • wr-t)(hBq:∀y,Q y=y→B y=s • y)
    (hCu:C u=(r-s) • t)(hCt:C t=0)(hCw:C wr=(r-s) • X-z2)
    (hCq:∀y,Q y=y→C y=-(r-s) • Y y)
    (hDu:D u=0)(hDt:D t=0)(hDw:D wr=-(r-s) • t)(hDq:∀y,Q y=y→D y=0)
    (h2:D (B (wr+ws)+(ε-1) • (wr+ws)+(2:K) • A (u+vs))+
      C ((2:K) • B (u+vs)-(u+vs)+(wr+ws))+A (A (u+vs))=0)
    (h3:D (A (wr+ws))+C (B (wr+ws)+(ε-1) • (wr+ws)+(2:K) • A (u+vs))+
      A (A ((2:K) • B (u+vs)-(u+vs)+(wr+ws)))=0)
    (h4:C (A (wr+ws))+A (A (B (wr+ws)+(ε-1) • (wr+ws)+(2:K) • A (u+vs)))=0)
    (h5:A (A (A (wr+ws)))=0)
    (hCL:C (A wr+cross B ε wr)=0)
    (hAAC:A (A (C u))=-(r+s-1) • A (A (A u))):
    let b:=ε-r-f z1/(r-s)
    X=b • t ∧ f vs • z2=(r-s) • Y ws ∧
    (r+ε-1)*(r-s)*b+(2*r-1)*f z1+f c+f (Y ws)=0 ∧
    (r-ε+b+(2*s-1)*f vs+f ws) • z2+Y c-((r-s)*(s+ε-1)) • Y ws=0 ∧
    (r+ε-1)*f c+(s+ε-1)*f (Y ws)=0 ∧
    ((r+ε-1)*b+(s+ε-1)*f ws+2*f z1) • z2+(s+ε-1) • Y c=0 ∧
    (f c+f (Y ws)) • z2=0 ∧ Y c=0 ∧ ((r+s-1)*f z1) • z2=0 := by
  let b:=ε-r-f z1/(r-s)
  have hδ:r-s≠0:=sub_ne_zero.mpr hrs
  have hAv:A vs=f vs • t:=by rw [hAq _ hQv,hYv,add_zero]
  have hAz1:A z1=f z1 • t:=by rw [hAq _ hQ1,hY1,add_zero]
  have hAz2:A z2=0:=by rw [hAq _ hQ2,hf2,hY2,zero_smul,zero_add]
  have hAws:=hAq ws hQw
  have hAc:=hAq c hQc
  have hAYw:A (Y ws)=f (Y ws) • t:=by rw [hAq _ (hQY _),hYY,add_zero]
  have hAYc:A (Y c)=f (Y c) • t:=by rw [hAq _ (hQY _),hYY,add_zero]
  have hCvs:C vs=0:=by rw [hCq _ hQv,hYv,smul_zero]
  have hC1:C z1=0:=by rw [hCq _ hQ1,hY1,smul_zero]
  have hC2:C z2=0:=by rw [hCq _ hQ2,hY2,smul_zero]
  have h2all:(r-s) • X+((r-s)*(r-ε)+f z1) • t+f vs • z2-(r-s) • Y ws=0:=by
    have hh:=h2
    simp [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hAu,hAt,hAv,hAz1,hAz2,hBu,hBt,hBw,hBq _ hQv,hBq _ hQw,hCu,hCt,hCvs,hC1,hC2,hCw,hCq _ hQw,hDu,hDt,hDw,hDq _ hQv,hDq _ hQw,hDq _ hQ1] at hh
    linear_combination (norm:=module) hh
  have h2s:f vs • z2=(r-s) • Y ws:=by
    have hh:=congrArg Q h2all
    simp [map_add,map_sub,map_smul,hQt,hQX,hQ2,hQY] at hh
    exact sub_eq_zero.mp hh
  have hx:X=b • t:=by
    apply (smul_right_injective W hδ)
    have hh:=h2all
    rw [h2s,add_sub_cancel_right] at hh
    have hcoeff:(r-s)*b=-((r-s)*(r-ε)+f z1):=by
      dsimp [b];field_simp [hδ];ring
    change (r-s) • X=(r-s) • (b • t)
    rw [smul_smul,hcoeff,neg_smul]
    exact eq_neg_of_add_eq_zero_left hh
  have hAwr:A wr=b • t+c:=by rw [hAw,hx]
  have hCwr:C wr=(r-s) • (b • t)-z2:=by rw [hCw,hx]
  have h3all:((r+ε-1)*(r-s)*b+(2*r-1)*f z1+f c+f (Y ws)) • t+
      (r-ε+b+(2*s-1)*f vs+f ws) • z2+Y c-((r-s)*(s+ε-1)) • Y ws=0:=by
    have hh:=h3
    simp [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hAu,hAt,hAv,hAz1,hAz2,hAwr,hAws,hAc,hAYw,hBu,hBt,hBw,hBq _ hQv,hBq _ hQw,hCu,hCt,hCvs,hC1,hC2,hCwr,hCq _ hQw,hDu,hDt,hDw,hDq _ hQv,hDq _ hQw,hDq _ hQc,hDq _ (hQY ws)] at hh
    linear_combination (norm:=module) hh
  have h3s:(r-ε+b+(2*s-1)*f vs+f ws) • z2+Y c-((r-s)*(s+ε-1)) • Y ws=0:=by
    have hh:=congrArg Q h3all
    simpa [map_add,map_sub,map_smul,hQt,hQ2,hQY] using hh
  have h3r:(r+ε-1)*(r-s)*b+(2*r-1)*f z1+f c+f (Y ws)=0:=by
    have hh:((r+ε-1)*(r-s)*b+(2*r-1)*f z1+f c+f (Y ws)) • t=0:=by
      have he:((r+ε-1)*(r-s)*b+(2*r-1)*f z1+f c+f (Y ws)) • t
          =((r+ε-1)*(r-s)*b+(2*r-1)*f z1+f c+f (Y ws)) • t+
            ((r-ε+b+(2*s-1)*f vs+f ws) • z2+Y c-((r-s)*(s+ε-1)) • Y ws):=by rw [h3s,add_zero]
      rw [he,←add_sub_assoc,←add_assoc]
      exact h3all
    exact (smul_eq_zero.mp hh).resolve_right ht
  have h4all:((r+ε-1)*f c+(s+ε-1)*f (Y ws)) • t+
      ((r+ε-1)*b+(s+ε-1)*f ws+2*f z1) • z2+(s+ε-1) • Y c=0:=by
    have hh:=h4
    simp [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hAu,hAt,hAv,hAz1,hAz2,hAwr,hAws,hAc,hAYw,hBu,hBt,hBw,hBq _ hQv,hBq _ hQw,hCu,hCt,hCvs,hC1,hC2,hCwr,hCq _ hQc,hCq _ (hQY ws),hYY] at hh
    linear_combination (norm:=module) hh
  have h4s:((r+ε-1)*b+(s+ε-1)*f ws+2*f z1) • z2+(s+ε-1) • Y c=0:=by
    have hh:=congrArg Q h4all
    simpa [map_add,map_sub,map_smul,hQt,hQ2,hQY] using hh
  have h4r:(r+ε-1)*f c+(s+ε-1)*f (Y ws)=0:=by
    have hh:((r+ε-1)*f c+(s+ε-1)*f (Y ws)) • t=0:=by linear_combination (norm:=module) h4all-h4s
    exact (smul_eq_zero.mp hh).resolve_right ht
  have h5s:(f c+f (Y ws)) • z2=0:=by
    have hh:=h5
    simp [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hAu,hAt,hAv,hAz1,hAz2,hAwr,hAws,hAc,hAYw,hAYc] at hh
    have eq:(f c+f (Y ws)) • z2+f (Y c) • t=0:=by linear_combination (norm:=module) hh
    have hq:=congrArg Q eq
    simpa [map_add,map_smul,hQt,hQ2] using hq
  have hyc:Y c=0:=by
    have hr:cross B ε wr=-(4*r-2*ε-1) • t:=by
      rw [cross_apply]
      simp [map_add,map_sub,map_smul,hBw,hBt,smul_add,smul_sub,smul_smul]
      linear_combination (norm:=module) hc • wr
    have hh:=hCL
    simp only [hr,hAwr,map_add,map_smul,hCt,hCq _ hQc,smul_zero,zero_add,add_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hδ)
  have hop:((r+s-1)*f z1) • z2=0:=by
    have hh:=hAAC
    simp [hCu,map_add,map_smul,hAt,hAz2,hAu,hAz1,smul_add,smul_smul] at hh
    linear_combination (norm:=module) hh
  exact ⟨hx,h2s,h3r,h3s,h4r,h4s,h5s,hyc,hop⟩

#print axioms source_32
end RankFiveQ1MinDistinctTwoDimSource