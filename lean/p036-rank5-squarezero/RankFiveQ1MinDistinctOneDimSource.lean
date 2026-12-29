import RankFiveQ1MinDistinctScalar
import RankFiveQ1MinDistinctPaths

noncomputable section
namespace RankFiveQ1MinDistinctOneDimSource
open RankFiveQ1GeneralizedProjection RankFiveQ1MinDistinctScalar RankFiveQ1MinDistinctPaths
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- Actual source coefficient reductions for the two root frame with
one-dimensional semisimple other root. X is the still-unknown
r-component of A wr. Every stated action is obtained from the
native root projections and restricted diagonal equations. -/
theorem source_41 (A B C D Q:E)(ε r s α β c ν γ:K)(u t p z wr X:W)
    (hrs:r≠s)(hc:(r-ε)*(2*r-1)=0)(hz:z≠0)
    (hAu:A u=t+α • z)(hAt:A t=β • z)(hAz:A z=p)(hAp:A p=0)
    (hAw:A wr=X+c • z)
    (hBu:B u=r • u)(hBz:B z=s • z)(hBw:B wr=r • wr-t)
    (hCu:C u=(r-s) • t)(hCt:C t=0)(hCp:C p=0)(hCz:C z=0)
    (hCw:C wr=(r-s) • X-β • z)
    (hDu:D u=0)(hDt:D t=0)(hDp:D p=0)(hDz:D z=0)(hDw:D wr=-(r-s) • t)
    (hQz:Q z=z)(hQp:Q p=0)
    (h2:D (B (wr+γ • z)+(ε-1) • (wr+γ • z)+(2:K) • A (u+ν • z))+
      C ((2:K) • B (u+ν • z)-(u+ν • z)+(wr+γ • z))+A (A (u+ν • z))=0)
    (h3:D (A (wr+γ • z))+
      C (B (wr+γ • z)+(ε-1) • (wr+γ • z)+(2:K) • A (u+ν • z))+
      A (A ((2:K) • B (u+ν • z)-(u+ν • z)+(wr+γ • z)))=0)
    (h4:C (A (wr+γ • z))+A (A (B (wr+γ • z)+(ε-1) • (wr+γ • z)+(2:K) • A (u+ν • z)))=0)
    (h5:A (A (A (wr+γ • z)))=0):
    X=(ε-r) • t-(α/(r-s)) • p ∧ β • p=0 ∧ (ε-r)*β=0 ∧ c • p=0:=by
  have hδ:r-s≠0:=sub_ne_zero.mpr hrs
  have hx:X=(ε-r) • t-(α/(r-s)) • p:=by
    apply (smul_right_injective W hδ)
    have hh:=h2
    simp [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hAu,hAt,hAz,hAp,hBu,hBz,hBw,hCu,hCt,hCp,hCz,hCw,hDu,hDt,hDp,hDz,hDw] at hh
    have hm:(r-s)*(α/(r-s))=α:=by field_simp [hδ]
    change (r-s) • X=(r-s) • ((ε-r) • t-(α/(r-s)) • p)
    rw [smul_sub,smul_smul,smul_smul,hm]
    linear_combination (norm:=module) hh
  have hAwr:A wr=(ε-r) • t-(α/(r-s)) • p+c • z:=by rw [hAw,hx]
  have hAw2:A (A wr)=((ε-r)*β) • z+c • p:=by
    rw [hAwr,map_add,map_sub,map_smul,map_smul,map_smul,hAt,hAp,hAz]
    module
  have hCwr:C wr=(r-s) • ((ε-r) • t-(α/(r-s)) • p)-β • z:=by rw [hCw,hx]
  have hCr:C (A wr)=0:=by
    rw [hAwr,map_add,map_sub,map_smul,map_smul,map_smul,hCt,hCp,hCz]
    module
  have hDr:D (A wr)=0:=by
    rw [hAwr,map_add,map_sub,map_smul,map_smul,map_smul,hDt,hDp,hDz]
    module
  have h3r:((r+ε-1)*(r-s)) • ((ε-r) • t-(α/(r-s)) • p)+
       ((2*r-1)*α) • p+c • p=0:=by
    have hh:=h3
    simp [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hAu,hAt,hAz,hAp,hBu,hBz,hBw,hCu,hCt,hCp,hCz,hCwr,hAwr,hDu,hDt,hDp,hDz] at hh
    linear_combination (norm:=module) hh
  have h4total:((r+ε-1)*(ε-r)*β) • z+((r+ε-1)*c+β) • p=0:=by
    have hh:=h4
    simp [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hAu,hAt,hAz,hAp,hBu,hBz,hBw,hCu,hCt,hCp,hCz,hCwr,hAwr] at hh
    linear_combination (norm:=module) hh
  have h4z:(r+ε-1)*(ε-r)*β=0:=by
    have hh:=congrArg Q h4total
    rw [map_add,map_smul,map_smul,hQz,hQp,smul_zero,add_zero,map_zero] at hh
    exact (smul_eq_zero.mp hh).resolve_right hz
  have h4p:((r+ε-1)*c+β) • p=0:=by simpa [h4z] using h4total
  have h5p:(ε-r) • (β • p)=0:=by
    have hh:=h5
    simp only [map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hAu,hAt,hAz,hAp,hAwr,map_zero,smul_zero,zero_add,add_zero,sub_zero] at hh
    linear_combination (norm:=module) hh
  exact ⟨hx,one_dim_other ε r s α β c t p hrs hc h3r h4z h4p h5p⟩

#print axioms source_41
end RankFiveQ1MinDistinctOneDimSource