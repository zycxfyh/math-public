import RankFiveQ1SemisimpleCore

noncomputable section
namespace RankFiveQ1SemisimpleSeed
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1DistinctProjection RankFiveQ1SemisimpleCore
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- The only possible zero factor at a zero-cross root is
r=ε=1/2. The other root has nonzero cross, hence both its diagonal
and its square-action vanish. Actual cubic source coefficient then
eliminates the remaining square path. -/
theorem exceptional_root (A B:E)(ε r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)(T:Pair B r s)
    (H:Core A B ε r s T)(v w:W)
    (hl:r+ε-1=0)(hc:(r-ε)*(2*r-1)=0)
    (h3:crossLinear A B (-(r+s)) (B w+(ε-1) • w+(2:K) • A v)+
      A (A ((2:K) • B v-v+w))=0):
    A (A (T.P w))=0 := by
  let P:=T.P
  let Q:=T.Q
  let C:=crossLinear A B (-(r+s))
  have he:r=ε:=by
    rcases mul_eq_zero.mp hc with h|h
    · exact sub_eq_zero.mp h
    · linear_combination h-hl
  have hr:2*r-1=0:=by rw [←he] at hl; linear_combination hl
  have hs:(s-ε)*(2*s-1)≠0:=by
    apply mul_ne_zero
    · exact sub_ne_zero.mpr (fun h=>hrs (he.trans h.symm))
    · intro h
      apply hrs
      apply (mul_left_cancel₀ hTwo)
      linear_combination hr-h
  obtain ⟨hY,h2Q⟩:=nonzero_root A B ε s r hrs.symm (swap B r s T) (swap_core A B ε r s T H) hs
  have hY'(x:W):Q (A (Q x))=0:=hY x
  have h2Q'(x:W):A (A (Q x))=0:=h2Q x
  have hCw:C w=(r-s) • P (A (P w)):=by
    have hh:=H.expansion w
    change C w=(r-s) • (P (A (P w))-Q (A (Q w))) at hh
    rw [hY',sub_zero] at hh; exact hh
  have hC2:C (B w+(ε-1) • w+(2:K) • A v)=0:=by
    have hcB:C (B w)=B (C w):=H.commute w
    have hcA:C (A v)=0:=H.CA v
    rw [map_add,map_add,map_smul,map_smul,hcB,hcA,smul_zero,add_zero,hCw,map_smul,T.BP]
    have hh:(r-s) • (r • P (A (P w)))+(ε-1) • ((r-s) • P (A (P w)))=
      ((r-s)*(r+ε-1)) • P (A (P w)):=by module
    rw [hh,hl,mul_zero,zero_smul]
  have hv1:A (A (B v))=r • A (A (P v)):=by
    rw [T.split,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h2Q',smul_zero,add_zero]
  have hv2:A (A v)=A (A (P v)):=by
    calc
      _=A (A (P v+Q v)):=congrArg (fun x:W=>A (A x)) (T.sum v).symm
      _=_:=by rw [map_add,map_add,h2Q',add_zero]
  change C (B w+(ε-1) • w+(2:K) • A v)+A (A ((2:K) • B v-v+w))=0 at h3
  rw [hC2,zero_add,map_add,map_add,map_sub,map_sub,map_smul,map_smul,hv1,hv2] at h3
  have hv0:(2:K) • (r • A (A (P v)))-A (A (P v))=0:=by
    have hh:(2:K) • (r • A (A (P v)))-A (A (P v))=(2*r-1) • A (A (P v)):=by module
    rw [hh,hr,zero_smul]
  rw [hv0,zero_add] at h3
  rw [←T.sum w,map_add,map_add,h2Q',add_zero] at h3
  exact h3

theorem source_square (A B:E)(ε r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)(T:Pair B r s)
    (H:Core A B ε r s T)(v w:W)
    (h1:crossLinear A B (-(r+s)) v=0)
    (h2:crossLinear A B (-(r+s)) ((2:K) • B v-v+w)+A (A v)=0)
    (h3:crossLinear A B (-(r+s)) (B w+(ε-1) • w+(2:K) • A v)+
      A (A ((2:K) • B v-v+w))=0)
    (h4:crossLinear A B (-(r+s)) (A w)+A (A (B w+(ε-1) • w+(2:K) • A v))=0):
    A (A (T.P w))=0 ∧ A (A (T.Q w))=0 := by
  let P:=T.P
  let Q:=T.Q
  let X:=P*A*P
  let Y:=Q*A*Q
  let C:=crossLinear A B (-(r+s))
  have cube:=cube_zero A B ε r s hrs T H
  have hv:C v=0:=h1
  have hbv:C (B v)=0:=by rw [H.commute,hv,map_zero]
  change C ((2:K) • B v-v+w)+A (A v)=0 at h2
  simp only [map_add,map_sub,map_smul,hv,hbv,smul_zero,sub_zero,zero_add] at h2
  have hac:=congrArg A h2
  rw [map_add,cube,map_zero,add_zero] at hac
  have hc:C w=(r-s) • (X w-Y w):=H.expansion w
  rw [hc,map_smul,map_sub] at hac
  have hEq:A (X w)=A (Y w):=sub_eq_zero.mp ((smul_eq_zero.mp hac).resolve_left (sub_ne_zero.mpr hrs))
  have hPX:P (A (X w))=0:=H.XA (P w)
  have hQY:Q (A (Y w))=0:=H.YA (Q w)
  have hAX:A (X w)=0:=by
    rw [←T.sum (A (X w)),hPX,hEq,hQY,add_zero]
  have hAY:A (Y w)=0:=hEq.symm.trans hAX
  have hAP:A (P w)=X w+Q (A (P w)):=(T.sum _).symm
  have hAQ:A (Q w)=P (A (Q w))+Y w:=(T.sum _).symm
  have hP':Q (A (A (P w)))=0:=by
    rw [hAP,map_add,hAX,zero_add]
    exact H.YA (P w)
  have hQ':P (A (A (Q w)))=0:=by
    rw [hAQ,map_add,hAY,add_zero]
    exact H.XA (Q w)
  have hPP:P (A (A (P w)))=A (A (P w)):=by
    have hh:=T.sum (A (A (P w)));rw [hP',add_zero] at hh;exact hh
  have hQQ:Q (A (A (Q w)))=A (A (Q w)):=by
    have hh:=T.sum (A (A (Q w)));rw [hQ',zero_add] at hh;exact hh
  have hBw:A (A (B w))=r • A (A (P w))+s • A (A (Q w)):=by
    rw [T.split w,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  have hw:A (A w)=A (A (P w))+A (A (Q w)):=by rw [←map_add,←map_add,T.sum]
  have he:(r+ε-1) • A (A (P w))+(s+ε-1) • A (A (Q w))=0:=by
    have hh:=h4
    change C (A w)+A (A (B w+(ε-1) • w+(2:K) • A v))=0 at hh
    have hca:C (A w)=0:=H.CA _
    rw [hca,zero_add] at hh
    simp only [map_add,map_smul,cube,smul_zero,add_zero] at hh
    rw [hBw,hw] at hh
    linear_combination (norm:=module) hh
  have hLP: (r+ε-1) • A (A (P w))=0:=by
    have hh:=congrArg P he
    rw [map_add,map_smul,map_smul,hPP,hQ',smul_zero,add_zero,map_zero] at hh
    exact hh
  have hLQ: (s+ε-1) • A (A (Q w))=0:=by
    have hh:=congrArg Q he
    rw [map_add,map_smul,map_smul,hQQ,hP',smul_zero,zero_add,map_zero] at hh
    exact hh
  constructor
  · by_cases h:r+ε-1=0
    · by_cases h':(r-ε)*(2*r-1)=0
      · exact exceptional_root A B ε r s hrs hTwo T H v w h h' h3
      · exact (nonzero_root A B ε r s hrs T H h').2 w
    · exact (smul_eq_zero.mp hLP).resolve_left h
  · by_cases h:s+ε-1=0
    · by_cases h':(s-ε)*(2*s-1)=0
      · exact exceptional_root A B ε s r hrs.symm hTwo (swap B r s T) (swap_core A B ε r s T H) v w h h'
          (by simpa only [add_comm s r] using h3)
      · exact (nonzero_root A B ε s r hrs.symm (swap B r s T) (swap_core A B ε r s T H) h').2 w
    · exact (smul_eq_zero.mp hLQ).resolve_left h

#print axioms exceptional_root
#print axioms source_square
end RankFiveQ1SemisimpleSeed
