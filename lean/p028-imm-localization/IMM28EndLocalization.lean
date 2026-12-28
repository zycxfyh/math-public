/- The source endomorphism module itself is localized natively, not just
   a set of individually extendable endomorphisms. Its scalar inclusion
   is the actual canonical endomorphism comparison under the proved
   localization map. -/
import IMM28GeneralLocalization
set_option autoImplicit false
namespace IMM28.GeneralRank
noncomputable section
variable (k:Type)[Field k](d:Nat)

def scalarOriginal : R k→ₗ[R k] Module.End (R k) (Quot k d) where
  toFun r:=r • LinearMap.id
  map_add' a b:=add_smul a b _
  map_smul' a b:=by simp [smul_eq_mul,smul_smul]

theorem scalarOriginal_bijective (hd:0<d):
    Function.Bijective (scalarOriginal k d):=by
  constructor
  · intro r s he
    have faithful:=quotient_faithful k d hd
    apply faithful.eq_of_smul_eq_smul
    intro m
    exact congrArg (fun f:Module.End (R k) (Quot k d)=>f m) he
  · intro f
    obtain ⟨r,hr⟩:=all_endomorphisms_scalar_general k d hd f
    exact ⟨r,LinearMap.ext (fun x=>(hr x).symm)⟩

def scalarOriginalEquiv (hd:0<d):R k≃ₗ[R k] Module.End (R k) (Quot k d):=
  LinearEquiv.ofBijective (scalarOriginal k d) (scalarOriginal_bijective k d hd)

def tailLinearRing : R k→ₗ[R k] k where
  toFun:=tail k
  map_add' := tail_add k
  map_smul' a b:=tail_mul k a b

def endTail (hd:0<d):Module.End (R k) (Quot k d)→ₗ[R k] k:=
  (tailLinearRing k).comp (scalarOriginalEquiv k d hd).symm.toLinearMap

theorem endTail_apply_scalar (hd:0<d)(r:R k):
    endTail k d hd (scalarOriginal k d r)=tail k r:=by
  change tail k ((scalarOriginalEquiv k d hd).symm (scalarOriginalEquiv k d hd r))=tail k r
  rw [LinearEquiv.symm_apply_apply]

theorem endTail_localized (hd:0<d):IsLocalizedModule (denom k) (endTail k d hd) where
  map_units := by
    intro s
    have he:algebraMap (R k) (Module.End (R k) k) s.val=1:=by
      apply LinearMap.ext
      intro x
      change tail k s.val*x=x
      rw [s.property,one_mul]
    rw [he]; exact isUnit_one
  surj:=by
    intro y
    refine ⟨(scalarOriginal k d (constant k y),1),?_⟩
    simp [endTail_apply_scalar,tail_constant]
  exists_of_eq:=by
    intro f g he
    obtain ⟨r,rfl⟩:=(scalarOriginalEquiv k d hd).surjective f
    obtain ⟨s,rfl⟩:=(scalarOriginalEquiv k d hd).surjective g
    change endTail k d hd (scalarOriginal k d r)=endTail k d hd (scalarOriginal k d s) at he
    rw [endTail_apply_scalar,endTail_apply_scalar] at he
    obtain ⟨N,hN⟩:=eq_tail_mask k r s he
    refine ⟨maskDenom k N,?_⟩
    change mask k N • scalarOriginal k d r=mask k N • scalarOriginal k d s
    rw [← map_smul,← map_smul,smul_eq_mul,smul_eq_mul,hN]

/-- Actual native comparison map from the localized endomorphism module k
    to all k-endomorphisms of the localized module. It uniquely extends
    every original endomorphism along the native localization map. -/
theorem end_comparison_commutes (hd:0<d)(f:Module.End (R k) (Quot k d))(m:Quot k d):
    scalarEmbedding k d (endTail k d hd f) (tailQuotGeneral k d m)=tailQuotGeneral k d (f m):=by
  obtain ⟨r,rfl⟩:=(scalarOriginalEquiv k d hd).surjective f
  change endTail k d hd (scalarOriginal k d r) • tailQuotGeneral k d m=
    tailQuotGeneral k d (r • m)
  rw [endTail_apply_scalar,map_smul]
  rfl

theorem end_comparison_unique (hd:0<d)(A:E k d→ₗ[k] E k d)
    (f:Module.End (R k) (Quot k d))
    (h:∀ m,A (tailQuotGeneral k d m)=tailQuotGeneral k d (f m)):
    A=scalarEmbedding k d (endTail k d hd f):=by
  apply LinearMap.ext
  intro y
  obtain ⟨m,rfl⟩:=tailQuotGeneral_surj k d y
  rw [h,end_comparison_commutes]

theorem end_comparison_not_surjective (hd:2≤d):
    ¬ Function.Surjective (scalarEmbedding k d):=by
  intro hs
  let i:Fin d:=⟨0,by omega⟩
  let A:=rankOne i (axis (k:=k) i)
  obtain ⟨c,hc⟩:=hs A
  have hne:axis (k:=k) i≠0:=by
    intro he; simpa [axis_apply] using congrFun he i
  apply rankOne_not_scalar hd i _ hne
  exact ⟨c,fun x=>(congrArg (fun f:E k d→ₗ[k] E k d=>f x) hc).symm⟩

theorem native_end_localization_deficit (hd:2≤d):
    IsLocalizedModule (denom k) (endTail k d (by omega)) ∧
    Module.finrank k ((E k d→ₗ[k] E k d) ⧸ (scalarEmbedding k d).range)=d*d-1 ∧
    ¬ Function.Surjective (scalarEmbedding k d):=
  ⟨endTail_localized k d (by omega),scalar_image_codim k d (by omega),
    end_comparison_not_surjective k d hd⟩
#print axioms endTail_localized
#print axioms end_comparison_commutes
#print axioms end_comparison_unique
#print axioms native_end_localization_deficit
end
end IMM28.GeneralRank
