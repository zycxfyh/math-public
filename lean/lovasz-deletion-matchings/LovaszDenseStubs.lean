import LovaszDenseRelabel

namespace LovaszMin.DenseColour
open Classical BasisCatalog MateEdgeCount FourSmallGeneral
noncomputable section

def stub (c:Fin 3→Fin 4→I) (central:Option I) (i:I) (x:V) : Prop :=
  if h:x.val<12 then
    let j:Fin 3:=⟨x.val/4,by omega⟩
    let k:Fin 4:=⟨x.val%4,by omega⟩
    i≠ringColour j ∧ i≠c j k ∧ i≠c j (k-1)
  else central≠some i

instance (c:Fin 3→Fin 4→I) (central:Option I) (i:I) (x:V) :
    Decidable (stub c central i x) := by unfold stub; split <;> infer_instance

theorem stub_ring (c:Fin 3→Fin 4→I) (central:Option I) (i:I) (j:Fin 3) (k:Fin 4):
    stub c central i (ringLabel j k) ↔ i≠ringColour j∧i≠c j k∧i≠c j (k-1) := by
  have h:(ringLabel j k).val<12:=by change 4*j.val+k.val<12; omega
  have hj:(⟨(ringLabel j k).val/4,by omega⟩:Fin 3)=j:=by apply Fin.ext; change (4*j.val+k.val)/4=j.val; omega
  have hk:(⟨(ringLabel j k).val%4,by omega⟩:Fin 4)=k:=by apply Fin.ext; change (4*j.val+k.val)%4=k.val; omega
  simp only [stub,dif_pos h,hj,hk]

theorem stub_centre (c:Fin 3→Fin 4→I) (central:Option I) (i:I):
    stub c central i centralLabel↔central≠some i:=by simp [stub,centralLabel]

variable {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M) (R:RingData g q M)

def centreRoot : Option I :=
  if h:∃ i,R.vertex centralLabel=q i then some (Classical.choose h) else none

include H in
theorem centreRoot_iff (i:I):centreRoot R=some i↔R.vertex centralLabel=q i := by
  unfold centreRoot
  split
  · rename_i h
    have hs:=Classical.choose_spec h
    simp only [Option.some.injEq]
    exact ⟨fun he=>he ▸ hs,fun he=>H.roots_inj (hs.symm.trans he)⟩
  · rename_i h
    constructor
    · intro he
      cases he
    · intro he
      exact False.elim (h ⟨i,he⟩)

theorem ring_mem (j:Fin 3)(k:Fin 4):
    R.vertex (ringLabel j k)∈residual g q M (ringColour j):=by
  rw [←R.residuals j]
  exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩

theorem ring_prev (j:Fin 3)(k:Fin 4):
    s(R.vertex (ringLabel j k),R.vertex (ringLabel j (k-1)))∈F g q M (R.colour j (k-1)):=by
  have h:=R.actual j (k-1)
  have hh:∀ k:Fin 4,k-1+1=k:=by decide
  rw [hh] at h
  rw [Sym2.eq_swap]
  exact h

include H in
theorem present_zero {v:V} (hv:v≠q 0):0∈present g q M v := by
  have hn:M 0 v≠v:=fun he=>hv ((mate_fixed_iff (H.valid 0) v).mp he)
  apply present_iff.mpr
  refine ⟨M 0 v,?_⟩
  rw [force_all_zero H]
  exact (mateEdges_mem_iff (mate_involution (H.valid 0)) _ _ hn.symm).mpr rfl

include H in
theorem root_on_ring_stub (j:Fin 3)(k:Fin 4)(i:I)
    (hr:R.vertex (ringLabel j k)=q i) : stub R.colour (centreRoot R) i (ringLabel j k) := by
  apply (stub_ring _ _ _ _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro he
    exact (residual_iff.mp (ring_mem R j k)).1 (he ▸ hr)
  · intro he
    have hp: i∈present g q M (q i):=by
      rw [←hr]
      exact present_iff.mpr ⟨_,he ▸ R.actual j k⟩
    exact present_no_root H i hp
  · intro he
    have hp: i∈present g q M (q i):=by
      rw [←hr]
      exact present_iff.mpr ⟨_,he ▸ ring_prev R j k⟩
    exact present_no_root H i hp

theorem stub_excludes_cycle {i:I} {x:V} (hx:stub R.colour (centreRoot R) i x)
    (j:Fin 3)(k:Fin 4)(hc:R.colour j k=i):
    x≠ringLabel j k∧x≠ringLabel j (k+1) := by
  constructor
  · intro he
    exact ((stub_ring _ _ _ _ _).mp (he ▸ hx)).2.1 hc.symm
  · intro he
    have hh:∀ k:Fin 4,k+1-1=k:=by decide
    have hn:=((stub_ring _ _ _ _ _).mp (he ▸ hx)).2.2
    rw [hh] at hn
    exact hn hc.symm

include H in
theorem stub_present {i:I} {x:V} (hx:stub R.colour (centreRoot R) i x)
    (hn:R.vertex x≠q i) : i∈present g q M (R.vertex x) := by
  by_cases hi:i=0
  · subst i
    exact present_zero H hn
  · by_contra h
    have hr:R.vertex x∈residual g q M i:=residual_iff.mpr ⟨hn,h⟩
    rcases label_cover x with ⟨j,k,rfl⟩|rfl
    · exact Finset.disjoint_left.mp (residual_disjoint H
        ((stub_ring _ _ _ _ _).mp hx).1) hr (ring_mem R j k)
    · exact R.centre i hr

def transported (i:I) (x:V):V:=R.vertex.symm (M i (R.vertex x))

include H in
theorem transported_involutive (i:I):Function.Involutive (transported R i) := by
  intro x
  simp [transported,mate_involution (H.valid i)]

include H in
theorem stub_mate {i:I} {x:V} (hx:stub R.colour (centreRoot R) i x)
    (hn:R.vertex x≠q i):
    let y:=transported R i x
    y≠x ∧ R.vertex y≠q i ∧ stub R.colour (centreRoot R) i y ∧
      s(R.vertex x,R.vertex y)∈F g q M i := by
  let y:=transported R i x
  have hy:R.vertex y=M i (R.vertex x):=R.vertex.apply_symm_apply _
  obtain ⟨u,hu⟩:=present_iff.mp (stub_present H R hx hn)
  have had:=force_adj H hu
  have hne:R.vertex x≠u:=by intro h; rw [←h,g.loopless] at had; contradiction
  have hmu:=force_mate H hne hu
  have hyu:R.vertex y=u:=hy.trans hmu
  have hforce:s(R.vertex x,R.vertex y)∈F g q M i:=by rwa [hyu]
  have hny:y≠x:=fun he=>hne (hyu.symm.trans (congrArg R.vertex he)).symm
  have hn':R.vertex y≠q i:=by
    apply force_not_root H (fun he=>hny (R.vertex.injective he))
    rwa [Sym2.eq_swap]
  refine ⟨hny,hn',?_,hforce⟩
  change stub R.colour (centreRoot R) i y
  rcases label_cover y with ⟨j,k,hyk⟩|hyk
  · rw [←hyk]
    apply (stub_ring _ _ _ _ _).mpr
    have hr:=ring_mem R j k
    have hp:i∈present g q M (R.vertex y):=present_iff.mpr ⟨R.vertex x,by rwa [Sym2.eq_swap]⟩
    have huv: M i (R.vertex y)=R.vertex x:=by rw [hy,mate_involution (H.valid i)]
    refine ⟨?_,?_,?_⟩
    · intro he
      exact (residual_iff.mp hr).2 (he ▸ (hyk.symm ▸ hp))
    · intro he
      have hh:=force_mate H (fun h=> (show k≠k+1 from (by decide : ∀ k:Fin 4,k≠k+1) k)
        ((ringLabel_inj _ _ _ _ (R.vertex.injective h)).2)) (he.symm ▸ R.actual j k)
      have hhx:x=ringLabel j (k+1):=R.vertex.injective (huv.symm.trans (by simpa [hyk] using hh))
      -- The original mate edge is already a cycle edge at its other endpoint.
      exact (stub_excludes_cycle R hx j k he.symm).2 hhx
    · intro he
      have hh:=force_mate H (fun h=> (show k≠k-1 from (by decide : ∀ k:Fin 4,k≠k-1) k)
        ((ringLabel_inj _ _ _ _ (R.vertex.injective h)).2)) (he.symm ▸ ring_prev R j k)
      have hxj:x=ringLabel j (k-1):=R.vertex.injective (huv.symm.trans (by simpa [hyk] using hh))
      exact (stub_excludes_cycle R hx j (k-1) he.symm).1 hxj
  · rw [hyk]
    exact (stub_centre _ _ _).mpr (fun h=>hn' (hyk.symm ▸ (centreRoot_iff H R i).mp h))

#print axioms centreRoot_iff
#print axioms root_on_ring_stub
#print axioms stub_present
#print axioms stub_mate
end
end LovaszMin.DenseColour
