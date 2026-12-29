import LovaszDenseResidual
import LovaszDenseCycleTypes

namespace LovaszMin.DenseColour
open Classical BasisCatalog MateEdgeCount FourSmallGeneral
noncomputable section

theorem agrees_outside {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    {i:I} {p:V→V} (hp:Matching g (some (q i)) p) {v:V}
    (hv:v∉residual g q M i):p v=M i v := by
  by_cases hr:v=q i
  · exact ((mate_fixed_iff hp v).mpr hr).trans ((mate_fixed_iff (H.valid i) v).mpr hr).symm
  · have hpr:i∈present g q M v:=by
      by_contra h
      exact hv (residual_iff.mpr ⟨hr,h⟩)
    obtain ⟨u,hu⟩:=present_iff.mp hpr
    have had:=force_adj H hu
    have hn:v≠u:=by intro h; rw [←h,g.loopless] at had; contradiction
    exact ((mateEdges_mem_iff (mate_involution hp) v u hn).mp
      (Finset.mem_inter.mp (forced_pair_subset hp hu)).2).trans (force_mate H hn hu).symm

theorem residual_disagree {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    {i:I} (hi:i≠0) {p:V→V} (hp:Matching g (some (q i)) p) (hne:p≠M i) :
    (Finset.univ.filter fun v=>M i v≠p v)=residual g q M i := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    by_contra he
    exact (Finset.mem_filter.mp hv).2 (agrees_outside H hp he).symm
  · rw [residual_card H i hi]
    exact disagreement_four (H.valid i) hp hne.symm

/-- Two distinct deletion matchings differing on exactly the four
residual vertices exhibit an actual alternating four-cycle. -/
theorem residual_cycle {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M)
    {i:I} (hi:i≠0) :
    ∃ v:Fin 4→V, Function.Injective v ∧
      Finset.univ.image v=residual g q M i ∧ ∀ j,g.adj (v j) (v (j+1))=true := by
  have hex:∃ p,Matching g (some (q i)) p∧p≠M i := by
    by_contra! h
    exact H.other_multiple i hi h
  obtain ⟨p,hp,hne⟩:=hex
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (show 0<(residual g q M i).card by rw [residual_card H i hi]; decide)
  let m:=M i
  have hd:=residual_disagree H hi hp hne
  have diff (v:V):v∈residual g q M i↔m v≠p v := by rw [←hd]; simp [m]
  have hm:=mate_involution (H.valid i)
  have hpn:=mate_involution hp
  have hcloseM (v:V)(hv:v∈residual g q M i):m v∈residual g q M i:=by
    apply (diff _).mpr
    intro he
    have hh: v=p (m v):=(hm v).symm.trans he
    have hh':p v=m v:=(congrArg p hh).trans (hpn _)
    exact (diff v).mp hv hh'.symm
  have hcloseP (v:V)(hv:v∈residual g q M i):p v∈residual g q M i:=by
    apply (diff _).mpr
    intro he
    have hh:m (p v)=v:=he.trans (hpn v)
    have hh':p v=m v:=(hm (p v)).symm.trans (congrArg m hh)
    exact (diff v).mp hv hh'.symm
  let y:=m x
  let z:=p x
  let w:=m z
  have hy:=hcloseM x hx
  have hz:=hcloseP x hx
  have hw:=hcloseM z hz
  have xny:x≠y:=(matching_noFixed (H.valid i) (fun h=>(residual_iff.mp hx).1 (Option.some.inj h).symm)).symm
  have xnz:x≠z:=(matching_noFixed hp (fun h=>(residual_iff.mp hx).1 (Option.some.inj h).symm)).symm
  have ynz:y≠z:=(diff x).mp hx
  have znw:z≠w:=(matching_noFixed (H.valid i) (fun h=>(residual_iff.mp hz).1 (Option.some.inj h).symm)).symm
  have xnw:x≠w:=by
    intro h
    exact ynz ((congrArg m h).trans (hm z))
  have ynw:y≠w:=fun h=>xnz ((show Function.Involutive m from hm).injective h)
  have hS:({x,y,z,w}:Finset V)=residual g q M i:=by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl <;> assumption
    · rw [residual_card H i hi]
      simp [xny,xnz,xnw,ynz,ynw,znw]
  have hpw:p y=w:=by
    have hmem:=hcloseP y hy
    rw [←hS] at hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with h|h|h|h
    · exact False.elim (((diff y).mp hy) ((hm x).trans h.symm))
    · exact False.elim (matching_noFixed hp (fun h=>(residual_iff.mp hy).1 (Option.some.inj h).symm) h)
    · have hh:p (p y)=p z:=congrArg p h
      rw [hpn] at hh
      exact False.elim (xny ((hpn x).symm.trans hh.symm))
    · exact h
  let v:Fin 4→V:=![x,y,w,z]
  have hv:Function.Injective v:=by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; exact xny hab) | (exfalso; exact xnw hab) | (exfalso; exact xnz hab) | (exfalso; exact xny hab.symm) | (exfalso; exact ynw hab) | (exfalso; exact ynz hab) | (exfalso; exact xnw hab.symm) | (exfalso; exact ynw hab.symm) | (exfalso; exact znw hab.symm) | (exfalso; exact xnz hab.symm) | (exfalso; exact ynz hab.symm) | (exfalso; exact znw hab)
  refine ⟨v,hv,?_,?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp ha
      fin_cases j
      · exact hx
      · exact hy
      · exact hw
      · exact hz
    · rw [residual_card H i hi,Finset.card_image_of_injective _ hv]
      simp
  · intro j
    fin_cases j
    · exact ((H.valid i).2 x (fun h=>(residual_iff.mp hx).1 (Option.some.inj h).symm)).2.2
    · simpa [v,hpw] using (hp.2 y (fun h=>(residual_iff.mp hy).1 (Option.some.inj h).symm)).2.2
    · change g.adj w z=true
      rw [g.symm]
      exact ((H.valid i).2 z (fun h=>(residual_iff.mp hz).1 (Option.some.inj h).symm)).2.2
    · change g.adj z x=true
      rw [g.symm]
      exact (hp.2 x (fun h=>(residual_iff.mp hx).1 (Option.some.inj h).symm)).2.2

#print axioms agrees_outside
#print axioms residual_disagree
#print axioms residual_cycle
end
end LovaszMin.DenseColour
