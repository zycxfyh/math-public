import LovaszBoundaryCompression

namespace LovaszMin.BoundaryComponents
open Classical BasisCatalog
noncomputable section
variable {n m : Nat} {g : Graph n} {roots : I→Fin n} {ms : I→Fin n→Fin n}
    (P : SharedPairPath roots ms m) (hm : ∀ i,Matching g (some (roots i)) (ms i))
    (r : Fin n) (M : Fin n→Fin n) (hM:Matching g (some r) M)

local notation "Q" => complementMate P
local notation "H" => unionGraph Q M (And.left (complementMate_spec P hm)) (mate_involution hM)
include hm hM

/-- Any union of actual components is closed under both original
involutions. Useful for selecting just the retained root branch and
one original virtual chord, not all hypothetical paths. -/
theorem selected_component_closed (C : Fin n→Prop)
    (hC : ∀ x y, C x → (H).Reachable x y → C y) :
    (∀ v,C v ↔ C (Q v)) ∧ (∀ v,C v ↔ C (M v)) := by
  constructor
  · intro v
    exact ⟨fun hv=>hC _ _ hv (p_reachable Q M _ _ v),
      fun hv=>hC _ _ hv ((p_reachable Q M _ _ v).symm)⟩
  · intro v
    exact ⟨fun hv=>hC _ _ hv (q_reachable Q M _ _ v),
      fun hv=>hC _ _ hv ((q_reachable Q M _ _ v).symm)⟩

/-- Lift a path replacement while retaining selected *actual connected
components* of Q∪M. On selected vertices use M, on remaining path
vertices use the specified replacement, and on remaining offpath
vertices restore the common original matching Q. The premises are
local precise compatibility conditions for the intended target root.
They do not assume the desired matching exists. -/
theorem lift_selected_components (C : Fin n→Prop)
    (hC : ∀ x y, C x → (H).Reachable x y → C y)
    (d : Fin n) (f : Fin (2*m+1)→Fin (2*m+1)) (hf : Function.Involutive f)
    (hroot : C d ∨ d∈Set.range P.e)
    (hselRoot : ∀ v,C v→(v=r ↔ v=d))
    (hpathRoot : ∀ x,¬C (P.e x)→(f x=x ↔ P.e x=d))
    (hpathClosed : ∀ x,¬C (P.e x)→¬C (P.e (f x)))
    (hpathEdge : ∀ x,¬C (P.e x)→P.e x≠d → g.adj (P.e x) (P.e (f x))=true) :
    ∃ N : Fin n→Fin n, Matching g (some d) N ∧
      (∀ v,C v→N v=M v) ∧
      (∀ x,¬C (P.e x)→N (P.e x)=P.e (f x)) ∧
      (∀ v,¬C v→v∉Set.range P.e→N v=Q v) := by
  obtain ⟨hQC,hMC⟩:=selected_component_closed P hm r M hM C hC
  let N (v:Fin n) := if C v then M v else if hv:v∈Set.range P.e
      then P.e (f (Classical.choose hv)) else Q v
  have hnM (v) (hv:C v) : N v=M v := by simp [N,hv]
  have hnQ (v) (hv:¬C v) (hout:v∉Set.range P.e) : N v=Q v := by
    dsimp only [N]; rw [if_neg hv,dif_neg hout]
  have hnP (x) (hx:¬C (P.e x)) : N (P.e x)=P.e (f x) := by
    have he : P.e x∈Set.range P.e := ⟨x,rfl⟩
    have hi : Classical.choose he=x := P.e.injective (Classical.choose_spec he)
    dsimp only [N]; rw [if_neg hx,dif_pos he,hi]
  have hNinv : Function.Involutive N := by
    intro v
    by_cases hv:C v
    · rw [hnM v hv,hnM _ ((hMC v).mp hv),mate_involution hM]
    · by_cases hin:v∈Set.range P.e
      · obtain ⟨x,rfl⟩:=hin
        rw [hnP x hv,hnP _ (hpathClosed x hv),hf]
      · have hQ : Q v = ms 1 v := by simp [complementMate,hin]
        have hout : Q v∉Set.range P.e := by
          rw [hQ]
          exact (shared_outside_pair P hm hin).2.2.2
        rw [hnQ v hv hin,hnQ _ (fun h=>hv ((hQC v).mpr h)) hout,(complementMate_spec P hm).1]
  have hNfix (v) : N v=v ↔ v=d := by
    by_cases hv:C v
    · rw [hnM _ hv,mate_fixed_iff hM,hselRoot v hv]
    · by_cases hin:v∈Set.range P.e
      · obtain ⟨x,rfl⟩:=hin
        rw [hnP _ hv,P.e.injective.eq_iff,hpathRoot _ hv]
      · rw [hnQ _ hv hin,(complementMate_spec P hm).2]
        exact ⟨fun h=>False.elim (hin h),fun he=>False.elim (hroot.elim (fun h=>hv (he.symm ▸ h))
          (fun h=>hin (he.symm ▸ h)))⟩
  have hNedge (v) (hv:v≠d) : g.adj v (N v)=true := by
    by_cases hc:C v
    · rw [hnM _ hc]
      exact (hM.2 v (fun he=>hv ((hselRoot v hc).mp (Option.some.inj he).symm))).2.2
    · by_cases hin:v∈Set.range P.e
      · obtain ⟨x,rfl⟩:=hin
        rw [hnP _ hc]
        exact hpathEdge _ hc hv
      · rw [hnQ _ hc hin,show Q v=ms 1 v by simp [complementMate,hin]]
        exact (hm 1).2 v (fun h=>hin ⟨⟨2*m,by omega⟩,P.finish.trans (Option.some.inj h)⟩) |>.2.2
  refine ⟨N,⟨?_,?_⟩,hnM,hnP,hnQ⟩
  · intro v he
    exact (hNfix v).mpr (Option.some.inj he).symm
  · intro v hv
    have hne : v≠d := fun he=>hv (congrArg some he.symm)
    refine ⟨?_,hNinv v,hNedge v hne⟩
    intro he
    have hd : N v=d := (Option.some.inj he).symm
    have hh:=hNinv v
    rw [hd,(hNfix d).mpr rfl] at hh
    exact hne hh.symm

#print axioms selected_component_closed
#print axioms lift_selected_components
end
end LovaszMin.BoundaryComponents
