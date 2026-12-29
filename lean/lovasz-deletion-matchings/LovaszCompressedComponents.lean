import LovaszSharedPathNeighbors

namespace LovaszMin.BoundaryComponents
open Classical BasisCatalog ReducedIntervalMate
noncomputable section
variable {n m:Nat} {g:Graph n} {roots:I→Fin n} {ms:I→Fin n→Fin n}
    (P:SharedPairPath roots ms m) (hm:∀ i,Matching g (some (roots i)) (ms i))
    (r:Fin n) (M:Fin n→Fin n) (hM:Matching g (some r) M)
local notation "Q" => complementMate P
local notation "H" => unionGraph Q M (And.left (complementMate_spec P hm)) (mate_involution hM)
local notation "F" => endpointMate Q M (And.left (complementMate_spec P hm)) (mate_involution hM)
variable (B:CompressedBoundary P.e (complementMate P) M (complementMate_spec P hm).1 (mate_involution hM) r)
include hm hM

theorem compressed_root_ne (x:Fin (2*m+1)) (hx:x≠B.s) : P.e x≠r := by
  intro he
  rcases B.root with h|⟨hn,h⟩
  · exact hx (P.e.injective (he.trans h.symm))
  · exact hn ⟨x,he⟩

omit hM in
theorem path_fixed_Q (x:Fin (2*m+1)) : Q (P.e x)=P.e x :=
  ((complementMate_spec P hm).2 _).mpr ⟨x,rfl⟩

theorem compressed_active (x:Fin (2*m+1)) (hx:x≠B.s) :
    Active Q M (P.e x) :=
  ⟨Or.inl (path_fixed_Q P hm x),fun hh=>compressed_root_ne P hm r M hM B x hx ((mate_fixed_iff hM _).mp hh.2)⟩

/-- For an actual compressed pair, its actual original component
contains precisely the two path coordinates, not any other path
vertex or the original deleted root. -/
theorem compressed_component_path (x y:Fin (2*m+1)) (hx:x≠B.s) :
    (H).Reachable (P.e x) (P.e y) ↔ y=x∨y=B.mate x := by
  have ha:=compressed_active P hm r M hM B x hx
  constructor
  · intro h
    by_cases he:y=x
    · exact Or.inl he
    · right
      exact P.e.injective ((endpointMate_unique Q M _ _ (P.e x) (P.e y) ha
        (fun hh=>he (P.e.injective hh)) (Or.inl (path_fixed_Q P hm y)) h).trans
        (B.real_endpoint x hx).symm)
  · rintro (rfl|he)
    · exact SimpleGraph.Reachable.refl _
    · have h: (H).Reachable (P.e x) (F (P.e x)) :=
        (endpointMate_spec Q M _ _ (P.e x) ha).2.2
      rw [←B.real_endpoint x hx] at h
      exact he.symm ▸ h

theorem compressed_component_no_root (x:Fin (2*m+1)) (hx:x≠B.s) :
    ¬(H).Reachable (P.e x) r := by
  intro hr
  have hact:=compressed_active P hm r M hM B x hx
  have hne:=compressed_root_ne P hm r M hM B x hx
  have he : r=F (P.e x) := endpointMate_unique Q M _ _ (P.e x) r hact hne.symm
    (Or.inr ((mate_fixed_iff hM _).mpr rfl)) hr
  rw [←B.real_endpoint x hx] at he
  rcases B.root with hh|⟨hn,_⟩
  · have h := P.e.injective (he.symm.trans hh.symm)
    exact B.retained x hx h
  · exact hn ⟨B.mate x,he.symm⟩

/-- A nonconsecutive compressed pair forces the original M to differ
from each of the baseline endpoint matchings at its first boundary.
This is the concrete witness needed to contradict uniqueness. -/
theorem component_matching_differs (x:Fin (2*m+1)) (hx:x≠B.s)
    (hn:¬pathStep x (B.mate x)) (i:I) (hi:i=1∨i=2) :
    M (P.e x)≠ms i (P.e x) := by
  intro he
  obtain ⟨y,hy,hstep⟩:=base_partner_on_path P hm i hi x
  have hreach := q_reachable Q M (complementMate_spec P hm).1 (mate_involution hM) (P.e x)
  rw [he,hy] at hreach
  rcases (compressed_component_path P hm r M hM B x y hx).mp hreach with h|h
  · have hh : M (P.e x)=P.e x := he.trans (hy.trans (congrArg P.e h))
    exact compressed_root_ne P hm r M hM B x hx ((mate_fixed_iff hM _).mp hh)
  · rw [h] at hstep
    rcases hstep with h'|h'
    · exact B.noFixed x hx h'.symm
    · exact hn h'

theorem actual_component_closed (a:Fin n) (x y:Fin n)
    (hx:(H).Reachable a x) (hy:(H).Reachable x y) : (H).Reachable a y :=
  hx.trans hy

#print axioms compressed_component_path
#print axioms compressed_component_no_root
#print axioms component_matching_differs

end
end LovaszMin.BoundaryComponents
