import LovaszEfficientLift

namespace LovaszMin.BoundaryComponents
open Classical BasisCatalog ReducedIntervalMate
noncomputable section
variable {n m:Nat} {g:Graph n} {roots:I→Fin n} {ms:I→Fin n→Fin n}
    (P:SharedPairPath roots ms m) (hm:∀ i,Matching g (some (roots i)) (ms i))
    (r:Fin n) (M:Fin n→Fin n) (hM:Matching g (some r) M)
local notation "Q" => complementMate P
local notation "H" => unionGraph Q M (And.left (complementMate_spec P hm)) (mate_involution hM)
local notation "R" => rootBranch P hm r M hM
variable (B:CompressedBoundary P.e (complementMate P) M (complementMate_spec P hm).1 (mate_involution hM) r)
    (hu:∀ i:I,i=1∨i=2→∀ p,Matching g (some (roots i)) p→p=ms i)
include hm hM hu B

/-- The exact original arbitrary-root efficient matching, using the
proved reduced single-chord replacement. It retains only the real
root branch (if any) and at most one real chord component. -/
theorem optimal_component_selection : Nonempty (EfficientMatching P g r M) := by
  have hRroot := rootBranch_root P hm r M hM
  have hRpath (x:Fin (2*m+1)) := rootBranch_path P hm r M hM B x
  rcases single_chord_replacement m (original_reducedMate P hm r M hM B hu) with ⟨f,hf⟩|⟨a,b,hc,hs,hpa,hpb,hf⟩
  · obtain ⟨F,hFi,hfix,hrest⟩:=valid_path_fin hf
    have hstep (x:Fin (2*m+1)) (hx:x≠B.s) (hc:¬R (P.e x)) :
        ¬R (P.e (F x))∧pathStep x (F x) := by
      obtain ⟨hn,he⟩:=hrest x hx
      exact ⟨fun h=>hn ((hRpath _).mp h).2,he⟩
    refine efficient_lift P hm r M hM B R (fun _ _ hx hy=>⟨hx.1,hx.2.trans hy⟩) ∅ (by simp) ?_ hRroot F hFi hfix hstep
    intro x
    rw [hRpath,hRroot]
    simp
  · have ha:a≠B.s:=hc.1
    have hab:a.val<b.val:=hc.2.1
    have ham:B.mate a=b:=hc.2.2.1
    have hb:b≠B.s:=ham ▸ B.retained a ha
    have hne:a≠b:=fun h=>by have he:=congrArg Fin.val h; omega
    obtain ⟨F,hFi,hfix,hFa,hFb,hretain,hpath⟩:=valid_chord_fin hab ha hb hf
    let C (v:Fin n) := R v ∨ (H).Reachable (P.e a) v
    have hCr:C r↔r∉Set.range P.e := by
      change R r∨(H).Reachable (P.e a) r↔_
      exact ⟨fun he=>he.elim hRroot.mp (fun h=>False.elim (compressed_component_no_root P hm r M hM B a ha h)),
        fun h=>Or.inl (hRroot.mpr h)⟩
    have hCpath (x:Fin (2*m+1)) : C (P.e x)↔(C r∧x=B.s)∨x∈({a,b}:Finset (Fin (2*m+1))) := by
      change R (P.e x)∨(H).Reachable (P.e a) (P.e x)↔_
      rw [hRpath,hCr,compressed_component_path P hm r M hM B a x ha,ham]
      simp only [Finset.mem_insert,Finset.mem_singleton]
    have hstep (x:Fin (2*m+1)) (hx:x≠B.s) (hn:¬C (P.e x)) :
        ¬C (P.e (F x))∧pathStep x (F x) := by
      have hxa:x≠a:=fun he=>hn ((hCpath _).mpr (Or.inr (by simp [he])))
      have hxb:x≠b:=fun he=>hn ((hCpath _).mpr (Or.inr (by simp [he])))
      have hFa' : F x≠a := fun he=>hxb (hFi.injective (he.trans hFb.symm))
      have hFb' : F x≠b := fun he=>hxa (hFi.injective (he.trans hFa.symm))
      refine ⟨?_,hpath x hx hxa hxb⟩
      intro h
      rcases (hCpath _).mp h with ⟨_,he⟩|he
      · exact hretain x hx he
      · exact (Finset.mem_insert.mp he).elim hFa' (fun hh=>hFb' (Finset.mem_singleton.mp hh))
    exact efficient_lift P hm r M hM B C
      (fun _ _ hx hy=>hx.elim (fun h=>Or.inl ⟨h.1,h.2.trans hy⟩) (fun h=>Or.inr (h.trans hy)))
      {a,b} (Finset.card_insert_le _ _ |>.trans (by simp)) hCpath hCr F hFi hfix hstep

omit B

/-- No previously given normalization or virtual graph is assumed:
starting from the original pair of endpoint matchings, every original
third-root matching admits an efficient lifted original matching. -/
theorem original_optimal_component_selection :
    Nonempty (EfficientMatching P g r M) := by
  obtain ⟨B⟩:=original_compressed_boundary P hm r M hM
  exact optimal_component_selection P hm r M hM B hu

#print axioms optimal_component_selection
#print axioms original_optimal_component_selection
end
end LovaszMin.BoundaryComponents
