import LovaszReplacementFin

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

def rootBranch (v:Fin n) : Prop := r∉Set.range P.e ∧ (H).Reachable r v

theorem rootBranch_root : rootBranch P hm r M hM r↔r∉Set.range P.e := by
  exact ⟨And.left,fun h=>⟨h,SimpleGraph.Reachable.refl _⟩⟩

theorem rootBranch_path (x:Fin (2*m+1)) :
    rootBranch P hm r M hM (P.e x) ↔ (r∉Set.range P.e ∧ x=B.s) := by
  constructor
  · rintro ⟨hr,hreach⟩
    have hneq : P.e x≠r := fun he=>hr ⟨x,he⟩
    have ha : Active Q M r := ⟨Or.inr ((mate_fixed_iff hM _).mpr rfl),
      fun hh=>hr ((complementMate_spec P hm).2 _ |>.mp hh.1)⟩
    have hEq := endpointMate_unique Q M _ _ r (P.e x) ha hneq
      (Or.inl (path_fixed_Q P hm x)) hreach
    rcases B.root with h|⟨_,hs⟩
    · exact False.elim (hr ⟨B.s,h⟩)
    · exact ⟨hr,P.e.injective (hEq.trans hs)⟩
  · rintro ⟨hr,rfl⟩
    have ha : Active Q M r := ⟨Or.inr ((mate_fixed_iff hM _).mpr rfl),
      fun hh=>hr ((complementMate_spec P hm).2 _ |>.mp hh.1)⟩
    have hh := (endpointMate_spec Q M (complementMate_spec P hm).1 (mate_involution hM) r ha).2.2
    rcases B.root with he|⟨_,hs⟩
    · exact False.elim (hr ⟨B.s,he⟩)
    · rw [hs] at hh
      exact ⟨hr,hh⟩

/-- Every genuine consecutive path edge belongs to one of the two
endpoint matching functions in the required direction. -/
theorem path_step_base_mate (x y:Fin (2*m+1)) (h:pathStep x y) :
    P.e y=ms 1 (P.e x) ∨ P.e y=ms 2 (P.e x) := by
  rcases h with he|he
  · have hh:=P.follows x.val (by omega)
    have hxy : (⟨x.val+1,by omega⟩:Fin (2*m+1))=y := Fin.ext he
    rw [hxy] at hh
    by_cases hp:x.val%2=0
    · exact Or.inl (by simpa [pathColor,hp] using hh.symm)
    · exact Or.inr (by simpa [pathColor,hp] using hh.symm)
  · have hh:=P.follows y.val (by omega)
    have hxy : (⟨y.val+1,by omega⟩:Fin (2*m+1))=x := Fin.ext he
    rw [hxy] at hh
    have hv := (congrArg (ms (pathColor y.val)) hh).symm.trans
      (mate_involution (hm (pathColor y.val)) (P.e y))
    by_cases hp:y.val%2=0
    · exact Or.inl (by simpa [pathColor,hp] using hv.symm)
    · exact Or.inr (by simpa [pathColor,hp] using hv.symm)

def pathSet (P:SharedPairPath roots ms m) : Finset (Fin n) :=
  Finset.univ.image P.e

structure EfficientMatching (P:SharedPairPath roots ms m) (g:Graph n) (r:Fin n)
    (M:Fin n→Fin n) where
  N : Fin n→Fin n
  good : Matching g (some r) N
  chosen : Finset (Fin n)
  closed : ∀ v∈chosen,M v∈chosen
  selected : ∀ v∈chosen,N v=M v
  unchanged : ∀ v∉chosen,v≠r→N v=ms 1 v∨N v=ms 2 v
  boundary_count : (chosen∩pathSet P).card≤2+(if r∈chosen then 1 else 0)

/-- A component-closed selection with at most two chord endpoints
plus the optional root branch produces an actual efficient matching.
Only finite-set incidence and the already proved lift are used. -/
theorem efficient_lift (C:Fin n→Prop) (hC:∀ x y,C x→(H).Reachable x y→C y)
    (A:Finset (Fin (2*m+1))) (hA:A.card≤2)
    (hCp:∀ x,C (P.e x)↔(C r ∧ x=B.s)∨x∈A)
    (hCr:C r↔r∉Set.range P.e)
    (f:Fin (2*m+1)→Fin (2*m+1)) (hf:Function.Involutive f)
    (hfix:∀ x,f x=x↔x=B.s)
    (hstep:∀ x,x≠B.s→¬C (P.e x)→¬C (P.e (f x))∧pathStep x (f x)) :
    Nonempty (EfficientMatching P g r M) := by
  have hroot:C r∨r∈Set.range P.e := by
    by_cases h:r∈Set.range P.e
    · exact Or.inr h
    · exact Or.inl (hCr.mpr h)
  have hpathRoot (x) (hx:¬C (P.e x)) : f x=x↔P.e x=r := by
    rw [hfix]
    constructor
    · rintro rfl
      rcases B.root with he|⟨hn,_⟩
      · exact he
      · exact False.elim (hx ((hCp _).mpr (Or.inl ⟨hCr.mpr hn,rfl⟩)))
    · intro he
      by_contra hh
      exact compressed_root_ne P hm r M hM B x hh he
  have hclosed (x) (hx:¬C (P.e x)) : ¬C (P.e (f x)) := by
    by_cases he:x=B.s
    · subst x; rw [(hfix _).mpr rfl]; exact hx
    · exact (hstep x he hx).1
  have hedge (x) (hx:¬C (P.e x)) (hne:P.e x≠r) : g.adj (P.e x) (P.e (f x))=true := by
    have hs:x≠B.s:=fun he=>hne ((hpathRoot x hx).mp ((hfix x).mpr he))
    exact path_step_actual P hm _ _ (hstep x hs hx).2
  obtain ⟨N,hN,hnM,hnP,hnQ⟩:=lift_selected_components P hm r M hM C hC r f hf hroot
    (fun _ _=>Iff.rfl) hpathRoot hclosed hedge
  let S := Finset.univ.filter C
  have hmem (v):v∈S↔C v :=
    ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hpathmem (v):v∈pathSet P↔v∈Set.range P.e := by
    constructor
    · intro h; obtain ⟨x,_,he⟩:=Finset.mem_image.mp h; exact ⟨x,he⟩
    · rintro ⟨x,rfl⟩; exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have hSclosed (v) (hv:v∈S):M v∈S :=
    (hmem _).mpr (hC _ _ ((hmem _).mp hv) (q_reachable Q M _ _ v))
  have hun (v) (hv:v∉S) (hr:v≠r) : N v=ms 1 v∨N v=ms 2 v := by
    have hc:¬C v:=fun h=>hv ((hmem _).mpr h)
    by_cases h:v∈Set.range P.e
    · obtain ⟨x,rfl⟩:=h
      have hx:x≠B.s:=fun he=>hr ((hpathRoot x hc).mp ((hfix x).mpr he))
      rw [hnP x hc]
      exact path_step_base_mate P hm r M hM _ _ (hstep x hx hc).2
    · exact Or.inl ((hnQ _ hc h).trans (by simp [complementMate,h]))
  let U := if C r then insert B.s A else A
  have hsub : S∩pathSet P⊆U.image P.e := by
    intro v hv
    obtain ⟨x,rfl⟩ := (hpathmem _).mp (Finset.mem_inter.mp hv).2
    have hc: C (P.e x):=(hmem _).mp (Finset.mem_inter.mp hv).1
    have hx : x∈U := by
      rcases (hCp x).mp hc with ⟨hr,hx⟩|hx
      · simp [U,hr,hx]
      · by_cases hr:C r <;> simp [U,hr,hx]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hUcard : U.card≤2+(if r∈S then 1 else 0) := by
    by_cases hr:C r
    · have hmemr := (hmem _).mpr hr
      simp only [U,hr,if_true,hmemr]
      have h := Finset.card_insert_le B.s A
      omega
    · have hmemr : r∉S := fun h=>hr ((hmem _).mp h)
      simp only [U,hr,if_false,hmemr]
      omega
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ P.e.injective] at hcount
  exact ⟨⟨N,hN,S,hSclosed,fun v hv=>hnM _ ((hmem _).mp hv),hun,hcount.trans hUcard⟩⟩

#print axioms rootBranch_path
#print axioms path_step_base_mate
#print axioms efficient_lift
end
end LovaszMin.BoundaryComponents
