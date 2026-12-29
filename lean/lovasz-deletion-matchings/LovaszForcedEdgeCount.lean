import LovaszTwoUniqueBound

namespace LovaszMin.MateEdgeCount
open Classical BasisCatalog
open scoped BigOperators
noncomputable section

/-- Two different original near-perfect matchings on 13 vertices
disagree at at least four vertices and have at most four common edges.
Reuse the already verified generic disagreement-four theorem, rather
than enumerating possible matchings. -/
theorem different_common_le_four {g:Graph 13} {r:Fin 13} {p q:Fin 13→Fin 13}
    (hp:Matching g (some r) p) (hq:Matching g (some r) q) (hne:p≠q) :
    (mateEdges p∩mateEdges q).card≤4 := by
  let S := Finset.univ.filter (fun v=>v≠r∧p v=q v)
  let D := Finset.univ.filter (fun v=>p v≠q v)
  have hD:4≤D.card:=FourSmallGeneral.disagreement_four hp hq hne
  have hsub : S⊆(Dᶜ).erase r := by
    intro v hv
    obtain ⟨hne,he⟩:=(Finset.mem_filter.mp hv).2
    exact Finset.mem_erase.mpr ⟨hne,Finset.mem_compl.mpr (fun h=>(Finset.mem_filter.mp h).2 he)⟩
  have hrc:r∈Dᶜ:=Finset.mem_compl.mpr (fun h=>(Finset.mem_filter.mp h).2
    (((mate_fixed_iff hp r).mpr rfl).trans ((mate_fixed_iff hq r).mpr rfl).symm))
  have hs:=Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hrc] at hs
  have hsum:=Finset.card_add_card_compl D
  simp only [Fintype.card_fin] at hsum
  have hclosed (v) (hv:v∈S):p v∈S := by
    obtain ⟨hne,he⟩:=(Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · intro h
      exact hne ((mate_involution hp v).symm.trans (by rw [h,(mate_fixed_iff hp r).mpr rfl]))
    · rw [mate_involution hp,he,mate_involution hq]
  have hfix:(S.filter fun v=>p v≠v)=S := by
    ext v
    exact ⟨fun h=>(Finset.mem_filter.mp h).1,fun h=>Finset.mem_filter.mpr
      ⟨h,fun he=>(Finset.mem_filter.mp h).2.1 ((mate_fixed_iff hp v).mp he)⟩⟩
  have hcount:=mateEdgesOn_card S p (mate_involution hp) hclosed
  rw [hfix] at hcount
  have he : mateEdges p∩mateEdges q=mateEdgesOn S p := by
    ext ed
    obtain ⟨a,b⟩:=ed
    by_cases hab:a=b
    · subst b
      have noloop (T:Finset (Fin 13)) (P:Fin 13→Fin 13) : s(a,a)∉mateEdgesOn T P := by
        intro h
        obtain ⟨v,hv,he⟩:=Finset.mem_image.mp h
        have hl:v<P v:=(Finset.mem_filter.mp hv).2
        rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
          exact (lt_irrefl _) (h1 ▸ (h2 ▸ hl))
      exact ⟨fun h=>False.elim (noloop _ _ (Finset.mem_inter.mp h).1),fun h=>False.elim (noloop _ _ h)⟩
    · rw [Finset.mem_inter,mateEdges_mem_iff (mate_involution hp) _ _ hab,
        mateEdges_mem_iff (mate_involution hq) _ _ hab,
        mateEdgesOn_mem_iff (mate_involution hp) hclosed _ _ hab]
      constructor
      · rintro ⟨ha,hb⟩
        have hne:a≠r:=fun h=>hab (((mate_fixed_iff hp a).mpr h).symm.trans ha)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,ha.trans hb.symm⟩,ha⟩
      · rintro ⟨hS,he⟩
        exact ⟨he,((Finset.mem_filter.mp hS).2.2).symm.trans he⟩
  rw [he]
  omega

def forcedEdges {n:Nat} (g:Graph n) (r:Fin n) (p:Fin n→Fin n) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.filter (fun v=>v<p v∧¬Perfect (removeEdge g v (p v)) (some r))).image (fun v=>s(v,p v))

theorem forced_subset {n:Nat} {g:Graph n} {r:Fin n} {p:Fin n→Fin n} :
    forcedEdges g r p⊆mateEdges p := by
  apply Finset.image_subset_image
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2.1⟩

theorem forced_pair_subset {n:Nat} {g:Graph n} {r:Fin n} {p q:Fin n→Fin n}
    (hq:Matching g (some r) q) : forcedEdges g r p⊆mateEdges p∩mateEdges q := by
  intro ed he
  refine Finset.mem_inter.mpr ⟨forced_subset he,?_⟩
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨hl,hforce⟩:=(Finset.mem_filter.mp hv).2
  exact (mateEdges_mem_iff (mate_involution hq) _ _ (ne_of_lt hl)).mpr
    (FourGenericPrune.forced_orientation hforce hq)

theorem forced_card_bound {g:Graph 13} {r:Fin 13} {p:Fin 13→Fin 13}
    (hp:Matching g (some r) p) :
    (forcedEdges g r p).card≤(if RootUnique g r p then 6 else 4) := by
  by_cases hu:RootUnique g r p
  · simp only [hu,if_true]
    have h:=Finset.card_le_card (forced_subset (g:=g) (r:=r) (p:=p))
    have hc:=matching_edges_card hp
    omega
  · simp only [hu,if_false]
    have hx:∃ q,Matching g (some r) q∧q≠p := by
      by_contra! hn
      exact hu hn
    obtain ⟨q,hq,hne⟩:=hx
    exact (Finset.card_le_card (forced_pair_subset hq)).trans
      (different_common_le_four hp hq hne.symm)

theorem forced_family_cover {n:Nat} {g:Graph n} (X:Finset (Fin n)) (hmin:RootMinimal g X)
    (P:Fin n→Fin n→Fin n) (hP:∀ r∈X,Matching g (some r) (P r)) :
    (decode g).edgeFinset⊆X.biUnion (fun r=>forcedEdges g r (P r)) := by
  intro ed he
  obtain ⟨a,b⟩:=ed
  have hab:g.adj a b=true:=SimpleGraph.mem_edgeFinset.mp he
  have hn:a≠b:=by intro h; subst b; rw [g.loopless] at hab; contradiction
  rcases lt_or_gt_of_ne hn with hl|hl
  · obtain ⟨r,hr,hforce⟩:=hmin a b hab
    have hm:=FourGenericPrune.forced_orientation hforce (hP r hr)
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by simpa [hm] using hl,by simpa [hm] using hforce⟩,by rw [hm]⟩⟩
  · obtain ⟨r,hr,hforce⟩:=hmin b a (by rwa [g.symm])
    have hm:=FourGenericPrune.forced_orientation hforce (hP r hr)
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by simpa [hm] using hl,by simpa [hm] using hforce⟩,by rw [hm,Sym2.eq_swap]⟩⟩

#print axioms different_common_le_four
#print axioms forced_pair_subset
#print axioms forced_card_bound
#print axioms forced_family_cover
end
end LovaszMin.MateEdgeCount
