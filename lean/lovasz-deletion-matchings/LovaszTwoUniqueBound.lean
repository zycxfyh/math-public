import LovaszEfficientCharge
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LovaszMin.MateEdgeCount
open Classical BasisCatalog BoundaryComponents
open scoped BigOperators
noncomputable section

/-- Distinct actual singleton deletion roots, with edge-minimality
exactly inherited from the original matching problem. -/
def RootMinimal {n:Nat} (g:Graph n) (X:Finset (Fin n)) : Prop :=
  ∀ a b,g.adj a b=true→∃ r∈X,¬Perfect (removeEdge g a b) (some r)

def RootUnique {n:Nat} (g:Graph n) (r:Fin n) (M:Fin n→Fin n) : Prop :=
  ∀ N,Matching g (some r) N→N=M

theorem root_family_cover {n:Nat} {g:Graph n} (X:Finset (Fin n))
    (hmin:RootMinimal g X) (F:Fin n→Fin n→Fin n)
    (hF:∀ r∈X,Matching g (some r) (F r)) :
    (decode g).edgeFinset⊆X.biUnion (fun r=>mateEdges (F r)) := by
  intro ed he
  obtain ⟨a,b⟩:=ed
  have hg:g.adj a b=true:=SimpleGraph.mem_edgeFinset.mp he
  have hab:a≠b:=by intro h; subst b; rw [g.loopless] at hg; contradiction
  obtain ⟨r,hr,hfail⟩:=hmin a b hg
  have hm:=hF r hr
  have he : F r a=b := by
    by_contra hn
    have hn' : F r b≠a:=fun h=>hn ((congrArg (F r) h).symm.trans (mate_involution hm b))
    exact hfail ⟨F r,matching_survives hm hn hn'⟩
  exact Finset.mem_biUnion.mpr ⟨r,hr,(mateEdges_mem_iff (mate_involution hm) a b hab).mpr he⟩

theorem two_base_card {n:Nat} {g:Graph n} {a b:Fin n} {p q:Fin n→Fin n}
    (hp:Matching g (some a) p) (hq:Matching g (some b) q) :
    (mateEdges p∪mateEdges q).card=n-1-(mateEdges p∩mateEdges q).card := by
  have h1:=matching_edges_card hp
  have h2:=matching_edges_card hq
  have h:=Finset.card_inter_add_card_union (mateEdges p) (mateEdges q)
  omega

/-- Two distinct unique endpoint deletion matchings with c common
edges yield the universal exact upper bound
    |E| ≤ n−1−c + (|X|−2)(c+1).
No assumptions on the number of shared pairs, or on other root
matchings' uniqueness. The other tests are represented by actual
efficient lifted matchings rather than a finite enumeration. -/
theorem two_unique_edge_bound {n:Nat} {g:Graph n} (X:Finset (Fin n))
    (hmin:RootMinimal g X) (M:Fin n→Fin n→Fin n)
    (hM:∀ r∈X,Matching g (some r) (M r))
    (a b:Fin n) (ha:a∈X) (hb:b∈X) (hab:a≠b)
    (hua:RootUnique g a (M a)) (hub:RootUnique g b (M b)) :
    let c := (mateEdges (M a)∩mateEdges (M b)).card
    (decode g).edgeFinset.card≤n-1-c+(X.card-2)*(c+1) := by
  let B := mateEdges (M a)∪mateEdges (M b)
  let c := (mateEdges (M a)∩mateEdges (M b)).card
  let U := (X.erase a).erase b
  have hU (v:Fin n) : v∈U↔v∈X∧v≠a∧v≠b := by
    simp only [U,Finset.mem_erase]
    tauto
  have hUcard : U.card=X.card-2 := by
    unfold U
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm,hb⟩),Finset.card_erase_of_mem ha]
    omega
  have hBcard : B.card=n-1-c:=two_base_card (hM a ha) (hM b hb)
  have hex (v:Fin n) (hv:v∈U) :
      ∃ N,Matching g (some v) N∧(mateEdges N\B).card≤c+1 := by
    let q : I→Fin n := fun i=>if i=1 then a else if i=2 then b else v
    let ms : I→Fin n→Fin n:= fun i=>M (q i)
    have hq1 : q 1=a:=by simp [q]
    have hq2 : q 2=b:=by simp [q]
    have hq0 : q 0=v:=by simp [q]
    have h1 : ms 1=M a:=congrArg M hq1
    have h2 : ms 2=M b:=congrArg M hq2
    have hqinj : Function.Injective q := by
      have hva: v≠a := ((hU v).mp hv).2.1
      have hvb: v≠b := ((hU v).mp hv).2.2
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [q,hab.symm,hva.symm,hvb.symm]
    have hmatch (i:I) : Matching g (some (q i)) (ms i) := by
      apply hM
      fin_cases i <;> simp_all [q,hU]
    have huni (i:I) (hi:i=1∨i=2) : ∀ p,Matching g (some (q i)) p→p=ms i := by
      rcases hi with rfl|rfl
      · simpa only [hq1,h1,RootUnique] using hua
      · simpa only [hq2,h2,RootUnique] using hub
    obtain ⟨m,⟨P⟩⟩:=shared_pair_path_exists hmatch hqinj (huni 1 (Or.inl rfl))
    obtain ⟨E⟩:=original_optimal_component_selection P hmatch v (M v) (hM v ((hU v).mp hv).1) huni
    have hh:=efficient_extra_bound P hmatch v (M v) (hM v ((hU v).mp hv).1) E
    exact ⟨E.N,E.good,by simpa only [baseEdges,commonEdges,h1,h2,B,c] using hh⟩
  let F (v:Fin n) := if hv:v∈U then Classical.choose (hex v hv) else M v
  have hF (v) (hv:v∈X):Matching g (some v) (F v) := by
    by_cases hh:v∈U
    · simp only [F,dif_pos hh]
      exact (Classical.choose_spec (hex v hh)).1
    · simp [F,hh,hM v hv]
  have hFe (v) (hv:v∈U):(mateEdges (F v)\B).card≤c+1 := by
    simp only [F,dif_pos hv]
    exact (Classical.choose_spec (hex v hv)).2
  have hFa:F a=M a := by simp [F,U]
  have hFb:F b=M b := by simp [F,U,hab.symm]
  have hcover : (decode g).edgeFinset⊆B∪U.biUnion (fun v=>mateEdges (F v)\B) := by
    intro ed he
    obtain ⟨v,hv,hed⟩:=Finset.mem_biUnion.mp (root_family_cover X hmin F hF he)
    by_cases hvA:v=a
    · subst v; rw [hFa] at hed
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hed)))
    by_cases hvB:v=b
    · subst v; rw [hFb] at hed
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hed)))
    by_cases heB:ed∈B
    · exact Finset.mem_union.mpr (Or.inl heB)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨v,(hU v).mpr ⟨hv,hvA,hvB⟩,Finset.mem_sdiff.mpr ⟨hed,heB⟩⟩))
  have hsum : (U.biUnion (fun v=>mateEdges (F v)\B)).card≤U.card*(c+1) := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ v∈U,(c+1) := Finset.sum_le_sum hFe
      _ = _ := by simp
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [hBcard,hUcard] at *
  change (decode g).edgeFinset.card≤n-1-c+(X.card-2)*(c+1)
  omega

#print axioms root_family_cover
#print axioms two_unique_edge_bound
end
end LovaszMin.MateEdgeCount
