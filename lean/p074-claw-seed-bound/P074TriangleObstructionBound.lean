/- P074: sharp order bound for the specific degree-three-triangle
   obstruction in the original forbidden-pair class. UNCOMPILED.
   Not an upper bound for all failures of Z3-connectivity. -/
import P074OuterStructure
namespace P074
open Finset SimpleGraph
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

theorem degree_three_triangle_order_le12 (G : SimpleGraph V) (hc : NoClaw G)
    (h2 : NoTwoTriangles G) (hδ : ∀ v,3≤G.degree v)
    (T : Finset V) (hT : G.IsNClique 3 T) (h3 : ∀ t∈T,G.degree t=3) :
    Fintype.card V≤12 := by
  classical
  let U := T.biUnion (fun t=>G.neighborFinset t\T)
  let B := Finset.univ\(T∪U)
  have hTU : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro v hv hvU
    obtain ⟨t,ht,hv'⟩ := Finset.mem_biUnion.mp hvU
    exact (Finset.mem_sdiff.mp hv').2 hv
  have hUcard : U.card≤3 := by
    have hlocal : ∀ t∈T,(G.neighborFinset t\T).card≤1 := by
      intro t ht
      have hsub : T.erase t⊆G.neighborFinset t := by
        intro v hv
        exact (G.mem_neighborFinset t v).mpr
          (hT.isClique ht (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm)
      have hdis : Disjoint (T.erase t) (G.neighborFinset t\T) := by
        exact Finset.disjoint_left.mpr (fun v h1 h2=>(Finset.mem_sdiff.mp h2).2 (Finset.mem_of_mem_erase h1))
      have hAll : (T.erase t)∪(G.neighborFinset t\T)⊆G.neighborFinset t :=
        Finset.union_subset hsub Finset.sdiff_subset
      have hcard := Finset.card_le_card hAll
      rw [Finset.card_union_of_disjoint hdis,Finset.card_erase_of_mem ht,hT.card_eq,
        SimpleGraph.card_neighborFinset_eq_degree,h3 t ht] at hcard
      omega
    calc
      U.card≤∑ t∈T,(G.neighborFinset t\T).card := Finset.card_biUnion_le
      _ ≤ ∑ _t∈T,1 := Finset.sum_le_sum hlocal
      _ = 3 := by simp [hT.card_eq]
  have hBT : ∀ b∈B,b∉T := by
    intro b hb hbt
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union.mpr (Or.inl hbt))
  have hBU : ∀ b∈B,b∉U := by
    intro b hb hbu
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union.mpr (Or.inr hbu))
  have hanti : ∀ b∈B,∀ t∈T,¬G.Adj b t := by
    intro b hb t ht hadj
    exact hBU b hb (Finset.mem_biUnion.mpr ⟨t,ht,
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset t b).mpr hadj.symm,hBT b hb⟩⟩)
  have htf : TriangleFreeOn G B := by
    intro a ha b hb c hcc hab hac hbc
    let W : Finset V := {a,b,c}
    have hW : G.IsNClique 3 W := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩
    have hWB : W⊆B := by
      intro v hv
      simp only [W,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    have hd : Disjoint T W := Finset.disjoint_left.mpr (fun v hvt hvw=>hBT v (hWB hvw) hvt)
    obtain ⟨t,ht,w,hw,he⟩ := h2 T W hT hW hd
    exact hanti w (hWB hw) t ht he.symm
  have hinside : ∀ b∈B,(neighborsIn G B b).card≤2 := by
    intro b hb
    by_contra! hh
    obtain ⟨a,ha,c,hcc,d,hd,hac,had,hcd⟩ := Finset.two_lt_card.mp hh
    have ha' := Finset.mem_filter.mp ha
    have hc' := Finset.mem_filter.mp hcc
    have hd' := Finset.mem_filter.mp hd
    rcases hc b a c d ha'.2 hc'.2 hd'.2 hac had hcd with e|e|e
    · exact htf b hb a ha'.1 c hc'.1 ha'.2 hc'.2 e
    · exact htf b hb a ha'.1 d hd'.1 ha'.2 hd'.2 e
    · exact htf b hb c hc'.1 d hd'.1 hc'.2 hd'.2 e
  have htouch : ∀ b∈B,∃ u∈U,G.Adj u b := by
    intro b hb
    by_contra! hn
    have hsub : G.neighborFinset b⊆neighborsIn G B b := by
      intro v hv
      have he := (G.mem_neighborFinset b v).mp hv
      have hvT : v∉T := fun ht=>hanti b hb v ht he
      have hvU : v∉U := fun hu=>hn v hu he.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,he⟩
      exact fun hh=>(Finset.mem_union.mp hh).elim hvT hvU
    have hh := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hh
    exact (Nat.not_le_of_lt (show 2<G.degree b by have := hδ b; omega))
      (hh.trans (hinside b hb))
  have hcharge : ∀ u∈U,(neighborsIn G B u).card≤2 := by
    intro u hu
    obtain ⟨t,ht,hu'⟩ := Finset.mem_biUnion.mp hu
    have hut := ((G.mem_neighborFinset t u).mp (Finset.mem_sdiff.mp hu').1).symm
    have hcl : G.IsClique (neighborsIn G B u : Set V) := by
      intro x hx y hy hxy
      have hx' := Finset.mem_filter.mp (show x∈neighborsIn G B u from hx)
      have hy' := Finset.mem_filter.mp (show y∈neighborsIn G B u from hy)
      have hxt : x≠t := fun h=>hBT x hx'.1 (h.symm ▸ ht)
      have hyt : y≠t := fun h=>hBT y hy'.1 (h.symm ▸ ht)
      rcases hc u x y t hx'.2 hy'.2 hut hxy hxt hyt with e|e|e
      · exact e
      · exact (hanti x hx'.1 t ht e).elim
      · exact (hanti y hy'.1 t ht e).elim
    by_contra! hh
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp hh
    exact htf x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      z (Finset.mem_filter.mp hz).1 (hcl hx hy hxy) (hcl hx hz hxz) (hcl hy hz hyz)
  have hcover : B⊆U.biUnion (fun u=>neighborsIn G B u) := by
    intro b hb
    obtain ⟨u,hu,he⟩ := htouch b hb
    exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨hb,he⟩⟩
  have hBcard : B.card≤2*U.card := by
    calc
      B.card≤(U.biUnion (fun u=>neighborsIn G B u)).card := Finset.card_le_card hcover
      _ ≤ ∑ u∈U,(neighborsIn G B u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u∈U,2 := Finset.sum_le_sum hcharge
      _ = 2*U.card := by simp [mul_comm]
  have hB := Finset.card_sdiff_of_subset (Finset.subset_univ (T∪U))
  change B.card=(Finset.univ : Finset V).card-(T∪U).card at hB
  rw [Finset.card_union_of_disjoint hTU,hT.card_eq,Finset.card_univ] at hB
  have hTUcard : 3+U.card≤Fintype.card V := by
    have hh := Finset.card_le_univ (T∪U)
    rw [Finset.card_union_of_disjoint hTU,hT.card_eq] at hh
    exact hh
  omega

#print axioms degree_three_triangle_order_le12
end P074
