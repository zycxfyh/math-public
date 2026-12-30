/- P074 candidate: UNCOMPILED. Structural improvement of Liao Thm 4.1
   K6-clique seed; no claim of an independently formalized flow theorem. -/
import P074BoundaryCore
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace P074
open SimpleGraph Finset
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

/-- For an adjacent ordered pair of triangle vertices, its exclusive
attachment class is a clique; adjoining its first endpoint gives ≤5. -/
theorem attachment_class_bound (G : SimpleGraph V) (hc : NoClaw G)
    (h6 : G.CliqueFree 6) (T : Finset V) {t u : V}
    (ht : t∈T) (hu : u∈T) (htu : G.Adj t u) :
    ((Finset.univ\T).filter (fun a=>G.Adj t a ∧ ¬G.Adj u a)).card≤4 := by
  let F := (Finset.univ\T).filter (fun a=>G.Adj t a ∧ ¬G.Adj u a)
  have hf : G.IsClique (F : Set V) := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp (show a∈F from ha)
    have hb' := Finset.mem_filter.mp (show b∈F from hb)
    have hau : a≠u := fun h=> (Finset.mem_sdiff.mp ha'.1).2 (h.symm ▸ hu)
    have hbu : b≠u := fun h=> (Finset.mem_sdiff.mp hb'.1).2 (h.symm ▸ hu)
    rcases hc t a b u ha'.2.1 hb'.2.1 htu hab hau hbu with h|h|h
    · exact h
    · exact (ha'.2.2 h.symm).elim
    · exact (hb'.2.2 h.symm).elim
  have hti : t∉F := fun h=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 ht
  have hF : G.IsClique (↑(insert t F) : Set V) := by
    rw [Finset.coe_insert]
    exact hf.insert (fun a ha _=>(Finset.mem_filter.mp (show a∈F from ha)).2.1)
  have hcard := clique_card_bound G h6 (insert t F) hF
  rw [Finset.card_insert_of_notMem hti] at hcard
  exact by change F.card≤4; omega

/-- The vertices adjacent to all of a fixed triangle are both triangle-free
and independent-triple-free if K6 and the claw are forbidden. -/
theorem common_triangle_bound (G : SimpleGraph V) (hc : NoClaw G)
    (h6 : G.CliqueFree 6) (T C : Finset V) (hT : G.IsNClique 3 T)
    (hdis : Disjoint T C) (hcross : ∀ t∈T,∀ c∈C,G.Adj t c) : C.card≤5 := by
  apply triangle_indep_triple_free_card G C
  · intro a ha b hb c hcc hab hac hbc
    let U : Finset V := {a,b,c}
    have hU : G.IsNClique 3 U := by
      exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩
    have hsub : U⊆C := by
      intro w hw
      simp only [U,Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> assumption
    have hd : Disjoint T U := hdis.mono_right hsub
    have hcl : G.IsClique (↑(T∪U) : Set V) := by
      intro x hx y hy hne
      rcases Finset.mem_union.mp (show x∈T∪U from hx) with hx|hx <;>
        rcases Finset.mem_union.mp (show y∈T∪U from hy) with hy|hy
      · exact hT.isClique hx hy hne
      · exact hcross x hx y (hsub hy)
      · exact (hcross y hy x (hsub hx)).symm
      · exact hU.isClique hx hy hne
    have hcard : (T∪U).card=6 := by rw [Finset.card_union_of_disjoint hd,hT.card_eq,hU.card_eq]
    exact h6 (T∪U) ⟨hcl,hcard⟩
  · obtain ⟨t,ht⟩ := Finset.card_pos.mp (by rw [hT.card_eq]; decide)
    intro x hx y hy z hz hxy hxz hyz
    exact hc t x y z (hcross t ht x hx) (hcross t ht y hy)
      (hcross t ht z hz) hxy hxz hyz

theorem anticomplete_triangle_free (G : SimpleGraph V) (h2 : NoTwoTriangles G)
    (T B : Finset V) (hT : G.IsNClique 3 T) (hdis : Disjoint T B)
    (hcross : ∀ t∈T,∀ b∈B,¬G.Adj t b) : TriangleFreeOn G B := by
  intro x hx y hy z hz hxy hxz hyz
  let U : Finset V := {x,y,z}
  have hU : G.IsNClique 3 U := SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩
  have hsub : U⊆B := by
    intro w hw
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  obtain ⟨a,ha,b,hb,he⟩ := h2 T U hT hU (hdis.mono_right hsub)
  exact hcross a ha b (hsub hb) he

/-- Remote vertices are charged to at most two neighbors per attachment
vertex. The triangle partition is given as actual finite subsets. -/
theorem remote_count (G : SimpleGraph V) (hc : NoClaw G)
    (hδ : ∀ v,3≤G.degree v) (T A B : Finset V)
    (hpart : ∀ v,v∈T ∨ v∈A ∨ v∈B)
    (hdis : Disjoint T B) (hTf : TriangleFreeOn G B)
    (hcross : ∀ t∈T,∀ b∈B,¬G.Adj t b)
    (hattach : ∀ a∈A,∃ t∈T,G.Adj t a) : B.card≤2*A.card := by
  have hcapped : ∀ a∈A,(B.filter (fun b=>G.Adj a b)).card≤2 := by
    intro a ha
    obtain ⟨t,ht,hta⟩ := hattach a ha
    by_contra! hbig
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp hbig
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hz' := Finset.mem_filter.mp hz
    have adjpair : ∀ u∈B,∀ v∈B,G.Adj a u → G.Adj a v → u≠v → G.Adj u v := by
      intro u hu v hv hau hav huv
      have hut : u≠t := fun h=>Finset.disjoint_left.mp hdis ht (h ▸ hu)
      have hvt : v≠t := fun h=>Finset.disjoint_left.mp hdis ht (h ▸ hv)
      rcases hc a u v t hau hav hta.symm huv hut hvt with h|h|h
      · exact h
      · exact (hcross t ht u hu h.symm).elim
      · exact (hcross t ht v hv h.symm).elim
    exact hTf x hx'.1 y hy'.1 z hz'.1
      (adjpair x hx'.1 y hy'.1 hx'.2 hy'.2 hxy)
      (adjpair x hx'.1 z hz'.1 hx'.2 hz'.2 hxz)
      (adjpair y hy'.1 z hz'.1 hy'.2 hz'.2 hyz)
  have hsub : B⊆A.biUnion (fun a=>B.filter (fun b=>G.Adj a b)) := by
    intro b hb
    obtain ⟨u,v,hbu,hbv,huv⟩ := vertex_in_triangle G hc hδ b
    have hnotT : ∀ w,G.Adj b w → w∉T := fun w hw hT=>hcross w hT b hb hw.symm
    rcases (hpart u).resolve_left (hnotT u hbu) with hu|hu
    · exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨hb,hbu.symm⟩⟩
    · rcases (hpart v).resolve_left (hnotT v hbv) with hv|hv
      · exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨hb,hbv.symm⟩⟩
      · exact (hTf b hb u hu v hv hbu hbv huv).elim
  calc
    B.card ≤ (A.biUnion (fun a=>B.filter (fun b=>G.Adj a b))).card := Finset.card_le_card hsub
    _ ≤ ∑ a∈A,(B.filter (fun b=>G.Adj a b)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a∈A,2 := Finset.sum_le_sum hcapped
    _ = 2*A.card := by simp [mul_comm]

/-- Actual strengthened structural estimate, with native forbidden pattern
hypotheses and no K6. No group-connectivity premise is inserted. -/
theorem no_k6_order_le54 (G : SimpleGraph V) (hc : NoClaw G)
    (h2 : NoTwoTriangles G) (hδ : ∀ v,3≤G.degree v) (h6 : G.CliqueFree 6) :
    Fintype.card V≤54 := by
  by_contra! h55
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let x := Classical.arbitrary V
  obtain ⟨y,z,hxy,hxz,hyz⟩ := vertex_in_triangle G hc hδ x
  let T : Finset V := {x,y,z}
  have hT : G.IsNClique 3 T := SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩
  let O := Finset.univ\T
  let A := O.filter (fun a=>G.Adj x a ∨ G.Adj y a ∨ G.Adj z a)
  let B := O.filter (fun a=>¬(G.Adj x a ∨ G.Adj y a ∨ G.Adj z a))
  let C := O.filter (fun a=>G.Adj x a ∧ G.Adj y a ∧ G.Adj z a)
  let R := O.filter (fun a=>(G.Adj x a ∨ G.Adj y a ∨ G.Adj z a)∧
      ¬(G.Adj x a ∧ G.Adj y a ∧ G.Adj z a))
  have hxa : x∈T := by simp [T]
  have hya : y∈T := by simp [T]
  have hza : z∈T := by simp [T]
  have h01 : (O.filter (fun a=>G.Adj x a∧¬G.Adj y a)).card≤4 :=
    attachment_class_bound G hc h6 T hxa hya hxy
  have h02 : (O.filter (fun a=>G.Adj x a∧¬G.Adj z a)).card≤4 :=
    attachment_class_bound G hc h6 T hxa hza hxz
  have h10 : (O.filter (fun a=>G.Adj y a∧¬G.Adj x a)).card≤4 :=
    attachment_class_bound G hc h6 T hya hxa hxy.symm
  have h12 : (O.filter (fun a=>G.Adj y a∧¬G.Adj z a)).card≤4 :=
    attachment_class_bound G hc h6 T hya hza hyz
  have h20 : (O.filter (fun a=>G.Adj z a∧¬G.Adj x a)).card≤4 :=
    attachment_class_bound G hc h6 T hza hxa hxz.symm
  have h21 : (O.filter (fun a=>G.Adj z a∧¬G.Adj y a)).card≤4 :=
    attachment_class_bound G hc h6 T hza hya hyz.symm
  have hR := proper_attach_count O (G.Adj x) (G.Adj y) (G.Adj z)
  change 2*R.card=_ at hR
  have hRc : R.card≤12 := by omega
  have hTC : Disjoint T C := by
    refine Finset.disjoint_left.mpr ?_
    intro v ht hCv
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hCv).1).2 ht
  have hTCall : ∀ t∈T,∀ c∈C,G.Adj t c := by
    intro t ht c hCv
    have hh := (Finset.mem_filter.mp hCv).2
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  have hCc := common_triangle_bound G hc h6 T C hT hTC hTCall
  have hCeq : A.filter (fun a=>G.Adj x a∧G.Adj y a∧G.Adj z a)=C := by
    ext w
    simp [A,C] <;> tauto
  have hReq : A.filter (fun a=>¬(G.Adj x a∧G.Adj y a∧G.Adj z a))=R := by
    ext w
    simp [A,R] <;> tauto
  have hAR := Finset.card_filter_add_card_filter_not (s:=A)
    (fun a=>G.Adj x a∧G.Adj y a∧G.Adj z a)
  rw [hCeq,hReq] at hAR
  have hAc : A.card≤17 := by omega
  have hTB : Disjoint T B := by
    refine Finset.disjoint_left.mpr ?_
    intro v ht hb
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2 ht
  have hTBnone : ∀ t∈T,∀ b∈B,¬G.Adj t b := by
    intro t ht b hb he
    have hh := (Finset.mem_filter.mp hb).2
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact hh (Or.inl he)
    · exact hh (Or.inr (Or.inl he))
    · exact hh (Or.inr (Or.inr he))
  have hBfree := anticomplete_triangle_free G h2 T B hT hTB hTBnone
  have hpart : ∀ v:V,v∈T ∨ v∈A ∨ v∈B := by
    intro v
    by_cases hv:v∈T
    · exact Or.inl hv
    · have ho : v∈O := by simp [O,hv]
      by_cases h : G.Adj x v ∨ G.Adj y v ∨ G.Adj z v
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨ho,h⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨ho,h⟩))
  have hat : ∀ a∈A,∃ t∈T,G.Adj t a := by
    intro a ha
    rcases (Finset.mem_filter.mp ha).2 with h|h|h
    · exact ⟨x,hxa,h⟩
    · exact ⟨y,hya,h⟩
    · exact ⟨z,hza,h⟩
  have hBc := remote_count G hc hδ T A B hpart hTB hBfree hTBnone hat
  have hAB : A.card+B.card=O.card :=
    Finset.card_filter_add_card_filter_not (s:=O) _
  have hOT : O.card+T.card=Fintype.card V := by
    simpa only [O,Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  have ht3 := hT.card_eq
  omega

theorem order_ge55_has_k6 (G : SimpleGraph V) (hc : NoClaw G)
    (h2 : NoTwoTriangles G) (hδ : ∀ v,3≤G.degree v)
    (hn : 55≤Fintype.card V) : ∃ T : Finset V,G.IsNClique 6 T := by
  by_contra! h
  have h6 : G.CliqueFree 6 := h
  have hb := no_k6_order_le54 G hc h2 hδ h6
  omega

#print axioms attachment_class_bound
#print axioms common_triangle_bound
#print axioms anticomplete_triangle_free
#print axioms remote_count
#print axioms no_k6_order_le54
#print axioms order_ge55_has_k6
end P074
