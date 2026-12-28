/- UNCOMPILED. Exact strict-upper enumeration of concrete supports.
   The p-1 selected pairs are precisely what makes each line forbidden
   by the original Möbius recurrence. -/
import Height4FamilyBridgeDraft
set_option autoImplicit false
open scoped BigOperators

namespace NCIHeight4.Block
open NCIHeight3.Poset
open NCIHeight4
open NCIHeight4.Mobius (P upper recurrence_upper)
open NCIHeight4.Family (point nonempty_ne_top)
noncomputable section
attribute [local instance] Classical.propDecidable
variable {X L : Type} [Fintype X] [DecidableEq X] (G : PlaneSupports X L)

def topNode : Closed G := ⟨∅,.empty⟩
def lineNode (l : L) : Closed G := ⟨G.line l,.line l⟩
def pairNode (l : L) (e : (G.pairs l : Type)) : Closed G :=
  ⟨e.val,.selected l e.val e.property⟩

theorem point_injective : Function.Injective (point G) := by
  intro q r h
  have he : ({q} : Finset X)={r} := congrArg Subtype.val h
  simpa using he

theorem pair_injective (l : L) : Function.Injective (pairNode G l) := by
  intro e f h
  exact Subtype.ext (congrArg (fun z : Closed G => z.val) h)

def pointNodes (T : Finset X) : Finset (Closed G) := T.image (point G)
def pairNodes (l : L) : Finset (Closed G) :=
  (G.pairs l).attach.image (pairNode G l)

theorem top_or_point (S : Closed G) (h : S.val.card ≤ 1) :
    S=topNode G ∨ ∃ q, S=point G q := by
  by_cases hz : S.val.card=0
  · exact Or.inl (Subtype.ext (Finset.card_eq_zero.mp hz))
  · have ho : S.val.card=1 := by omega
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp ho
    exact Or.inr ⟨q,Subtype.ext hq⟩

theorem card_two_pair (S : Closed G) (h : S.val.card=2) :
    ∃ l : L, ∃ e : (G.pairs l : Type), S=pairNode G l e := by
  obtain ⟨S,hs⟩ := S
  have hp := G.p_large
  have hx := G.plane_large
  cases hs with
  | empty => simp at h
  | full => simp at h; omega
  | point q => simp at h
  | selected l e he => exact ⟨l,⟨S,he⟩,rfl⟩
  | line l => change (G.line l).card=2 at h; rw [G.line_card l] at h; omega

theorem pair_only_own_line (l k : L) (e : (G.pairs k : Type))
    (h : e.val ⊆ G.line l) : l=k := by
  by_contra hne
  have hi : e.val ⊆ G.line l ∩ G.line k := Finset.subset_inter h
    (G.pair_on_line k e.val e.property)
  have hc := Finset.card_le_card hi
  have he := G.pair_card k e.val e.property
  have hsmall := G.line_inter_small l k hne
  omega

theorem upper_point (q : X) :
    upper G (point G q) = {topNode G} := by
  classical
  ext S
  simp only [upper,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro h
    have hcard := Finset.card_lt_card h
    change S.val.card<({q} : Finset X).card at hcard
    have hlt : S.val.card < 1 := by simpa only [Finset.card_singleton] using hcard
    have hz : S.val.card=0 := by omega
    exact Subtype.ext (Finset.card_eq_zero.mp hz)
  · intro h
    subst S
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _,by simp [point,topNode]⟩

theorem upper_pair (l : L) (e : (G.pairs l : Type)) :
    upper G (pairNode G l e) = insert (topNode G) (pointNodes G e.val) := by
  classical
  ext S
  simp only [upper, Finset.mem_filter, Finset.mem_univ,true_and,Finset.mem_insert,
    pointNodes,Finset.mem_image]
  constructor
  · intro h
    have hcard := Finset.card_lt_card h
    change S.val.card<e.val.card at hcard
    rw [G.pair_card l e.val e.property] at hcard
    rcases top_or_point G S (by omega) with htop | ⟨q,hq⟩
    · exact Or.inl htop
    · refine Or.inr ⟨q,?_,hq.symm⟩
      have hs := Finset.ssubset_iff_subset_ne.mp h
      rw [hq] at hs
      exact hs.1 (Finset.mem_singleton_self q)
  · rintro (rfl|⟨q,hq,rfl⟩)
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _,?_⟩
      intro he
      have hc := congrArg Finset.card he
      simp [topNode,pairNode,G.pair_card l e.val e.property] at hc
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hq,?_⟩
      intro he
      have hc := congrArg Finset.card he
      simp [point,pairNode,G.pair_card l e.val e.property] at hc

theorem upper_line (l : L) :
    upper G (lineNode G l) = insert (topNode G)
      (pointNodes G (G.line l) ∪ pairNodes G l) := by
  classical
  ext S
  simp only [upper,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_union,pointNodes,pairNodes,Finset.mem_image,Finset.mem_attach,true_and]
  constructor
  · intro h
    have hcard := Finset.card_lt_card h
    change S.val.card < (G.line l).card at hcard
    rw [G.line_card l] at hcard
    have hsub := (Finset.ssubset_iff_subset_ne.mp h).1
    have hc := allowed_card G S
    have hp := G.p_large
    have hx := G.plane_large
    by_cases hsmall : S.val.card ≤ 1
    · rcases top_or_point G S hsmall with htop|⟨q,hq⟩
      · exact Or.inl htop
      · rw [hq] at hsub
        exact Or.inr (Or.inl ⟨q,hsub (Finset.mem_singleton_self q),hq.symm⟩)
    · have htwo : S.val.card=2 := by omega
      obtain ⟨k,e,he⟩ := card_two_pair G S htwo
      rw [he] at hsub
      have hk : l=k := pair_only_own_line G l k e hsub
      subst k
      exact Or.inr (Or.inr ⟨e,he.symm⟩)
  · rintro (rfl|⟨q,hq,rfl⟩|⟨e,rfl⟩)
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset _,?_⟩
      intro he
      have hc := congrArg Finset.card he
      simp [topNode,lineNode,G.line_card l] at hc
      have hp := G.p_large
      omega
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hq,?_⟩
      intro he
      have hc := congrArg Finset.card he
      simp [point,lineNode,G.line_card l] at hc
      have hp := G.p_large
      omega
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨G.pair_on_line l e.val e.property,?_⟩
      intro he
      have hc := congrArg Finset.card he
      simp [pairNode,lineNode,G.line_card l,G.pair_card l e.val e.property] at hc
      have hp := G.p_large
      omega

theorem top_not_pointNodes (T : Finset X) : topNode G ∉ pointNodes G T := by
  classical
  intro h
  obtain ⟨q,_,he⟩ := Finset.mem_image.mp h
  have hc := congrArg (fun S : Closed G => S.val.card) he
  simp [topNode,point] at hc

theorem top_not_pairNodes (l : L) : topNode G ∉ pairNodes G l := by
  classical
  intro h
  obtain ⟨e,_,he⟩ := Finset.mem_image.mp h
  have hc := congrArg (fun S : Closed G => S.val.card) he
  simp [topNode,pairNode,G.pair_card l e.val e.property] at hc

theorem point_pair_disjoint (l : L) :
    Disjoint (pointNodes G (G.line l)) (pairNodes G l) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro S hq he
  obtain ⟨q,_,hq'⟩ := Finset.mem_image.mp hq
  obtain ⟨e,_,he'⟩ := Finset.mem_image.mp he
  have hc := congrArg (fun S : Closed G => S.val.card) (hq'.trans he'.symm)
  simp [point,pairNode,G.pair_card l e.val e.property] at hc

theorem mu_point (mu : Closed G → Int) (hm : Mobius (P G) mu) (q : X) :
    mu (point G q) = -1 := by
  have hn := (nonempty_ne_top G (point G q)).mp (by simp [point])
  rw [recurrence_upper G mu hm _ hn,upper_point,Finset.sum_singleton]
  change -mu (P G).top = -1
  rw [hm.1]

theorem sum_points (mu : Closed G → Int) (hm : Mobius (P G) mu) (T : Finset X) :
    (∑ S ∈ pointNodes G T, mu S) = -(T.card : Int) := by
  classical
  rw [pointNodes,Finset.sum_image (fun _ _ _ _ h => point_injective G h)]
  simp [mu_point G mu hm]

theorem mu_pair (mu : Closed G → Int) (hm : Mobius (P G) mu)
    (l : L) (e : (G.pairs l : Type)) : mu (pairNode G l e) = 1 := by
  have hn := (nonempty_ne_top G (pairNode G l e)).mp (by
    apply Finset.card_pos.mp
    change 0<e.val.card
    rw [G.pair_card l e.val e.property]
    decide)
  rw [recurrence_upper G mu hm _ hn,upper_pair,Finset.sum_insert (top_not_pointNodes G _),
    sum_points G mu hm,G.pair_card l e.val e.property]
  change -(mu (P G).top + -(2:Int)) = 1
  rw [hm.1]
  norm_num

theorem sum_pairs (mu : Closed G → Int) (hm : Mobius (P G) mu) (l : L) :
    (∑ S ∈ pairNodes G l, mu S) = ((G.pairs l).card : Int) := by
  classical
  rw [pairNodes,Finset.sum_image (fun _ _ _ _ h => pair_injective G l h)]
  simp [mu_pair G mu hm]

/-- The original forbidden line leaves, proven from the actual reference
    Möbius recursion and exact p-1 chosen pairs (not a stipulated value). -/
theorem mu_line_zero (mu : Closed G → Int) (hm : Mobius (P G) mu)
    (l : L) (hcount : (G.pairs l).card = G.p-1) : mu (lineNode G l)=0 := by
  classical
  have hn := (nonempty_ne_top G (lineNode G l)).mp (by
    apply Finset.card_pos.mp
    change 0<(G.line l).card
    rw [G.line_card l]
    have := G.p_large
    omega)
  have htop : topNode G ∉ pointNodes G (G.line l) ∪ pairNodes G l := by
    simp [top_not_pointNodes G,top_not_pairNodes G]
  rw [recurrence_upper G mu hm _ hn,upper_line,Finset.sum_insert htop,
    Finset.sum_union (point_pair_disjoint G l),sum_points G mu hm,sum_pairs G mu hm,
    G.line_card l,hcount]
  change -(mu (P G).top + (-(G.p:Int) + ((G.p-1:Nat):Int))) = 0
  rw [hm.1]
  have hp := G.p_large
  omega

end
end NCIHeight4.Block
