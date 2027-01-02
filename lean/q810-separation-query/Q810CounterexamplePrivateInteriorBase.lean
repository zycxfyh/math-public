import Q810CounterexampleSideData

namespace Q810.Counterexample
open Finset SimpleGraph

noncomputable def rootFreeDomain {n : ℕ} (Y : CoverData n) (E : SideData Y) :
    Finset (Label n) := (Finset.univ.erase Y.root).image E.label

noncomputable def rootViaFree {n : ℕ} (Y : CoverData n) (E : SideData Y)
    (S : Finset (Label n)) : ℚ :=
  (compSize Y.G (insert Y.root ((Finset.univ.erase Y.root).filter
    (fun u=>E.label u∈S))) Y.root : ℚ)

theorem rootFree_not_root {n : ℕ} (Y : CoverData n) (E : SideData Y) :
    E.label Y.root∉rootFreeDomain Y E:=by
  intro h
  obtain ⟨x,hx,he⟩:=Finset.mem_image.mp h
  exact (Finset.mem_erase.mp hx).1 (E.inj he)

theorem rootFree_block {n : ℕ} (Y : CoverData n) (E : SideData Y)
    {z : Label n} (hz:z∈rootFreeDomain Y E) : blockOf z=E.block:=by
  obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hz
  exact E.block_label x

theorem rootFree_free {n : ℕ} (Y : CoverData n) (E : SideData Y)
    (fixed : Finset (Label n))
    (h:∀ z∈fixed, blockOf z≠E.block ∨ z=E.label Y.root) :
    rootFreeDomain Y E⊆Finset.univ\fixed:=by
  intro z hz
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  intro hf
  rcases h z hf with hne|rfl
  · exact hne (rootFree_block Y E hz)
  · exact rootFree_not_root Y E hz

theorem avg_rootViaFree {n : ℕ} (Y : CoverData n) (E : SideData Y) :
    avg (rootFreeDomain Y E) (rootViaFree Y E)=rootMean Y:=by
  classical
  let U:Finset (Fin n):=Finset.univ.erase Y.root
  let g : Finset (Fin n)→ℚ := fun S=>(compSize Y.G (insert Y.root S) Y.root:ℚ)
  have hinj:Set.InjOn E.label (U : Set (Fin n)):=by
    intro u hu v hv he
    exact E.inj he
  have h:=avg_image_reindex U E.label hinj g
  change avg (rootFreeDomain Y E) (rootViaFree Y E)=avg U g at h
  rw [h]
  unfold rootMean condAvg U g
  have hU : (Finset.univ \ ({Y.root}∪∅) : Finset (Fin n))=Finset.univ.erase Y.root:=by
    ext z
    simp
  rw [hU]
  simp

theorem rootViaFree_eq {n : ℕ} (Y : CoverData n) (E : SideData Y)
    (S : Finset (Label n)) (hr:E.label Y.root∈S) :
    rootViaFree Y E (S∩rootFreeDomain Y E)=
      (compSize Y.G (E.retain S) Y.root:ℚ):=by
  classical
  have he:insert Y.root ((Finset.univ.erase Y.root).filter
      (fun u=>E.label u∈S∩rootFreeDomain Y E))=E.retain S:=by
    ext u
    by_cases hu:u=Y.root
    · subst u
      simp [E.mem_retain,hr]
    · have hm:E.label u∈rootFreeDomain Y E:=
        Finset.mem_image.mpr ⟨u,Finset.mem_erase.mpr ⟨hu,Finset.mem_univ _⟩,rfl⟩
      simp [Finset.mem_insert,Finset.mem_filter,Finset.mem_erase,Finset.mem_inter,
        hu,hm,E.mem_retain]
  unfold rootViaFree
  rw [he]

theorem compSize_eq_of_sameComp {V : Type*} (K : SimpleGraph V) (S : Finset V)
    {x y : V} (h:sameComp K S x y) :
    compSize K S x=compSize K S y:=by
  classical
  unfold compSize
  congr 1
  ext z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hz,hr⟩
    exact ⟨hz,attachRel_trans (attachRel_symm h) hr⟩
  · rintro ⟨hz,hr⟩
    exact ⟨hz,attachRel_trans h hr⟩

theorem rootViaFree_le_connected {n : ℕ} (Y : CoverData n) (E : SideData Y)
    (S : Finset (Label n)) {z : Label n}
    (h:sameComp (graphG Y) S z (E.label Y.root)) :
    rootViaFree Y E (S∩rootFreeDomain Y E) ≤ (compSize (graphG Y) S z:ℚ):=by
  rw [rootViaFree_eq Y E S h.choose_spec.choose]
  exact_mod_cast (E.comp_lower S Y.root).trans_eq (compSize_eq_of_sameComp _ _ (attachRel_symm h))

theorem rootViaFree_nonneg {n : ℕ} (Y : CoverData n) (E : SideData Y)
    (S : Finset (Label n)) : 0≤rootViaFree Y E S:=Nat.cast_nonneg _

/-- Generic interior-to-attachment lower bound once the core-retention event
separates the target and connects the interior vertex to the opposite root. -/
theorem private_interior_event_lower {n : ℕ} (Y : CoverData n) (E D : SideData Y)
    (hdiff:E.block≠D.block) (u : Fin n) (z : Label n)
    (hne:z≠E.label u) (hnon:¬(graphG Y).Adj z (E.label u))
    (P A : Finset (Label n))
    (hP:P⊆Finset.univ\({z,E.label u}∪∅))
    (hA:A⊆Finset.univ\({z,E.label u}∪∅))
    (hPA:Disjoint P A)
    {v : Fin n} (huv:Y.G.Adj u v)
    (hF:(pathDomain (arcOf Y huv)).image (sideWordMap Y E u)⊆
      Finset.univ\(({z,E.label u}∪P)∪(∅∪A)))
    (hU:rootFreeDomain Y D⊆Finset.univ\(({z,E.label u}∪P)∪(∅∪A)))
    (hsep:∀ S:Finset (Label n), ({z,E.label u}:Finset _)⊆S→P⊆S→Disjoint S A →
      ¬sameComp (graphG Y) S z (E.label u))
    (hconn:∀ S:Finset (Label n), ({z,E.label u}:Finset _)⊆S→P⊆S→Disjoint S A →
      sameComp (graphG Y) S z (D.label Y.root)) :
    (1/(2:ℚ)^(P.card+A.card))*(25*rootMean Y)≤
      normDistance (graphG Y) (Q810.edgeToggle (graphG Y) z (E.label u)) := by
  classical
  have hd:Disjoint ((pathDomain (arcOf Y huv)).image (sideWordMap Y E u))
      (rootFreeDomain Y D):=by
    rw [Finset.disjoint_left]
    intro w hw hw'
    exact hdiff ((sideWord_block Y E huv hw).symm.trans (rootFree_block Y D hw'))
  have hb:∀ S:Finset (Label n), ({z,E.label u}:Finset _)⊆S → P⊆S → Disjoint S A →
      goodVia (arcOf Y huv) (sideWordMap Y E u) S *
        rootViaFree Y D (S∩rootFreeDomain Y D)≤toggleWeight (graphG Y) z (E.label u) S := by
    intro S hs hp ha
    have hu:E.label u∈S:=hs (by simp)
    have h1:=sideGoodVia_le_global Y E huv S hu
    have h2:=rootViaFree_le_connected Y D S (hconn S hs hp ha)
    have hn:=hsep S hs hp ha
    unfold toggleWeight toggleBase
    rw [if_neg hnon,if_neg hn]
    calc
      _ = rootViaFree Y D (S∩rootFreeDomain Y D) *
          goodVia (arcOf Y huv) (sideWordMap Y E u) S := mul_comm _ _
      _ ≤ _ := mul_le_mul h2 h1 (sideGoodVia_nonneg Y E huv S) (Nat.cast_nonneg _)
  exact conditional_cavity_mean_lower (labelCount n) (graphG Y) hne P A hP hA hPA
    (arcOf Y huv) (sideWordMap Y E u) (sideWord_injective Y E huv) hF
    (rootFreeDomain Y D) hU hd (rootViaFree Y D) (rootMean Y)
    (avg_rootViaFree Y D) ((by decide : (0:ℚ)≤25).trans (root_mean n Y).1) hb

#print axioms avg_rootViaFree
#print axioms rootViaFree_eq
#print axioms compSize_eq_of_sameComp
#print axioms rootViaFree_le_connected
#print axioms private_interior_event_lower
end Q810.Counterexample
