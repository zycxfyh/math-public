import Q810CounterexamplePrivateAverage
import Q810CounterexampleAttachmentRestriction
import Q810CounterexampleCavityGeometry

namespace Q810.Counterexample
open SimpleGraph Finset

private theorem internal_neighbor {n : ℕ} (Y : CoverData n) (x : Fin n) :
    ∃ y, Y.G.Adj x y := by
  have hb : ∀ a : BaseV, ∃ z, base.Adj a z := by decide
  obtain ⟨z,hz⟩ := hb (Y.typ x)
  obtain ⟨y,hy,_⟩ := Y.lift_neigh x z hz
  exact ⟨y,hy.1⟩

private theorem internal_image_valid {n : ℕ} (Y : CoverData n) {x y z : Fin n}
    (hxy : Y.G.Adj x y) (hz : z ∈ wordImage Y hxy) :
    ∃ p : List BaseV, p ≠ [] ∧ p.length ≤ R ∧
      validPath (arcOf Y hxy) p ∧ liftEnd Y x p = z := by
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hz
  obtain ⟨hn,hp⟩ := Finset.mem_erase.mp hp
  obtain ⟨hl,hv⟩ := (nodes_valid_iff R (arcOf Y hxy) p).mp hp
  exact ⟨p,hn,hl,hv,he⟩

private theorem internal_image_avoids_path {n : ℕ} (Y : CoverData n)
    {x y w z : Fin n} (hxy : Y.G.Adj x y)
    (P : Y.G.Walk x w) (hP : P.IsPath) (hpos : 0 < P.length)
    (hshort : P.length ≤ 2*R+1) (hfirst : P.getVert 1 = y)
    (hz : z ∈ P.support) : z ∉ wordImage Y hxy := by
  intro h
  obtain ⟨p,hne,hl,hv,he⟩ := internal_image_valid Y hxy h
  exact hne (liftEnd_on_short_path Y hxy P hP hpos hshort hfirst hv hl (he.symm ▸ hz))

private theorem internal_short_disjoint {n : ℕ} (Y : CoverData n)
    {x y a b : Fin n} (hne : x ≠ y)
    (ha : Y.G.Adj x a) (hb : Y.G.Adj y b)
    (P : Y.G.Walk x y) (hP : P.IsPath) (hpos : 0 < P.length)
    (hshort : P.length ≤ 2*R+1) (hfirst : P.getVert 1 = a)
    (hlast : P.reverse.getVert 1 = b) :
    Disjoint (wordImage Y ha) (wordImage Y hb) := by
  apply Finset.disjoint_left.mpr
  intro z hz1 hz2
  obtain ⟨p,_,hp,hvp,hep⟩ := internal_image_valid Y ha hz1
  obtain ⟨q,_,hq,hvq,heq⟩ := internal_image_valid Y hb hz2
  exact opposite_cavity_end_ne_short Y hne ha hb P hP hpos hshort hfirst hlast hvp hvq hp hq
    (hep.trans heq.symm)

private theorem internal_far_disjoint {n : ℕ} (Y : CoverData n)
    {x y a b : Fin n} (ha : Y.G.Adj x a) (hb : Y.G.Adj y b)
    (hfar : ∀ P : Y.G.Walk x y, 2*R+1 < P.length) :
    Disjoint (wordImage Y ha) (wordImage Y hb) := by
  apply Finset.disjoint_left.mpr
  intro z hz1 hz2
  obtain ⟨p,_,hp,hvp,hep⟩ := internal_image_valid Y ha hz1
  obtain ⟨q,_,hq,hvq,heq⟩ := internal_image_valid Y hb hz2
  exact opposite_cavity_end_ne_far Y ha hb (fun P => by have := hfar P; omega)
    hvp hvq hp hq (hep.trans heq.symm)

private theorem internal_far_exclude {n : ℕ} (Y : CoverData n)
    {x y a z : Fin n} (ha : Y.G.Adj x a)
    (hfar : ∀ P : Y.G.Walk x y, 2*R+1 < P.length)
    (hz : z=y ∨ Y.G.Adj z y) : z ∉ wordImage Y ha := by
  intro hm
  obtain ⟨p,_,hp,hvp,he⟩ := internal_image_valid Y ha hm
  let w := liftWalk Y x p (validPath_adjWord hvp)
  have hw : w.length=p.length := liftWalk_length Y x p _
  rcases hz with heq|hz
  · let P : Y.G.Walk x y := w.copy rfl (he.trans heq)
    have hlen : P.length=p.length := by simpa [P] using hw
    have := hfar P
    omega
  · let P : Y.G.Walk x y := (w.copy rfl he).append (.cons hz .nil)
    have hlen : P.length=p.length+1 := by simp [P,hw]
    have := hfar P
    omega

private theorem internal_good_pull {n : ℕ} (Y : CoverData n)
    {x y : Fin n} (hxy : Y.G.Adj x y) (f : Fin n → Label n)
    (T : Finset (Fin n)) (S : Finset (Label n))
    (hm : ∀ i, i∈T ↔ f i∈S) :
    goodVia (arcOf Y hxy) (fun p=>f (liftEnd Y x p)) S =
      (wordGoodCount Y hxy T : ℚ) := by
  classical
  have hh : (pathDomain (arcOf Y hxy)).filter (fun p=>f (liftEnd Y x p)∈S) =
      wordRetained Y hxy T := by
    ext p
    simp only [wordRetained,wordDomain,pathDomain,Finset.mem_filter,hm]
  unfold goodVia wordGoodCount
  rw [hh]
  split <;> simp_all

/-- Uniform local certificate supplies only finite path geometry and one
retention event. The metric average and all component comparisons use the
actual graph, not a proxy for its connectivity. -/
private theorem internal_certificate_lower {n : ℕ} (Y : CoverData n)
    (f : Fin n → Label n) (hf : Function.Injective f)
    (T : Finset (Label n) → Finset (Fin n))
    (hm : ∀ S i, i ∈ T S ↔ f i ∈ S)
    {x y a b : Fin n} (hne : x ≠ y)
    (ha : Y.G.Adj x a) (hb : Y.G.Adj y b)
    (K : SimpleGraph (Fin n)) (hka : KeepsAway Y K a) (hkb : KeepsAway Y K b)
    (hconn : ∀ S, sameComp (toggleBase (graphG Y) (f x) (f y)) S (f x) (f y) →
      sameComp K (T S) x y)
    (hsize : ∀ S i, compSize K (T S) i ≤
      compSize (toggleBase (graphG Y) (f x) (f y)) S (f i))
    (A : Finset (Fin n)) (hcard : A.card ≤ 2)
    (hax : x ∉ A) (hay : y ∉ A)
    (havoidA : Disjoint (wordImage Y ha) A)
    (havoidB : Disjoint (wordImage Y hb) A)
    (hxy : y ∉ wordImage Y ha) (hyx : x ∉ wordImage Y hb)
    (hd : Disjoint (wordImage Y ha) (wordImage Y hb))
    (hblocka : ¬K.Adj x a ∨ a∈A) (hblockb : ¬K.Adj y b ∨ b∈A) :
    2*rootMean Y < normDistance (graphG Y) (Q810.edgeToggle (graphG Y) (f x) (f y)) := by
  classical
  let B := A.image f
  have hB : B ⊆ Finset.univ \ ({f x,f y} ∪ ∅) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [Finset.union_empty,Finset.mem_insert,Finset.mem_singleton,hf.eq_iff]
    exact fun h=>h.elim (fun e=>hax (e ▸ hi)) (fun e=>hay (e ▸ hi))
  have hfree (i j : Fin n) (hij : Y.G.Adj i j)
      (hx0 : x∉wordImage Y hij) (hy0 : y∉wordImage Y hij)
      (hA0 : Disjoint (wordImage Y hij) A) :
      (pathDomain (arcOf Y hij)).image (fun p=>f (liftEnd Y i p)) ⊆
        Finset.univ \ (({f x,f y}∪∅)∪(∅∪B)) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    have hw : liftEnd Y i p ∈ wordImage Y hij := Finset.mem_image.mpr ⟨p,hp,rfl⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    simp only [Finset.union_empty,Finset.empty_union,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,hf.eq_iff]
    rintro ((h|h)|h)
    · exact hx0 (h ▸ hw)
    · exact hy0 (h ▸ hw)
    · obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
      exact Finset.disjoint_left.mp hA0 hw ((hf he) ▸ hk)
  have hdi : Disjoint
      ((pathDomain (arcOf Y ha)).image (fun p=>f (liftEnd Y x p)))
      ((pathDomain (arcOf Y hb)).image (fun p=>f (liftEnd Y y p))) := by
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hz2
    exact Finset.disjoint_left.mp hd
      (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
      (Finset.mem_image.mpr ⟨q,hq,hf he⟩)
  have hpoint : ∀ S : Finset (Label n), ({f x,f y}:Finset _)⊆S →
      (∅ : Finset (Label n))⊆S → Disjoint S B →
      goodVia (arcOf Y ha) (fun p=>f (liftEnd Y x p)) S *
        goodVia (arcOf Y hb) (fun p=>f (liftEnd Y y p)) S ≤
        toggleWeight (graphG Y) (f x) (f y) S := by
    intro S hs _ hSB
    rw [internal_good_pull Y ha f (T S) S (hm S),
        internal_good_pull Y hb f (T S) S (hm S)]
    have hxS : x∈T S := (hm S x).mpr (hs (by simp))
    have hyS : y∈T S := (hm S y).mpr (hs (by simp))
    have hnotA : ∀ j∈A, j∉T S := by
      intro j hj hjs
      exact Finset.disjoint_left.mp hSB ((hm S j).mp hjs) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    by_cases hc1 : avoidsFrontier R (arcOf Y ha) (wordRetained Y ha (T S))
    · by_cases hc2 : avoidsFrontier R (arcOf Y hb) (wordRetained Y hb (T S))
      · have hnconn : ¬sameComp (toggleBase (graphG Y) (f x) (f y)) S (f x) (f y) := by
          intro h
          have hblock : ¬K.Adj x a ∨ a∉T S :=
            hblocka.imp id (hnotA a)
          rcases component_confined_on_clean Y ha K hka.1 (T S) hblock hc1 (hconn S h) with he|he
          · exact hne he.symm
          · exact hxy he
        have h1 := (wordGoodCount_le_compSize Y ha K hka (T S) hxS).trans (hsize S x)
        have h2 := (wordGoodCount_le_compSize Y hb K hkb (T S) hyS).trans (hsize S y)
        unfold toggleWeight
        rw [if_neg hnconn]
        exact mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · simp only [wordGoodCount,hc2,if_false,Nat.cast_zero,mul_zero]
        exact toggleWeight_nonneg _ _ _ _
    · simp only [wordGoodCount,hc1,if_false,Nat.cast_zero,zero_mul]
      exact toggleWeight_nonneg _ _ _ _
  have hlow := conditional_two_cavity_lower (labelCount n) (graphG Y) (fun he=>hne (hf he))
    ∅ B (Finset.empty_subset _) hB (by simp) (arcOf Y ha) (arcOf Y hb)
    (fun p=>f (liftEnd Y x p)) (fun p=>f (liftEnd Y y p))
    (fun _ hp _ hq he=>wordDomain_inj Y ha hp hq (hf he))
    (fun _ hp _ hq he=>wordDomain_inj Y hb hp hq (hf he))
    (hfree x a ha (root_not_wordImage Y ha) hxy havoidA)
    (hfree y b hb hyx (root_not_wordImage Y hb) havoidB) hdi hpoint
  have hbcard : B.card ≤ 2 := (Finset.card_image_le).trans hcard
  have hn : (625/4:ℚ) ≤ (1/(2:ℚ)^(B.card))*(25*25) := by
    have hc : B.card=0 ∨ B.card=1 ∨ B.card=2 := by omega
    rcases hc with he|he|he <;> rw [he] <;> norm_num
  have hμ := rootMean_upper Y
  calc
    2*rootMean Y ≤ 102 := by linarith
    _ < (625/4:ℚ) := by norm_num
    _ ≤ (1/(2:ℚ)^B.card)*(25*25) := hn
    _ ≤ _ := by simpa using hlow

private theorem internal_delete {n : ℕ} (Y : CoverData n)
    (f : Fin n → Label n) (hf : Function.Injective f)
    (T : Finset (Label n) → Finset (Fin n)) (hm : ∀ S i, i∈T S ↔ f i∈S)
    {x y : Fin n} (h : Y.G.Adj x y)
    (hconn : ∀ S, sameComp (toggleBase (graphG Y) (f x) (f y)) S (f x) (f y) →
      sameComp (Y.G \ SimpleGraph.edge x y) (T S) x y)
    (hsize : ∀ S i, compSize (Y.G \ SimpleGraph.edge x y) (T S) i ≤
      compSize (toggleBase (graphG Y) (f x) (f y)) S (f i)) :
    2*rootMean Y < normDistance (graphG Y) (Q810.edgeToggle (graphG Y) (f x) (f y)) := by
  classical
  let P : Y.G.Walk x y := .cons h .nil
  have hP : P.IsPath := by simp [P,h.ne]
  have hd := internal_short_disjoint Y h.ne h h.symm P hP
    (by simp [P]) (by simp [P,R]) (by simp [P]) (by simp [P])
  have hneg : ¬(Y.G \ SimpleGraph.edge x y).Adj x y := by
    simp [SimpleGraph.sdiff_adj,SimpleGraph.edge_adj,h.ne]
  exact internal_certificate_lower Y f hf T hm h.ne h h.symm
    (Y.G \ SimpleGraph.edge x y) (keepsAway_delete Y x y)
    (by rw [SimpleGraph.edge_comm]; exact keepsAway_delete Y y x)
    hconn hsize ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
    (parent_not_wordImage Y h) (parent_not_wordImage Y h.symm) hd
    (Or.inl hneg) (Or.inl (fun he=>hneg he.symm))

private theorem internal_add {n : ℕ} (Y : CoverData n)
    (f : Fin n → Label n) (hf : Function.Injective f)
    (T : Finset (Label n) → Finset (Fin n)) (hm : ∀ S i, i∈T S ↔ f i∈S)
    {x y : Fin n} (hne : x ≠ y) (hna : ¬Y.G.Adj x y)
    (hconn : ∀ S, sameComp (toggleBase (graphG Y) (f x) (f y)) S (f x) (f y) →
      sameComp Y.G (T S) x y)
    (hsize : ∀ S i, compSize Y.G (T S) i ≤
      compSize (toggleBase (graphG Y) (f x) (f y)) S (f i)) :
    2*rootMean Y < normDistance (graphG Y) (Q810.edgeToggle (graphG Y) (f x) (f y)) := by
  classical
  by_cases hnear : ∃ P : Y.G.Walk x y, P.length ≤ 2*R+1
  · obtain ⟨W,hW⟩ := hnear
    let P := W.bypass
    have hP : P.IsPath := W.bypass_isPath
    have hshort : P.length ≤ 2*R+1 := (W.length_bypass_le_length).trans hW
    have hpos : 0<P.length := by
      by_contra! h0
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero (p:=P) (by omega))
    let a := P.getVert 1
    let b := P.reverse.getVert 1
    have ha : Y.G.Adj x a := by simpa [a,SimpleGraph.Walk.getVert_zero] using P.adj_getVert_succ (i:=0) hpos
    have hb : Y.G.Adj y b := by
      have hrpos : 0 < P.reverse.length := by simpa using hpos
      simpa [b,SimpleGraph.Walk.getVert_zero] using P.reverse.adj_getVert_succ (i:=0) hrpos
    have hay : a≠y := by
      intro he
      exact hna (he ▸ ha)
    have hbx : b≠x := by
      intro he
      exact hna (he ▸ hb).symm
    have hA : ∀ z∈P.support, z∉wordImage Y ha :=
      fun _ hz=>internal_image_avoids_path Y ha P hP hpos hshort rfl hz
    have hB : ∀ z∈P.reverse.support, z∉wordImage Y hb :=
      fun _ hz=>internal_image_avoids_path Y hb P.reverse hP.reverse
        (by simpa using hpos) (by simpa using hshort) rfl hz
    have haP : a∈P.support := P.getVert_mem_support 1
    have hbPr : b∈P.reverse.support := P.reverse.getVert_mem_support 1
    have hbP : b∈P.support := by simpa using hbPr
    have haPr : a∈P.reverse.support := by simpa using haP
    have hd := internal_short_disjoint Y hne ha hb P hP hpos hshort rfl rfl
    apply internal_certificate_lower Y f hf T hm hne ha hb Y.G
      (keepsAway_self Y a) (keepsAway_self Y b) hconn hsize {a,b}
    · by_cases he:a=b <;> simp [he]
    · simp [ha.ne,Ne.symm hbx]
    · simp [hb.ne,Ne.symm hay]
    · exact Finset.disjoint_left.mpr (fun z hz hi=> (Finset.mem_insert.mp hi).elim
        (fun he=>hA a haP (he ▸ hz)) (fun he=>hA b hbP ((Finset.mem_singleton.mp he) ▸ hz)))
    · exact Finset.disjoint_left.mpr (fun z hz hi=> (Finset.mem_insert.mp hi).elim
        (fun he=>hB a haPr (he ▸ hz)) (fun he=>hB b hbPr ((Finset.mem_singleton.mp he) ▸ hz)))
    · exact hA y P.end_mem_support
    · exact hB x P.reverse.end_mem_support
    · exact hd
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
  · have hfar : ∀ P : Y.G.Walk x y, 2*R+1 < P.length :=
      fun P=>lt_of_not_ge (fun h=>hnear ⟨P,h⟩)
    have hfar' : ∀ P : Y.G.Walk y x, 2*R+1 < P.length :=
      fun P=>by simpa using hfar P.reverse
    obtain ⟨a,ha⟩ := internal_neighbor Y x
    obtain ⟨b,hb⟩ := internal_neighbor Y y
    have hay : a≠y := fun he=>hna (he ▸ ha)
    have hbx : b≠x := fun he=>hna (he ▸ hb).symm
    apply internal_certificate_lower Y f hf T hm hne ha hb Y.G
      (keepsAway_self Y a) (keepsAway_self Y b) hconn hsize {a,b}
    · by_cases he:a=b <;> simp [he]
    · simp [ha.ne,Ne.symm hbx]
    · simp [hb.ne,Ne.symm hay]
    · apply Finset.disjoint_left.mpr
      intro z hz hi
      rcases Finset.mem_insert.mp hi with he|he
      · exact parent_not_wordImage Y ha (he ▸ hz)
      · exact internal_far_exclude Y ha hfar (Or.inr hb.symm) ((Finset.mem_singleton.mp he) ▸ hz)
    · apply Finset.disjoint_left.mpr
      intro z hz hi
      rcases Finset.mem_insert.mp hi with he|he
      · exact internal_far_exclude Y hb hfar' (Or.inr ha.symm) (he ▸ hz)
      · exact parent_not_wordImage Y hb ((Finset.mem_singleton.mp he) ▸ hz)
    · exact internal_far_exclude Y ha hfar (Or.inl rfl)
    · exact internal_far_exclude Y hb hfar' (Or.inl rfl)
    · exact internal_far_disjoint Y ha hb hfar
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)

theorem private_left_all (n : ℕ) (Y : CoverData n) (u v : Fin n) (hne:u≠v) :
    2*rootMean Y < normDistance (graphG Y)
      (Q810.edgeToggle (graphG Y) (leftLabel u) (leftLabel v)) := by
  classical
  by_cases h : Y.G.Adj u v
  · have hg := (graphG_adj_left Y u v).mpr h
    have he : toggleBase (graphG Y) (leftLabel u) (leftLabel v) =
        graphG Y \ SimpleGraph.edge (leftLabel u) (leftLabel v) := by
      simp [toggleBase,Q810.edgeToggle,hg]
    apply internal_delete Y leftLabel (leftLabel_inj n) leftRetained mem_leftRetained h
    · intro S
      rw [he]
      exact (sameComp_left_delete_iff Y S u v u v).mp
    · intro S i
      rw [he]
      exact compSize_left_delete_le Y S i u v
  · have hg : ¬(graphG Y).Adj (leftLabel u) (leftLabel v) :=
      fun he=>h ((graphG_adj_left Y u v).mp he)
    have he : toggleBase (graphG Y) (leftLabel u) (leftLabel v) = graphG Y := by
      simp [toggleBase,hg]
    apply internal_add Y leftLabel (leftLabel_inj n) leftRetained mem_leftRetained hne h
    · intro S
      rw [he]
      exact (sameComp_left_iff Y S u v).mp
    · intro S i
      rw [he]
      exact compSize_left_le Y S i

theorem private_right_all (n : ℕ) (Y : CoverData n) (u v : Fin n) (hne:u≠v) :
    2*rootMean Y < normDistance (graphG Y)
      (Q810.edgeToggle (graphG Y) (rightLabel u) (rightLabel v)) := by
  classical
  by_cases h : Y.G.Adj u v
  · have hg := (graphG_adj_right Y u v).mpr h
    have he : toggleBase (graphG Y) (rightLabel u) (rightLabel v) =
        graphG Y \ SimpleGraph.edge (rightLabel u) (rightLabel v) := by
      simp [toggleBase,Q810.edgeToggle,hg]
    apply internal_delete Y rightLabel (rightLabel_inj n) rightRetained mem_rightRetained h
    · intro S
      rw [he]
      exact (sameComp_right_delete_iff Y S u v u v).mp
    · intro S i
      rw [he]
      exact compSize_right_delete_le Y S i u v
  · have hg : ¬(graphG Y).Adj (rightLabel u) (rightLabel v) :=
      fun he=>h ((graphG_adj_right Y u v).mp he)
    have he : toggleBase (graphG Y) (rightLabel u) (rightLabel v) = graphG Y := by
      simp [toggleBase,hg]
    apply internal_add Y rightLabel (rightLabel_inj n) rightRetained mem_rightRetained hne h
    · intro S
      rw [he]
      exact (sameComp_right_iff Y S u v).mp
    · intro S i
      rw [he]
      exact compSize_right_le Y S i

#print axioms private_left_all
#print axioms private_right_all
end Q810.Counterexample
