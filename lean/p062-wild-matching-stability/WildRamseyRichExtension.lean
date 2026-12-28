import WildRamseyRootedStrip

namespace WildRamseyRichExtension
open Classical WildRamseyPacking WildRamseyRootedStrip
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- In a rooted clique every vertex can itself be the root of the same
    clique, including the fresh vertices used in an attachment. -/
theorem neighbor_supported (G : SimpleGraph X) (out : X → Finset X) (t : ℕ)
    (v : X) (A : Finset X) (hA : A∈family G out t v) (x : X) (hx : x∈A) :
    x∈support G out t := by
  obtain ⟨hc,hv,hs,hi⟩ := mem_family.mp hA
  let C := insert v (A.erase x)
  have hvx : v≠x := fun h=>hv (h ▸ hx)
  have hvE : v∉A.erase x := fun h=>hv (Finset.mem_erase.mp h).2
  have hcc : C.card=t := by
    dsimp [C]
    rw [Finset.card_insert_of_notMem hvE,Finset.card_erase_of_mem hx,hc]
    have ht : 0<t := hc ▸ Finset.card_pos.mpr ⟨x,hx⟩
    omega
  have hxC : x∉C := by simp [C,hvx.symm]
  apply mem_support.mpr
  refine ⟨C,mem_family.mpr ⟨hcc,hxC,?_,?_⟩⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with h|h
    · subst y
      exact (hs x hx).symm
    · obtain ⟨hyx,hyA⟩ := Finset.mem_erase.mp h
      exact hi x hx y hyA hyx.symm
  · intro y hy z hz hyz
    rcases Finset.mem_insert.mp hy with hyv|hyE
    · subst y
      rcases Finset.mem_insert.mp hz with hzv|hzE
      · exact False.elim (hyz hzv.symm)
      · exact hs z (Finset.mem_erase.mp hzE).2
    · rcases Finset.mem_insert.mp hz with hzv|hzE
      · subst z
        exact (hs y (Finset.mem_erase.mp hyE).2).symm
      · exact hi y (Finset.mem_erase.mp hyE).2 z (Finset.mem_erase.mp hzE).2 hyz

/-- Exact fresh attachment: if fewer than s points have already been used
    then any rich root has a complete neighboring t-clique avoiding all
    those points. Every fresh vertex remains supported, so can itself
    be used as an attachment root. -/
theorem fresh_clique (G : SimpleGraph X) (out : X → Finset X) (t s : ℕ)
    (v : X) (hr : Rich G out t s v) (B : Finset X) (hB : B.card<s) :
    ∃ A : Finset X,Rooted (survive G out) t v A ∧ Disjoint A B ∧
      ∀ x∈A,x∈support G out t := by
  obtain ⟨F,hF,hd,hcard⟩ := hr
  obtain ⟨A,hA,hdis⟩ := pack_has_disjoint F B hd (hB.trans_le hcard)
  exact ⟨A,mem_family.mp (hF hA),hdis,
    fun x hx=>neighbor_supported G out t v A (hF hA) x hx⟩

/-- Pick the required smaller block from a fresh clique without consuming
    all of it. The chosen vertices still lie in real (t+1)-cliques. -/
theorem fresh_block (G : SimpleGraph X) (out : X → Finset X) (t s b : ℕ)
    (v : X) (hr : Rich G out t s v) (B : Finset X) (hB : B.card<s) (hb : b≤t) :
    ∃ C : Finset X,Rooted (survive G out) b v C ∧ Disjoint C B ∧
      ∀ x∈C,x∈support G out t := by
  obtain ⟨A,hA,hdis,hs⟩ := fresh_clique G out t s v hr B hB
  obtain ⟨C,hCA,hCc⟩ : ∃ C⊆A,C.card=b :=
    Finset.exists_subset_card_eq (by rw [hA.1];exact hb)
  exact ⟨C,⟨hCc,fun h=>hA.2.1 (hCA h),
    fun x hx=>hA.2.2.1 x (hCA hx),
    fun x hx y hy hxy=>hA.2.2.2 x (hCA hx) y (hCA hy) hxy⟩,
    Finset.disjoint_left.mpr (fun x hx hy=>(Finset.disjoint_left.mp hdis) (hCA hx) hy),
    fun x hx=>hs x (hCA hx)⟩

/-- A genuine positive finite example: K3 initially contains the rooted
    2-clique at 0. The stripped conclusion is therefore not vacuous. -/
theorem triangle_supported :
    (0 : Fin 3)∈support (SimpleGraph.completeGraph (Fin 3)) (fun _=>∅) 2 := by
  apply mem_support.mpr
  refine ⟨{1,2},mem_family.mpr ⟨by decide,by decide,?_,?_⟩⟩
  · intro x hx
    refine ⟨?_,by simp,by simp⟩
    apply (SimpleGraph.top_adj 0 x).mpr
    intro h
    subst x
    exact (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))) hx
  · intro x hx y hy hxy
    exact ⟨(SimpleGraph.top_adj x y).mpr hxy,by simp,by simp⟩

/-- Positive width is mathematically necessary: on a one-vertex graph
    the zero-width witness is always present, but only one distinct
    empty neighbor set exists, so richness at s=2 is impossible. -/
theorem zero_width_guard_fails :
    ¬∃ out : Fin 1 → Finset (Fin 1),Bounded out 0 2 ∧
      ∀v∈support (⊥ : SimpleGraph (Fin 1)) out 0,
        Rich (⊥ : SimpleGraph (Fin 1)) out 0 2 v := by
  rintro ⟨out,_,hg⟩
  have hf : family (⊥ : SimpleGraph (Fin 1)) out 0 0 = {∅} := by
    ext A
    rw [mem_family]
    constructor
    · intro h
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp h.1)
    · intro h
      rw [Finset.mem_singleton.mp h]
      simp [Rooted]
  have hv : (0 : Fin 1)∈support (⊥ : SimpleGraph (Fin 1)) out 0 := by
    apply mem_support.mpr
    rw [hf]
    simp
  obtain ⟨F,hF,_,hc⟩ := hg 0 hv
  have hh := Finset.card_le_card hF
  rw [hf] at hh
  simp at hh
  omega

#check WildRamseyRootedStrip.strip
#check WildRamseyRichExtension.fresh_block
#print axioms WildRamseyRootedStrip.strip
#print axioms neighbor_supported
#print axioms fresh_clique
#print axioms fresh_block
#print axioms triangle_supported
#print axioms zero_width_guard_fails
end
end WildRamseyRichExtension
