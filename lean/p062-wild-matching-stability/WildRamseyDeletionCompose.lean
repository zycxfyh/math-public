import WildRamseyUniversalLimit

namespace WildRamseyDeletionCompose
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseyRootedStrip
open WildRamseySameColour WildRamseyOriginalDensity WildRamseyTwoLayer
open WildRamseyLeafAttachment WildRamseyLeafTransfer WildRamseyLeafLimit
open WildRamseyUniversalStrip WildRamseyUniversalAmalgam
noncomputable section
variable {X Y Z T : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype T] [DecidableEq T]

/-- Sequential deletion is exactly the union of outgoing covers. -/
theorem survive_union (F : SimpleGraph X) (a b : X → Finset X) :
    survive (survive F a) b = survive F (fun x => a x ∪ b x) := by
  ext x y
  constructor
  · intro h
    refine ⟨h.1.1,?_,?_⟩
    · intro hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact h.1.2.1 hy
      · exact h.2.1 hy
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact h.1.2.2 hx
      · exact h.2.2 hx
  · intro h
    refine ⟨⟨h.1,?_,?_⟩,?_,?_⟩
    · intro hy
      exact h.2.1 (Finset.mem_union.mpr (Or.inl hy))
    · intro hx
      exact h.2.2 (Finset.mem_union.mpr (Or.inl hx))
    · intro hy
      exact h.2.1 (Finset.mem_union.mpr (Or.inr hy))
    · intro hx
      exact h.2.2 (Finset.mem_union.mpr (Or.inr hx))

/-- Any two actual sparse deletion certificates compose additively.
No joint stripping algorithm or assumption of order independence. -/
theorem compose_deletions (G : SimpleGraph Y) (J : SimpleGraph T) (H : SimpleGraph Z)
    (c d : ℕ)
    (hGJ : ∀ F : SimpleGraph X, ¬Embeds G F →
      ∃ a : X → Finset X, (∀x,(a x).card≤c) ∧ ¬Embeds J (survive F a))
    (hJH : ∀ F : SimpleGraph X, ¬Embeds J F →
      ∃ b : X → Finset X, (∀x,(b x).card≤d) ∧ ¬Embeds H (survive F b))
    (F : SimpleGraph X) (hf : ¬Embeds G F) :
    ∃ out : X → Finset X, (∀x,(out x).card≤c+d) ∧ ¬Embeds H (survive F out) := by
  obtain ⟨a,ha,hja⟩ := hGJ F hf
  obtain ⟨b,hb,hhb⟩ := hJH (survive F a) hja
  refine ⟨fun x => a x ∪ b x,?_,?_⟩
  · intro x
    calc
      (a x ∪ b x).card ≤ (a x).card + (b x).card := Finset.card_union_le _ _
      _ ≤ c+d := Nat.add_le_add (ha x) (hb x)
  · rw [←survive_union F a b]
    exact hhb

def amalgamLeafBudget (H : SimpleGraph Z) (G : SimpleGraph Y) (C : Finset Y) : ℕ :=
  (Fintype.card Y-2) + ((Fintype.card (C : Set Y)-Fintype.card Z)*(Fintype.card Z-1))

theorem sparse_amalgam_leaf (H : SimpleGraph Z) (G : SimpleGraph Y) (C : Finset Y)
    (hC : C.Nonempty) (hg : 2≤Fintype.card Y)
    (hnoIso : ∀ x : (C : Set Y), ∃ y : (C : Set Y), (G.induce (C : Set Y)).Adj x y)
    (hLeaf : LeafTail G C Finset.univ)
    (hh : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset (C : Set Y)) (hAm : Amalgam H (G.induce (C : Set Y)) Finset.univ U)
    (F : SimpleGraph X) (hf : ¬Embeds G F) :
    ∃ out : X → Finset X, (∀x,(out x).card≤amalgamLeafBudget H G C) ∧
      ¬Embeds H (survive F out) :=
  compose_deletions G (G.induce (C : Set Y)) H (Fintype.card Y-2)
      ((Fintype.card (C : Set Y)-Fintype.card Z)*(Fintype.card Z-1))
      (fun F ff => sparse_leaf G F C hC hg hnoIso hLeaf ff)
      (fun F ff => sparse_amalgam H (G.induce (C : Set Y)) F hh hroot U hAm ff)
      F hf

theorem composed_seed_copy (H : SimpleGraph Z) (G : SimpleGraph Y) (C : Finset Y)
    (U : Finset (C : Set Y)) (hAm : Amalgam H (G.induce (C : Set Y)) Finset.univ U) :
    Embeds H G := by
  obtain ⟨f,hfi,hfa⟩ := seed_copy H (G.induce (C : Set Y)) hAm
  exact ⟨Subtype.val ∘ f, Subtype.val_injective.comp hfi, fun x y h=>hfa x y h⟩

theorem amalgam_leaf_R_bound (H : SimpleGraph Z) (G : SimpleGraph Y) (C : Finset Y)
    (hC : C.Nonempty) (hg : 2≤Fintype.card Y)
    (hnoIso : ∀ x : (C : Set Y), ∃ y : (C : Set Y), (G.induce (C : Set Y)).Adj x y)
    (hLeaf : LeafTail G C Finset.univ)
    (hh : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset (C : Set Y)) (hAm : Amalgam H (G.induce (C : Set Y)) Finset.univ U)
    (n : ℕ) :
    R H n≤R G n ∧
    R G n≤(2*((n+1)*amalgamLeafBudget H G C)+1)*(R H n-1)+1 := by
  letI : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
  have hr := WildRamseyThreshold.ramsey_positive H (n+1) (R H n) (by omega) (R_least H n).1
  refine ⟨(copy_numbers G H (composed_seed_copy H G C U hAm) n).1,(R_least G n).2 ?_⟩
  exact transfer_from_deletion G H (n+1) (R H n) (amalgamLeafBudget H G C) hr
    (fun F hf => sparse_amalgam_leaf H G C hC hg hnoIso hLeaf hh hroot U hAm F hf)
    (R_least H n).1

theorem amalgam_leaf_pointwise (H : SimpleGraph Z) (G : SimpleGraph Y) (C : Finset Y)
    (hC : C.Nonempty) (hg : 2≤Fintype.card Y)
    (hnoIso : ∀ x : (C : Set Y), ∃ y : (C : Set Y), (G.induce (C : Set Y)).Adj x y)
    (hLeaf : LeafTail G C Finset.univ)
    (hh : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset (C : Set Y)) (hAm : Amalgam H (G.induce (C : Set Y)) Finset.univ U)
    (hedge : ∃x y,H.Adj x y)
    (hExp : ∀n,2^n+1≤R H n)
    (hbase : Tendsto (fun n=>B H (n+1)/A H (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) :=
  pointwise_of_same_colour G H (composed_seed_copy H G C U hAm) hedge
    (amalgamLeafBudget H G C)
    (fun n=>(amalgam_leaf_R_bound H G C hC hg hnoIso hLeaf hh hroot U hAm n).2)
    hExp hbase

/-- The explicit universal-role amalgam certifies no isolated targets. -/
theorem universal_noIso (H : SimpleGraph Z) (hh : 2≤Fintype.card Z)
    (hroot : ∃r,Universal H r) : ∀ x, ∃ y,H.Adj x y := by
  obtain ⟨r,hr⟩ := hroot
  letI : Nontrivial Z := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro x
  by_cases hx : x=r
  · subst x
    obtain ⟨y,hy⟩ := exists_ne r
    exact ⟨y,hr y hy⟩
  · exact ⟨r,(hr x hx).symm⟩

theorem amalgam_noIso (H : SimpleGraph Z) (G : SimpleGraph Y)
    (hh : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    {S U : Finset Y} (h : Amalgam H G S U) :
    ∀ x∈S,∃ y∈S,G.Adj x y := by
  induction h with
  | base e hb =>
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hab⟩ := universal_noIso H hh hroot a
    exact ⟨e b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,(hb.2 a b).mpr hab⟩
  | @attach S U e r hp hbl hr hrt hd hc ih =>
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨y,hy,hadj⟩ := ih x hx
      exact ⟨y,Finset.mem_union.mpr (Or.inl hy),hadj⟩
    · obtain ⟨a,ha,rfl⟩ := extras_preimage hx
      have hrtS : e r∈S := role_inclusion H G hp hrt
      exact ⟨e r,Finset.mem_union.mpr (Or.inl hrtS),(hbl.2 a r).mpr ((hr a ha).symm)⟩

/-- No extra no-isolate or size premise is needed from the actual
amalgam construction. -/
theorem amalgam_leaf_R_bound_native (H : SimpleGraph Z) (G : SimpleGraph Y) (C : Finset Y)
    (hLeaf : LeafTail G C Finset.univ)
    (hh : 2≤Fintype.card Z) (hroot : ∃r,Universal H r)
    (U : Finset (C : Set Y)) (hAm : Amalgam H (G.induce (C : Set Y)) Finset.univ U)
    (n : ℕ) :
    R H n≤R G n ∧
    R G n≤(2*((n+1)*amalgamLeafBudget H G C)+1)*(R H n-1)+1 := by
  obtain ⟨f,hfi,hfa⟩ := seed_copy H (G.induce (C : Set Y)) hAm
  letI : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
  let z : Z := Classical.choice inferInstance
  have hC : C.Nonempty := ⟨(f z).val,(f z).property⟩
  have hg : 2≤Fintype.card Y := hh.trans
    (Fintype.card_le_of_injective (Subtype.val ∘ f) (Subtype.val_injective.comp hfi))
  have hnoIso : ∀ x : (C : Set Y), ∃ y : (C : Set Y), (G.induce (C : Set Y)).Adj x y := by
    intro x
    obtain ⟨y,_,hy⟩ := amalgam_noIso H (G.induce (C : Set Y)) hh hroot hAm x (Finset.mem_univ _)
    exact ⟨y,hy⟩
  exact amalgam_leaf_R_bound H G C hC hg hnoIso hLeaf hh hroot U hAm n

#print axioms universal_noIso
#print axioms amalgam_noIso
#print axioms amalgam_leaf_R_bound_native

#check amalgam_leaf_pointwise
#print axioms amalgam_leaf_pointwise
#print axioms survive_union
#print axioms compose_deletions
#print axioms sparse_amalgam_leaf
#print axioms amalgam_leaf_R_bound
end
end WildRamseyDeletionCompose
