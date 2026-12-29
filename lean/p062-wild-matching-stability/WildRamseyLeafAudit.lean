import WildRamseyLeafLimit
import WildRamseyDensityAudit

namespace WildRamseyLeafAudit
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseyOriginalDensity
open WildRamseyMaximumBridge WildRamseyTwoLayer WildRamseyRecurrenceLimit
open WildRamseyLeafAttachment WildRamseyLeafTransfer WildRamseyLeafLimit
open WildRamseyDensityAudit
noncomputable section

/-- Paw = triangle on 0,1,2 with a genuine pendant edge 03. -/
def paw : SimpleGraph (Fin 4) where
  Adj x y := x≠y ∧ ((x≠3 ∧ y≠3) ∨ (x=0∧y=3) ∨ (x=3∧y=0))
  symm := ⟨fun x y h=>⟨h.1.symm,by
    rcases h.2 with h|h|h
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr (Or.inr ⟨h.2,h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

def C : Finset (Fin 4) := Finset.univ.erase 3
def seed := paw.induce (C : Set (Fin 4))

theorem seed_complete (x y : (C : Set (Fin 4))) : seed.Adj x y ↔ x≠y := by
  have hx : x.val≠3 := (Finset.mem_erase.mp x.property).1
  have hy : y.val≠3 := (Finset.mem_erase.mp y.property).1
  change (x.val≠y.val ∧ ((x.val≠3 ∧ y.val≠3) ∨ _ ∨ _)) ↔ x≠y
  constructor
  · intro h hi
    exact h.1 (congrArg Subtype.val hi)
  · intro h
    exact ⟨fun he=>h (Subtype.ext he),Or.inl ⟨hx,hy⟩⟩

theorem paw_order : LeafTail paw C Finset.univ := by
  have h3 : (3:Fin 4)∉C := by simp [C]
  have h : LeafTail paw C (insert 3 C) := LeafTail.attach LeafTail.base h3 (by
    intro x hx y hy hax hay
    have hx0 : x=0 := by
      have hx3 := (Finset.mem_erase.mp hx).1
      exact (show ¬(3:Fin 4)=x ∧ x=0 by simpa [paw,hx3] using hax).2
    have hy0 : y=0 := by
      have hy3 := (Finset.mem_erase.mp hy).1
      exact (show ¬(3:Fin 4)=y ∧ y=0 by simpa [paw,hy3] using hay).2
    exact hx0.trans hy0.symm)
  have hc : insert 3 C=Finset.univ := by simp [C]
  simpa only [hc] using h

theorem seed_no_iso (x : (C : Set (Fin 4))) : ∃y : (C : Set (Fin 4)),seed.Adj x y := by
  let u : (C : Set (Fin 4)) := ⟨0,by simp [C]⟩
  let v : (C : Set (Fin 4)) := ⟨1,by simp [C]⟩
  by_cases h : x=u
  · exact ⟨v,(seed_complete x v).mpr (by rw [h]; decide)⟩
  · exact ⟨u,(seed_complete x u).mpr h⟩

theorem paw_not_immune : ¬MatchingImmune paw := by
  intro hm
  let p (x : Fin 4) : Bool := decide (x=3)
  have hc : MatchingCross paw p := by
    intro x y z hxy hxz hpy hpz
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [paw,p]
  have hall := immunity_no_matching_cut paw hm p hc 0 3
  simp [p] at hall

def pawChord : SimpleGraph (Fin 4) := paw ⊔ SimpleGraph.edge 1 3

theorem paw_chord_illegal : ¬LeafTail pawChord C Finset.univ := by
  have hc : insert 3 C=Finset.univ := by simp [C]
  rw [←hc]
  apply one_extra_negative pawChord C 3 (by simp [C]) 0 1
    (by simp [C]) (by simp [C]) (by decide)
  · simp [pawChord,paw,SimpleGraph.edge_adj]
  · simp [pawChord,paw,SimpleGraph.edge_adj]

def tri := SimpleGraph.completeGraph (Fin 3)

theorem seed_copy_pair : Embeds tri seed ∧ Embeds seed tri := by
  have hcard : Fintype.card (Fin 3)=Fintype.card (C : Set (Fin 4)) := by simp [C]
  let e := Fintype.equivOfCardEq hcard
  constructor
  · exact ⟨e,e.injective,fun x y h=>(seed_complete (e x) (e y)).mpr
        (fun heq=>(SimpleGraph.top_adj x y).mp h (e.injective heq))⟩
  · exact ⟨e.symm,e.symm.injective,fun x y h=>(SimpleGraph.top_adj _ _).mpr
        (fun heq=>(seed_complete x y).mp h (e.symm.injective heq))⟩

theorem seed_number_equal (n : ℕ) : R seed n=R tri n ∧ W seed n=W tri n := by
  have h1 := copy_numbers seed tri seed_copy_pair.1 n
  have h2 := copy_numbers tri seed seed_copy_pair.2 n
  exact ⟨le_antisymm h2.1 h1.1,le_antisymm h2.2 h1.2⟩

theorem triangle_pointwise_original :
    Tendsto (fun n=>B tri (n+1)/A tri (n+1)) atTop (𝓝 1) := by
  have hc : Fintype.card {y : Fin 3 // y≠(0:Fin 3)}=2 := by simp
  have ha : (tri.induce {y|y≠(0:Fin 3)}).IsAcyclic := by
    apply SimpleGraph.IsAcyclic.of_card_le_two
    rw [ENat.card_eq_coe_fintype_card]
    change (↑(Fintype.card {y : Fin 3 // y≠(0:Fin 3)}) : ENat) ≤ 2
    rw [hc]
    norm_num
  exact WildRamseyApexForest.apex_forest_pointwise tri 0 ha (by omega)
    triangle_nonbipartite triangle_matching_immune

theorem paw_pointwise_original :
    Tendsto (fun n=>Real.log (W paw (n+1):ℝ)/Real.log (R paw (n+1):ℝ)) atTop (𝓝 1) := by
  apply leaf_pointwise paw C (by exact ⟨0,by simp [C]⟩) (by simp) seed_no_iso paw_order
  · intro n
    change 2^n+1≤R seed n
    rw [(seed_number_equal n).1]
    exact exponential_R tri triangle_nonbipartite triangle_matching_immune n
  · have he : (fun n : ℕ=>B seed (n+1)/A seed (n+1))=
        (fun n : ℕ=>B tri (n+1)/A tri (n+1)) := by
      funext n
      unfold A B
      rw [(seed_number_equal (n+1)).1,(seed_number_equal (n+1)).2]
    simpa only [seed,←he] using triangle_pointwise_original

#check leaf_R_bound
#check pointwise_of_same_colour
#check apex_leaf_pointwise
#check paw_pointwise_original
#print axioms leaf_contains
#print axioms single_attachment_iff
#print axioms extend_seed
#print axioms peel_core
#print axioms sparse_leaf
#print axioms same_colour_leaf
#print axioms copy_numbers
#print axioms leaf_R_bound
#print axioms pointwise_of_same_colour
#print axioms apex_leaf_pointwise
#print axioms univ_same_numbers
#print axioms paw_order
#print axioms seed_no_iso
#print axioms paw_not_immune
#print axioms paw_chord_illegal
#print axioms seed_number_equal
#print axioms triangle_pointwise_original
#print axioms paw_pointwise_original
end
end WildRamseyLeafAudit
