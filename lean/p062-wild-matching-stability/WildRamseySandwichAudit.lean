import WildRamseySandwich
import WildRamseyUniversalAudit

namespace WildRamseySandwichAudit
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseyOriginalDensity
open WildRamseyUniversalStrip WildRamseyUniversalAmalgam WildRamseyUniversalLimit
open WildRamseyUniversalAudit WildRamseyRecurrenceLimit WildRamseySandwich
noncomputable section
variable {Z Y : Type*} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]

/-- The exact cardinal arithmetic of an amalgamation supplies an actual
negative control: a full four-point block amalgamation has order 4 mod 3. -/
theorem amalgam_card (H : SimpleGraph Z) (G : SimpleGraph Y) {S U : Finset Y}
    (h : Amalgam H G S U) :
    ∃q : ℕ,S.card=Fintype.card Z+q*(Fintype.card Z-1) := by
  induction h with
  | base e hb =>
    refine ⟨0,?_⟩
    simp [imageAll,Finset.card_image_of_injective _ hb.1]
  | @attach S U e r hp hb hr hroot hd hc ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q+1,?_⟩
    rw [Finset.card_union_of_disjoint hd,extras_card e r hb.1,hq,Nat.add_mul,Nat.one_mul]
    omega

/-- Genuine mixed graph: omit vertex 6 only from the already certified
triple-diamond chain. There remain two diamond blocks {0,1,2,3},
{4,7,8,9} and a triangular block {1,4,5}. -/
def M : Finset (Fin 10) := Finset.univ.erase 6
abbrev V := (M : Set (Fin 10))
def mixed : SimpleGraph V := chain.induce (M : Set (Fin 10))

def mv (x : Fin 10) (hx : x≠6) : V :=
  ⟨x,Finset.mem_erase.mpr ⟨hx,Finset.mem_univ _⟩⟩

theorem diamond_into_mixed : Embeds diamond mixed := by
  let f (a : Fin 4) : V := mv (e0 a) (by
    intro he
    have hv := congrArg (fun x : Fin 10=>x.val) he
    change a.val=6 at hv
    omega)
  refine ⟨f,?_,?_⟩
  · intro a b h
    exact block0.1 (congrArg Subtype.val h)
  · intro a b h
    exact (block0.2 a b).mpr h

theorem mixed_into_chain : Embeds mixed chain :=
  ⟨Subtype.val,Subtype.val_injective,fun _ _ h=>h⟩

theorem mixed_order : Fintype.card V=9 := by simp [V,M]

theorem mixed_not_full_diamond_amalgam (U : Finset V) :
    ¬Amalgam diamond mixed Finset.univ U := by
  intro h
  obtain ⟨q,hq⟩ := amalgam_card diamond mixed h
  rw [Finset.card_univ,mixed_order] at hq
  simp at hq
  omega

/-- The mixed graph still has two vertex-disjoint triangles, so the
one-apex-forest sufficient theorem cannot be directly applied to it. -/
theorem mixed_no_apex (a : V) : ¬(mixed.induce {x|x≠a}).IsAcyclic := by
  by_cases h:a.val=0∨a.val=1∨a.val=2
  · have h4 : mv 4 (by decide)≠a := by
      intro he
      have hh : (4:Fin 10)=a.val := congrArg Subtype.val he
      rcases h with h|h|h <;> rw [h] at hh <;> norm_num at hh
    have h7 : mv 7 (by decide)≠a := by
      intro he
      have hh : (7:Fin 10)=a.val := congrArg Subtype.val he
      rcases h with h|h|h <;> rw [h] at hh <;> norm_num at hh
    have h8 : mv 8 (by decide)≠a := by
      intro he
      have hh : (8:Fin 10)=a.val := congrArg Subtype.val he
      rcases h with h|h|h <;> rw [h] at hh <;> norm_num at hh
    apply triangle_obstruction (mixed.induce {x|x≠a})
      ⟨mv 4 (by decide),h4⟩ ⟨mv 7 (by decide),h7⟩ ⟨mv 8 (by decide),h8⟩
    · change chain.Adj 4 7; simp [chain,blockAdj]
    · change chain.Adj 4 8; simp [chain,blockAdj]
    · change chain.Adj 7 8; simp [chain,blockAdj]
  · push_neg at h
    have h0 : mv 0 (by decide)≠a := fun he=>h.1 (congrArg Subtype.val he).symm
    have h1 : mv 1 (by decide)≠a := fun he=>h.2.1 (congrArg Subtype.val he).symm
    have h2 : mv 2 (by decide)≠a := fun he=>h.2.2 (congrArg Subtype.val he).symm
    apply triangle_obstruction (mixed.induce {x|x≠a})
      ⟨mv 0 (by decide),h0⟩ ⟨mv 1 (by decide),h1⟩ ⟨mv 2 (by decide),h2⟩
    · change chain.Adj 0 1; simp [chain,blockAdj]
    · change chain.Adj 0 2; simp [chain,blockAdj]
    · change chain.Adj 1 2; simp [chain,blockAdj]

/-- The actual least ordinary and wild quantities, not an auxiliary model. -/
theorem mixed_pointwise_original :
    Tendsto (fun n=>Real.log (W mixed (n+1):ℝ)/Real.log (R mixed (n+1):ℝ)) atTop (𝓝 1) :=
  amalgam_subgraph_pointwise diamond mixed chain diamond_into_mixed mixed_into_chain
    (by simp) ⟨0,diamond_u0⟩ U chain_amalgam ⟨0,1,by simp [diamond]⟩
    (exponential_R diamond diamond_nonbipartite diamond_immune)
    (WildRamseyApexForest.apex_forest_pointwise diamond 0 diamond_apex (by simp)
      diamond_nonbipartite diamond_immune)

#check mixed_pointwise_original
#print axioms amalgam_card
#print axioms mixed_order
#print axioms diamond_into_mixed
#print axioms mixed_into_chain
#print axioms mixed_not_full_diamond_amalgam
#print axioms mixed_no_apex
#print axioms mixed_pointwise_original
end
end WildRamseySandwichAudit
