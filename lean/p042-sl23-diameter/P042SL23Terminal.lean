/- NEW UNCOMPILED. Exact finite case of the original symmetric-generator
diameter question, not a statement for variable n,q. -/
import P042SL23Pairs0
import P042SL23Pairs1
import P042SL23Pairs2
import P042SL23Pairs3
import P042SL23SinglePair
namespace SL23Research
theorem pair_good (g h : G) : pairGood g h := by
  obtain ⟨i,rfl⟩ := enum_surj g
  obtain ⟨j,rfl⟩ := enum_surj h
  fin_cases i
  · exact pair_row0 j
  · exact pair_row1 j
  · exact pair_row2 j
  · exact pair_row3 j
  · exact pair_row4 j
  · exact pair_row5 j
  · exact pair_row6 j
  · exact pair_row7 j
  · exact pair_row8 j
  · exact pair_row9 j
  · exact pair_row10 j
  · exact pair_row11 j
  · exact pair_row12 j
  · exact pair_row13 j
  · exact pair_row14 j
  · exact pair_row15 j
  · exact pair_row16 j
  · exact pair_row17 j
  · exact pair_row18 j
  · exact pair_row19 j
  · exact pair_row20 j
  · exact pair_row21 j
  · exact pair_row22 j
  · exact pair_row23 j
theorem generating_pair_radius_four (S : Finset G) (hs : Symmetric S)
    (gen : Generates S) : ∃ g∈S,∃ h∈S,ball (pairSet g h) 4=Finset.univ := by
  have hg : ∃ g∈S,¬Q g := by
    by_contra! hn
    obtain ⟨u,hu⟩ := q_proper
    exact hu (generated_preserves S gen Q q_one q_mul hn u)
  obtain ⟨g,hgm,hg⟩ := hg
  have hh : ∃ h∈S,g*h≠h*g := by
    by_contra! hn
    obtain ⟨u,hu⟩ := outside_noncentral g hg
    have hmul : ∀ x y:G, g*x=x*g → g*y=y*g → g*(x*y)=(x*y)*g := by
      intro x y hx hy
      calc
        g*(x*y)=(g*x)*y := (mul_assoc _ _ _).symm
        _=(x*g)*y := by rw [hx]
        _=x*(g*y) := mul_assoc _ _ _
        _=x*(y*g) := by rw [hy]
        _=(x*y)*g := (mul_assoc _ _ _).symm
    exact hu (generated_preserves S gen (fun x=>g*x=x*g) (by simp) hmul hn u)
  obtain ⟨h,hhm,hh⟩ := hh
  rcases pair_good g h with H|H|H
  · exact (hg H).elim
  · exact (hh H).elim
  · exact ⟨g,hgm,h,hhm,H⟩
theorem every_symmetric_generating_set_upper_four (S : Finset G) (hs : Symmetric S)
    (hgen : Subgroup.closure (S : Set G)=⊤) : DiameterLE S 4 := by
  obtain ⟨g,hg,h,hh,he⟩ := generating_pair_radius_four S hs (generates_of_closure S hs hgen)
  apply (diameter_iff_ball S 4).mpr
  apply Finset.eq_univ_of_forall
  intro x
  apply ball_mono_set (pairSet_subset hs hg hh) 4
  rw [he]
  simp
def extremal : Finset G := pairSet (enumerated 2) (enumerated 5)
def negIdentity : G := enumerated 15
theorem negIdentity_matrix :
    (negIdentity : Matrix (Fin 2) (Fin 2) (ZMod 3)) = -1 := by decide +kernel
theorem extremal_symmetric : Symmetric extremal := by
  unfold Symmetric
  decide +kernel
theorem extremal_ball_four : ball extremal 4=Finset.univ := idx_full 2 5 extremal_idx_full
theorem idx_missing (i j v : Fin 24) (n : ℕ) (h : v ∉ ballIdx (pairIdx i j) n) :
    enumerated v ∉ ball (pairSet (enumerated i) (enumerated j)) n := by
  rw [← pairIdx_map,← ballIdx_map]
  intro hv
  obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hv
  exact h (enum_inj he ▸ hw)
theorem extremal_neg_missing : negIdentity ∉ ball extremal 3 :=
  idx_missing 2 5 15 3 extremal_idx_missing
theorem extremal_diameter_four :
    Symmetric extremal ∧ Subgroup.closure (extremal : Set G)=⊤ ∧
    DiameterLE extremal 4 ∧ ¬DiameterLE extremal 3 := by
  have hfour := (diameter_iff_ball extremal 4).mpr extremal_ball_four
  have hgen : Generates extremal := by
    intro g
    obtain ⟨w,hw,hp,_⟩ := hfour g
    exact ⟨w,hw,hp⟩
  exact ⟨extremal_symmetric,closure_of_generates extremal hgen,hfour,
    fun h=>extremal_neg_missing (by rw [(diameter_iff_ball extremal 3).mp h]; simp)⟩
/-- Worst diameter (minimum uniform upper bound) over every native
symmetric generating finset of SL(2,F3). Identity allowed, harmless. -/
theorem worst_symmetric_diameter_exact :
    IsLeast {r : ℕ | ∀ S : Finset G, Symmetric S →
      Subgroup.closure (S : Set G)=⊤ → DiameterLE S r} 4 := by
  refine ⟨every_symmetric_generating_set_upper_four,?_⟩
  intro r hr
  by_contra! h
  have hf := hr extremal extremal_symmetric extremal_diameter_four.2.1
  apply extremal_diameter_four.2.2.2
  intro g
  obtain ⟨w,hw,hp,hlen⟩ := hf g
  exact ⟨w,hw,hp,by omega⟩
#print axioms card_native
#print axioms q_mul
#print axioms generating_pair_radius_four
#print axioms every_symmetric_generating_set_upper_four
#print axioms extremal_diameter_four
#print axioms worst_symmetric_diameter_exact
end SL23Research

