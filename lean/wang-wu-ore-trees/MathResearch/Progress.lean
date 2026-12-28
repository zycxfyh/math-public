/-
SPDX-License-Identifier: Apache-2.0
A local progress theorem and an alternative completion of Wang--Wu 4.2.
Only the starting tree and the bridge to Mathlib are used from the
upstream existence proof. Neither the upstream Low invariant nor its
completion theorem is invoked here.
-/
import MathResearch.Count

namespace LocalTransfer
open Finset OreTree
open OreTree.Mx (C0)
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S U : Finset V} {d : V → ℕ}

/-- Given ANY proper admissible vertex set, add two vertices while retaining
the old vertex set. Tree edges and the roles of odd vertices may change. -/
theorem extend_two (hO : Ore G) (hS : Even #S) (t : Adm G S U d) (proper : U ≠ univ) :
    ∃ y z : V, y ∉ U ∧ z ∉ U ∧ y ≠ z ∧ ∃ f, Adm G S (insert z (insert y U)) f := by
  classical
  by_contra hn
  have candidates : ∃ k : ℕ, ∃ e, Adm G S U e ∧ #(C0 G U e) = k :=
    ⟨_,d,t,rfl⟩
  obtain ⟨e,he,hk⟩ := Nat.find_spec candidates
  have stuck : Stuck G S U e := by
    refine ⟨he, ?_⟩
    intro a y z ha da hy hz hyz h'
    exact hn ⟨y,z,hy,hz,hyz,_,h'⟩
  obtain ⟨f,hf,_,lt⟩ := stuck.smaller hO (stuck.two_missing hS proper)
  have le : Nat.find candidates ≤ #(C0 G U f) := Nat.find_min' candidates ⟨f,hf,rfl⟩
  omega

/-- The starting tree can be arbitrary. No degree comparison on two
omitted vertices or hypothesis on a distinguished leaf is needed. -/
theorem complete_any (hO : Ore G) (hS : Even #S) (t : Adm G S U d) :
    ∃ f, Adm G S univ f := by
  classical
  let candidates := (univ : Finset (Finset V)).filter (fun X => U ⊆ X ∧ ∃ e, Adm G S X e)
  have u : U ∈ candidates := mem_filter.mpr ⟨mem_univ _,Subset.rfl,d,t⟩
  obtain ⟨X,hX,maximal⟩ := exists_max_image candidates Finset.card ⟨U,u⟩
  obtain ⟨_,ux,e,t'⟩ := mem_filter.mp hX
  by_cases done : X = univ
  · exact ⟨e,done ▸ t'⟩
  obtain ⟨y,z,hy,hz,hyz,f,hf⟩ := extend_two hO hS t' done
  have ex : insert z (insert y X) ∈ candidates := mem_filter.mpr
    ⟨mem_univ _,fun w hw => mem_insert_of_mem (mem_insert_of_mem (ux hw)),f,hf⟩
  have le := maximal _ ex
  have lt := card_le_card (subset_insert z (insert y X))
  rw [card_insert_of_notMem hy] at lt
  omega

/-- Alternative proof with the same Mathlib statement as Wang--Wu Q4.2. -/
theorem prescribed (G : SimpleGraph V) [DecidableRel G.Adj]
    (hO : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y)
    (S : Finset V) (hne : S.Nonempty) (hS : Even #S) :
    ∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj), T ≤ G ∧ T.IsTree ∧
      ∀ v, if v ∈ S then T.degree v = 1 ∨ T.degree v = 3 else T.degree v = 2 := by
  obtain ⟨z,hz⟩ := hne
  have odd : Odd #(S.erase z) := by
    rw [card_erase_of_mem hz]
    have nz := card_pos.mpr (show S.Nonempty from ⟨z,hz⟩)
    obtain ⟨k,hk⟩ := hS
    exact ⟨k-1,by omega⟩
  obtain ⟨U,d,t,_,_⟩ := OreTree.goal (G := G) hO hz odd
  obtain ⟨f,hf⟩ := complete_any hO hS t
  obtain ⟨T,i,sub,tree,deg⟩ := hf.tree.graph
  refine ⟨T,i,sub,tree,fun v => ?_⟩
  rw [deg]
  split_ifs with hv
  · exact hf.odd v (mem_univ v) hv
  · exact hf.even v (mem_univ v) hv

end LocalTransfer
