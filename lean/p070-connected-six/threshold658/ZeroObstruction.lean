/- MIT. Copyright (c) 2026 Repository contributors. See LICENSE.
   Derived from threshold648-mod3/Conjectures/ConnectedEdgePartitions/FourObstruction.lean by derive646.py. -/
import ZeroExcluded
import Conjectures.ConnectedEdgePartitions.FinalCounting
namespace ConnectedEdgePartitions.ModZero
open Finset ZeroTable

set_option maxRecDepth 2000 in
set_option maxHeartbeats 0 in
theorem neighbor_own_copy : ∀ (i : Fin 4) (c : Fin 108) (k : Fin 3),
    rel i (labA (nb c k)) ≠ 0 → rel i (labC c) ≠ 0 := by decide +kernel

def inCopy (i : Fin 4) (v : Fin 108 ⊕ Fin 108) : Prop :=
  rel i (v.elim (fun a => labA a.1) fun c => labC c.1) ≠ 0

open scoped Classical in
theorem four_obstruction {F : Fin 108 → Fin 3 → Prop} [∀ c k, Decidable (F c k)]
    (E : Finset (Fin 108)) (hE : #E ≤ 1)
    (hEL : ∀ c ∈ E, ∃ k l : Fin 3, k ≠ l ∧ F c k ∧ F c l ∧
      degA nb F (nb c k) = 1 ∧ degA nb F (nb c l) = 1)
    (hF : ∀ (TA TC : Fin 108 → Prop), (∀ c k, F c k → (TA (nb c k) ↔ TC c)) →
      ∀ c c', c ∉ E → c' ∉ E → TC c → TC c')
    (hbad : #{a | degA nb F a ≠ 2} + #{c | degC F c ≠ 2} ≤ 4)
    (hex : (#{a | degA nb F a ≠ 2} + #{c | degC F c ≠ 2} ≤ 3) ∨ Concentrated nb F) : False := by
  classical
  let Bad := (univ.filter fun a => degA nb F a ≠ 2).disjSum (univ.filter fun c => degC F c ≠ 2)
  have hB : #Bad ≤ 4 := by simpa [Bad,card_disjSum] using hbad
  have h : ∀ i : Fin 4, ∃ v : Fin 108 ⊕ Fin 108, v ∈ Bad ∧ inCopy i v := by
    intro i
    rcases copy_exception_excluding E hE hEL hF i i.2 with ⟨a,h1,h2⟩ | ⟨c,h1,h2⟩
    · exact ⟨.inl a,by simpa [Bad] using h2,h1⟩
    · exact ⟨.inr c,by simpa [Bad] using h2,h1⟩
  choose v hv hr using h
  have hinj : Function.Injective v := by
    intro i j he
    exact Fin.ext (rel_unique (hr i) (by rw [he];exact hr j))
  have hs : univ.image v ⊆ Bad := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact hv i
  have hcard : #(univ.image v) = 4 := by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have hBI := card_le_card hs
  rcases hex with h3 | hh
  · have : #Bad ≤ 3 := by simpa [Bad,card_disjSum] using h3
    omega
  have heq : univ.image v = Bad := eq_of_subset_of_card_le hs (by omega)
  have hpair : ∃ u w : Fin 108 ⊕ Fin 108, u ∈ Bad ∧ w ∈ Bad ∧ u ≠ w ∧
      ∀ i j : Fin 4, inCopy i u → inCopy j w → i = j := by
    rcases hh with ⟨c,k,hc,hk⟩ | ⟨c,k,l,hkl,hk,hl⟩
    · refine ⟨.inr c,.inl (nb c k),by simpa [Bad] using hc,by simpa [Bad] using hk,by simp,?_⟩
      intro i j hi hj
      exact Fin.ext (rel_unique hi (neighbor_own_copy j c k hj))
    · refine ⟨.inl (nb c k),.inl (nb c l),by simpa [Bad] using hk,by simpa [Bad] using hl,?_,?_⟩
      · intro hh
        exact hkl (nb_injective c (Sum.inl.inj hh))
      · intro i j hi hj
        exact Fin.ext (rel_unique (neighbor_own_copy i c k hi) (neighbor_own_copy j c l hj))
  obtain ⟨u,w,hu,hw,hne,hc⟩ := hpair
  rw [←heq] at hu hw
  obtain ⟨i,_,hi⟩ := mem_image.mp hu
  obtain ⟨j,_,hj⟩ := mem_image.mp hw
  have hh : i = j := hc i j (hi ▸ hr i) (hj ▸ hr j)
  exact hne (hi.symm.trans (hh.symm ▸ hj))

end ConnectedEdgePartitions.ModZero
