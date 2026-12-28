import LovaszFourSevenNoLeaf
import LovaszFourSevenSelection

namespace LovaszMin.FourSevenUniqueStrong
open Classical FourSmall FourSevenPaths FourSevenCount FourSevenSelection
open scoped BigOperators
noncomputable section

theorem noleaf_min_degree_two {g : Graph 7} {q : Fin 4→Fin 7}
    (hq : Function.Injective q) (hm : MinimalT g (some∘q))
    {ms : Fin 4→Fin 7→Fin 7} (hM : ∀ i,Matching g (some (q i)) (ms i))
    (hh : 4≤(FourSmallGeneral.High g).card) :
    ∀ v,2≤degree g v := by
  intro v
  by_contra h
  have hp := positive_degrees_from_distinct hq hM v
  have hd : degree g v=1 := by omega
  rw [degree_eq_filter_card] at hd
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hd
  have hl : BasisCatalog.Leaf g v w := by
    intro x
    have e : x∈Finset.univ.filter (fun y=>g.adj v y=true) ↔ x∈({w}:Finset (Fin 7)) :=
      by rw [hw]
    simpa using e
  exact FourSevenNoLeaf.no_leaf_high7 hq hm hM hh hl

theorem high_degree_sum_lower_two (g : Graph 7) (hp : ∀ v,2≤degree g v) :
    14+(FourSmallGeneral.High g).card ≤ ∑ v : Fin 7,degree g v := by
  have h : (∑ v : Fin 7, (2+(if 3≤degree g v then 1 else 0))) ≤
      ∑ v : Fin 7,degree g v := by
    apply Finset.sum_le_sum
    intro v hv
    by_cases h' : 3≤degree g v
    · simpa [h'] using h'
    · simpa [h'] using hp v
  rw [Finset.sum_add_distrib,Finset.sum_boole] at h
  simpa [FourSmallGeneral.High] using h

theorem two_nonunique_impossible_high7 {g : Graph 7} {q : Fin 4→Fin 7}
    (hq : Function.Injective q) (hmin : MinimalT g (some∘q))
    {ms : Fin 4→Fin 7→Fin 7} (hm : ∀ k,Matching g (some (q k)) (ms k))
    (hh : 4≤(FourSmallGeneral.High g).card) (hdeg : ∀ v,2≤degree g v)
    {i j : Fin 4} (hne : i≠j)
    {mi mj : Fin 7→Fin 7} (hmi : Matching g (some (q i)) mi) (hmj : Matching g (some (q j)) mj)
    (hi : ms i≠mi) (hj : ms j≠mj) : False := by
  have hs : (∑ k : Fin 4,(ForcedLows g (q k) (ms k)).card) ≤
      ∑ k : Fin 4, if k=i∨k=j then (1:Nat) else 3 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k=i∨k=j
    · rcases hk with hki|hkj
      · subst k; simpa using forced_lows_le_one (hm i) hmi hi
      · subst k; simpa using forced_lows_le_one (hm j) hmj hj
    · simpa [hk] using forced_lows_le_three (hm k)
  have hb := two_nonunique_sum_bound i j hne
  have hlen := forceCover_len g q ms
  have hupper := total_degree_le_twice_length _ (forced_cover_edges hmin hm)
  have hlower := high_degree_sum_lower_two g hdeg
  change (∑ v : Fin 7,degree g v)≤2*(forceCover g q ms).length at hupper
  change 14+(Finset.univ.filter (fun v=>3≤degree g v)).card≤(∑ v : Fin 7,degree g v) at hlower
  change 4≤(Finset.univ.filter (fun v=>3≤degree g v)).card at hh
  omega


#print axioms noleaf_min_degree_two
#print axioms two_nonunique_impossible_high7
end
end LovaszMin.FourSevenUniqueStrong
