import N2K1U
import N4K1U
import N4K2R0
import N4K2R1
import N4K2U
import N6K1U
import N6K2R0
import N6K2R1
import N6K2U
import N6K3R0
import N6K3R1
import N6K3U
namespace MatchingCount
set_option maxRecDepth 100000

-- The rank k is zero-based. The original oracle gives a number r
-- in [0, floor((k+1)/2)]. MatchWorstExact is precisely the worst
-- achievable deterministic comparison depth over its feasible announcements.
def MatchWorstExact {m : Nat} (k : Key m) (d : Nat) : Prop :=
  (∀ r ≤ (k.val+1)/2, ∃ t : Tree m, height t ≤ d ∧ Correct k (some r) [] t) ∧
    ∃ r ≤ (k.val+1)/2, ∀ t : Tree m, height t < d → ¬ Correct k (some r) [] t

theorem exact_unique {m : Nat} {k : Key m} {ann : Option Nat} {d e : Nat}
    (hd : Exact k ann d) (he : Exact k ann e) : d=e := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · obtain ⟨t,ht,hc⟩ := hd.1
    exact he.2 t (by omega) hc
  · obtain ⟨t,ht,hc⟩ := he.1
    exact hd.2 t (by omega) hc

theorem exact_feasible {m : Nat} {k : Key m} {ann : Option Nat} {d : Nat}
    (hd : 0<d) (h : Exact k ann d) : ∃ p : Order m, Legal k ann p := by
  by_contra hnone
  apply h.2 (.leaf k) (by simpa [height] using hd)
  intro p hp _
  exact False.elim (hnone ⟨p,hp⟩)

theorem first_worst {m : Nat} {k : Key m} {d : Nat} (hk : k.val = 0)
    (h : Exact k none d) : MatchWorstExact k d := by
  obtain ⟨hu,hl⟩ := exact_first_match hk h
  refine ⟨?_,⟨0,by omega,hl⟩⟩
  intro r hr
  have he : r=0 := by omega
  simpa [he] using hu

theorem n2_k1_worst : MatchWorstExact (0 : Key 1) 1 := first_worst rfl N2K1Uexact
theorem n4_k1_worst : MatchWorstExact (0 : Key 2) 3 := first_worst rfl N4K1Uexact
theorem n6_k1_worst : MatchWorstExact (0 : Key 3) 5 := first_worst rfl N6K1Uexact

theorem n4_k2_worst : MatchWorstExact (1 : Key 2) 3 := by
  refine ⟨?_,⟨0,by decide,N4K2R0exact.2⟩⟩
  intro r hr
  have h : r=0 ∨ r=1 := by change r ≤ 1 at hr; omega
  rcases h with rfl|rfl
  · exact N4K2R0exact.1
  · obtain ⟨t,ht,hc⟩ := N4K2R1exact.1
    exact ⟨t,by omega,hc⟩
theorem n6_k2_worst : MatchWorstExact (1 : Key 3) 6 := by
  refine ⟨?_,⟨0,by decide,N6K2R0exact.2⟩⟩
  intro r hr
  have h : r=0 ∨ r=1 := by change r ≤ 1 at hr; omega
  rcases h with rfl|rfl
  · exact N6K2R0exact.1
  · obtain ⟨t,ht,hc⟩ := N6K2R1exact.1
    exact ⟨t,by omega,hc⟩
theorem n6_k3_worst : MatchWorstExact (2 : Key 3) 7 := by
  refine ⟨?_,⟨1,by decide,N6K3R1exact.2⟩⟩
  intro r hr
  have h : r=0 ∨ r=1 := by change r ≤ 1 at hr; omega
  rcases h with rfl|rfl
  · obtain ⟨t,ht,hc⟩ := N6K3R0exact.1
    exact ⟨t,by omega,hc⟩
  · exact N6K3R1exact.1

theorem announced_n4_k1 : Exact (0 : Key 2) (some 0) 3 :=
  exact_first_match rfl N4K1Uexact
theorem announced_n6_k1 : Exact (0 : Key 3) (some 0) 5 :=
  exact_first_match rfl N6K1Uexact
theorem announced_n2_k1 : Exact (0 : Key 1) (some 0) 1 :=
  exact_first_match rfl N2K1Uexact

theorem control_not_pair_symmetry : pairCheck ([0,2,1,3] : List (Key 2)) = false := by decide
theorem control_wrong_leaf : upperCheck (1 : Key 2) none (.leaf 0) = false := by decide
theorem control_missing_branch : checkRow (1 : Key 2) none (fun i =>
    if i=0 then ⟨[],1,([0,1,2,3] : List (Key 2)),[0,2,1,3],[]⟩ else defaultRow 2) 0 = false := by decide
theorem control_cycle_reference :
    branchCheck (m:=1) none (fun _ => defaultRow 1) 0 0 1 (.ref true 0 [0,1]) = false := by decide
theorem control_pair_swap : pairCheck ([1,0,3,2] : List (Key 2)) = true := by decide
end MatchingCount


