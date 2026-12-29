import ProfileMiddleGlobalTightNative
import ProfileMiddleGlobalSharperGap

namespace SparsePartition.RealPower
noncomputable section
open SimpleGraph

def interGate60 (m : ℕ) : Prop := (m%2=0 ∧ 60 ≤ m) ∨ 805 ≤ m

lemma inter_gate60_error {m : ℕ} (hm : interGate60 m) :
    26/(3*(m:ℝ)^2)+2*((m%2:ℕ):ℝ)/m < 1/400 :=
  inter_error_tighter_of (n:=60) (o:=805) (delta:=1/400) hm
    (by omega) (by omega) (by norm_num) (by norm_num)

/-- Exact actual complete-shore maximum and all maximizing sizes,
with the new sufficient even60/odd805 guard. -/
theorem inter_global_center_60_805 {m : ℕ} {p : ℝ} (hm : interGate60 m)
    (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, minimumValue p 3 m (m+m/2)=some c ∧ maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, (minimumValue p 3 m a=some c ↔ a=m+m/2∨a=2*m-m/2) := by
  have hm60 : 60 ≤ m := by rcases hm with ⟨_,h⟩|h <;> omega
  have hgap : InterContinuousGap p (1/400) := fun _ hx hx1=>inter_uniform_gap_tighter hp hp3 hx hx1
  exact inter_global_center_guarded hm60 hp hp3 hgap (inter_gate60_error hm)

/-- Original graph-level classification, every real exponent in
[2,3]; no new hypothesis on graphs beyond the original bipartite restriction. -/
theorem inter_global_extremizer_60_805 {m : ℕ} {p : ℝ} (hm : interGate60 m)
    (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, ∀ G : SimpleGraph (Fin a⊕Fin (3*m-a)),
      G ≤ completeBipartiteGraph (Fin a) (Fin (3*m-a)) →
      ((∀ t : Fin a⊕Fin (3*m-a)→Fin 3, balanced m t → c^(1/p:ℝ) ≤ graphNorm p G t) ↔
      G=completeBipartiteGraph (Fin a) (Fin (3*m-a)) ∧ (a=m+m/2∨a=2*m-m/2)) := by
  have hm60 : 60 ≤ m := by rcases hm with ⟨_,h⟩|h <;> omega
  have hgap : InterContinuousGap p (1/400) := fun _ hx hx1=>inter_uniform_gap_tighter hp hp3 hx hx1
  exact inter_global_extremizer_guarded hm60 hp hp3 hgap (inter_gate60_error hm)

#print axioms inter_gate60_error
#print axioms inter_global_center_60_805
#print axioms inter_global_extremizer_60_805
end
end SparsePartition.RealPower
