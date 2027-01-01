import OPL181WeightedCore

namespace OPL181

theorem six_route_data : ∀ p ∈ sixRoutes,
    p.Nodup ∧ checkChain p = true ∧ p.headD 0 ∈ terminals ∧
      p.getLastD 0 ∈ terminals ∧ p.headD 0 ≠ p.getLastD 0 ∧
      arm (p.headD 0) + pathWeight p + arm (p.getLastD 0) = 138 := by decide

theorem six_route_valid (p : List Vertex) (hp : p ∈ sixRoutes) :
    p.Nodup ∧ p.IsChain (fun a b => b ∈ neighbors a) :=
  ⟨(six_route_data p hp).1,checkChain_sound p (six_route_data p hp).2.1⟩

theorem six_route_empty_core : ∀ v : Vertex, ∃ p ∈ sixRoutes, v ∉ p := by decide

theorem six_route_count : sixRoutes.length = 6 := by decide

/-- Exact directed-table weight sum. No maximum claim is made in this partial module. -/
theorem declared_core_weight : ((List.finRange 18).map
    (fun v => ((edgeTable v).map Prod.snd).sum)).sum = 248 := by decide

end OPL181
