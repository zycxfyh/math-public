import Q810Query

namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V] [Fintype V]

/-- If u,v have no path at all in G and H adds their direct edge,
every retained set containing them witnesses a distinct changed query.
This is the exact lower bound needed for cross additions in disjoint unions. -/
theorem cross_add_lower {G H : SimpleGraph V} {u v : V} (huv : u < v)
    (hn : ¬ G.Reachable u v) (ha : H.Adj u v) :
    2 ^ (Fintype.card V - 2) ≤ distance G H := by
  classical
  let rest := ((Finset.univ : Finset V).erase u).erase v
  let a := rest.powerset
  let f := Query.endpoints u v huv
  have hi : Set.InjOn f (a : Set (Finset V)) := by
    intro X hx Y hy he
    have hx' : X ⊆ rest := Finset.mem_powerset.mp hx
    have hy' : Y ⊆ rest := Finset.mem_powerset.mp hy
    have hr : insert u (insert v X) = insert u (insert v Y) :=
      congrArg Query.kept he
    have disjointUV : ∀ {T : Finset V}, T ⊆ rest → ∀ w ∈ T, w ≠ u ∧ w ≠ v := by
      intro T hT w hw
      have hmem := Finset.mem_erase.mp (hT hw)
      exact ⟨(Finset.mem_erase.mp hmem.2).1, hmem.1⟩
    ext w
    constructor
    · intro hw
      obtain ⟨hu,hv⟩ := disjointUV hx' w hw
      have hmem : w ∈ insert u (insert v X) :=
        Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hw)))
      rw [hr] at hmem
      simpa only [Finset.mem_insert, hu, hv, false_or] using hmem
    · intro hw
      obtain ⟨hu,hv⟩ := disjointUV hy' w hw
      have hmem : w ∈ insert u (insert v Y) :=
        Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hw)))
      rw [← hr] at hmem
      simpa only [Finset.mem_insert, hu, hv, false_or] using hmem
  have hs : a.image f ⊆ mismatches G H := by
    intro q hq
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hq
    apply (mem_mismatches G H (f T)).mpr
    intro he
    have hc : connected H (f T) := adjacent_connected H (f T) ha
    exact hn (connected_lift G (f T) (he.mpr hc))
  have hu : u ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  have hv : v ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ _⟩
  have hc : rest.card = Fintype.card V - 2 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, Finset.card_univ]
    omega
  calc
    2 ^ (Fintype.card V - 2) = a.card := by
      dsimp [a]
      rw [Finset.card_powerset, hc]
    _ = (a.image f).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ distance G H := Finset.card_le_card hs

end Q810
