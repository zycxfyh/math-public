/- Ordered cycle-family certificate for the exact original Nat inequality.
   All graph path/bipartite/transversal premises are now derived from the
   actual supplied walks and parity-covering anchors. No cactus classifier. -/
import FCWOW40CycleOrder
import FCWOW40EvenHit
import FCWOW40OddBipartite

namespace FCWOW40OrderedCycleCertificate
open SimpleGraph Finset FCWOW40Ambient FCWOW40CycleOrder FCWOW40EvenHit FCWOW40OddBipartite
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {k : Nat}

/-- Every actual cycle has an anchor of some listed cycle of the same
    parity on its support. Listing one representative of every actual
    cycle in root-first order implies this coverage condition. -/
theorem ordered_cycle_original_nat
    (a : Fin (k+1) → V) (q : ∀ i, G.Walk (a i) (a i))
    (hc : ∀ i, (q i).IsCycle)
    (hinter : ∀ i j, i<j → ∀ z ∈ (q i).support, z ∈ (q j).support → z=a j)
    (hcover : ∀ {v : V} (p : G.Walk v v), p.IsCycle →
        ∃ i, p.length % 2 = (q i).length % 2 ∧ a i ∈ p.support) :
    pathCoverNumber G+bipSize G+1 ≤ 2*forestSize G := by
  let E := evenIndices a q
  let O := oddIndices a q
  let D := E.image a
  let R := O.image a
  let T : Finset V := univ \ R
  have hd : D.card ≤ E.card := Finset.card_image_le
  have hr : R.card ≤ O.card := Finset.card_image_le
  have ht : Fintype.card V ≤ T.card+O.card := by
    have hs : T.card+R.card=Fintype.card V := by
      simpa [T] using Finset.card_sdiff_add_card_eq_card
        (show R ⊆ (univ : Finset V) from subset_univ R)
    omega
  have hD : EvenCycleHit G D := by
    intro v p hp hev
    obtain ⟨i,hpar,hai⟩ := hcover p hp
    have hi : i∈E := by
      have hi' : (q i).length % 2 = 0 := hpar.symm.trans hev
      simp [E,evenIndices,hi']
    exact ⟨a i,hai,mem_image.mpr ⟨i,hi,rfl⟩⟩
  have hcycles : EverySimpleCycleEven (G.induce (T : Set V)) := by
    intro v p hp
    let f : G.induce (T : Set V) ↪g G := SimpleGraph.Embedding.induce _
    let w := p.map f.toHom
    have hw : w.IsCycle := hp.map f.injective
    obtain ⟨i,hpar,hai⟩ := hcover w hw
    have hh : w.length = p.length := Walk.length_map _ _
    by_contra hn
    have hi : i∈O := by
      have hi' : (q i).length % 2 ≠ 0 := by
        intro hi'
        exact hn (by rw [← hh,hpar,hi'])
      simp [O,oddIndices]
      omega
    have haR : a i∈R := mem_image.mpr ⟨i,hi,rfl⟩
    change a i ∈ (p.map f.toHom).support at hai
    rw [Walk.support_map] at hai
    obtain ⟨z,_,hza⟩ := List.mem_map.mp hai
    change z.val=a i at hza
    have hzT : z.val∈T := z.property
    exact (mem_sdiff.mp hzT).2 (hza.symm ▸ haR)
  have hT : BipartiteLiteral (G.induce (T : Set V)) := bipartite_of_cycles_even hcycles
  obtain ⟨P,hP,hcount⟩ := rooted_cycle_path_cover_saving a q hc hinter
  exact cycle_deficiency_certificate G D T P E.card O.card hD hd hT ht hP hcount

end FCWOW40OrderedCycleCertificate
