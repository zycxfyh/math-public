/- P074 actual cycle listing bridge, UNCOMPILED. Uses existing pinned
   SimpleGraph.IsCycles rather than a new finite path enumeration. -/
import P074OuterStructure
import P074EvenSigns
import Mathlib.Combinatorics.SimpleGraph.Matching
namespace P074
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

def exteriorGraph (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj v w := v∈exterior U ∧ w∈exterior U ∧ G.Adj v w
  symm.symm := fun _ _ h=>⟨h.2.1,h.1,h.2.2.symm⟩
  loopless.irrefl := fun v h=>h.2.2.ne rfl

theorem exteriorGraph_neighbors (G : SimpleGraph V) (U : Finset V)
    (v : V) (hv : v∈exterior U) :
    (exteriorGraph G U).neighborFinset v=neighborsIn G (exterior U) v := by
  ext w
  rw [(exteriorGraph G U).mem_neighborFinset v w]
  change (v∈exterior U ∧ w∈exterior U ∧ G.Adj v w) ↔ w∈neighborsIn G (exterior U) v
  simp [neighborsIn,hv]

theorem exteriorGraph_isCycles (G : SimpleGraph V) (U : Finset V)
    (hdeg : ∀ x∈exterior U,(neighborsIn G U x).card=1 ∧
      (neighborsIn G (exterior U) x).card=2) :
    (exteriorGraph G U).IsCycles := by
  intro v h
  obtain ⟨w,hw⟩ := h
  have ha : (exteriorGraph G U).Adj v w := hw
  have hv : v∈exterior U := ha.1
  rw [SimpleGraph.ncard_neighborSet,←SimpleGraph.card_neighborFinset_eq_degree,
    exteriorGraph_neighbors G U v hv,(hdeg v hv).2]

def succCyclic {n : ℕ} (hn : 0<n) (i : Fin n) : Fin n :=
  ⟨if i.val+1=n then 0 else i.val+1,by have hi:=i.isLt; split <;> omega⟩

theorem succ_predCyclic {n : ℕ} (hn : 0<n) (i : Fin n) :
    succCyclic hn (predCyclic hn i)=i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases hz:i.val=0
  · have hp : (predCyclic hn i).val=n-1 := by simp [predCyclic,hz]
    have hp' : n-1+1=n := by omega
    simp [succCyclic,hp,hp',hz]
  · have hp : (predCyclic hn i).val=i.val-1 := by simp [predCyclic,hz]
    have hp' : i.val-1+1=i.val := by omega
    have hn' : i.val≠n := by omega
    simp [succCyclic,hp,hp',hn']

theorem predCyclic_ne_succ {n : ℕ} (hn : 0<n) (h3 : 3≤n) (i : Fin n) :
    predCyclic hn i≠succCyclic hn i := by
  intro h
  have he := congrArg (fun k : Fin n=>k.val) h
  change (if i.val=0 then n-1 else i.val-1)=(if i.val+1=n then 0 else i.val+1) at he
  have hi := i.isLt
  by_cases hz:i.val=0
  · have hl : i.val+1≠n := by omega
    rw [if_pos hz,if_neg hl] at he
    omega
  · by_cases hl:i.val+1=n
    · rw [if_neg hz,if_pos hl] at he; omega
    · rw [if_neg hz,if_neg hl] at he; omega

/-- A single actual exterior component, indexed as an even chordless cycle.
   T is its genuine finite carrier; every actual adjacency is preserved. -/
theorem exterior_even_rim (G : SimpleGraph V) (U : Finset V) (x : V)
    (hx : x∈exterior U)
    (hdeg : ∀ v∈exterior U,(neighborsIn G U v).card=1 ∧
      (neighborsIn G (exterior U) v).card=2)
    (hfiber : ∀ u∈U,G.IsClique (neighborsIn G (exterior U) u : Set V) ∧
      ((neighborsIn G (exterior U) u).card=0 ∨
       (neighborsIn G (exterior U) u).card=2)) :
    ∃ (n : ℕ) (hn : 0<n) (e : Fin n ↪ V) (T : Finset V),
      3≤n ∧ n%2=0 ∧ T=Finset.univ.image e ∧ x∈T ∧ T⊆exterior U ∧
      (∀ i j,G.Adj (e i) (e j) ↔ j=predCyclic hn i ∨ j=succCyclic hn i) := by
  let H := exteriorGraph G U
  have hcycles : H.IsCycles := exteriorGraph_isCycles G U hdeg
  have hnbr : (H.neighborSet x).Nonempty := by
    obtain ⟨w,hw⟩ := Finset.card_pos.mp
      (show 0<(neighborsIn G (exterior U) x).card by rw [(hdeg x hx).2]; decide)
    have h := Finset.mem_filter.mp hw
    exact ⟨w,show H.Adj x w from ⟨hx,h.1,h.2⟩⟩
  obtain ⟨p,hp,hpverts⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c:=H.connectedComponentMk x) (show x∈(H.connectedComponentMk x).supp from rfl) hnbr
  have h3 : 3≤p.length := hp.three_le_length
  have hn : 0<p.length := by omega
  let e : Fin p.length ↪ V :=
    ⟨fun i=>p.getVert i.val,by
      intro i j h
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      exact hp.getVert_injOn' (by change i.val≤p.length-1; omega)
        (by change j.val≤p.length-1; omega) h⟩
  let T : Finset V := Finset.univ.image e
  have hsupp : ∀ v,v∈T ↔ v∈p.support := by
    intro v
    constructor
    · intro hv
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp hv
      exact SimpleGraph.Walk.mem_support_iff_exists_getVert.mpr
        ⟨i.val,he,i.isLt.le⟩
    · intro hv
      obtain ⟨i,he,hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hv
      by_cases hlt:i<p.length
      · exact Finset.mem_image.mpr ⟨⟨i,hlt⟩,Finset.mem_univ _,he⟩
      · have hEq : i=p.length := by omega
        have hroot : v=x := by
          rw [hEq,p.getVert_length] at he
          exact he.symm
        exact Finset.mem_image.mpr ⟨⟨0,hn⟩,Finset.mem_univ _,by
          change p.getVert 0=v
          rw [p.getVert_zero,hroot]⟩
  have hTB : T⊆exterior U := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    have he := (p.toSubgraph_adj_getVert i.isLt).adj_sub
    exact he.1
  have hclosed : ∀ v∈T,∀ w∈exterior U,G.Adj v w→w∈T := by
    intro v hv w hw hAdj
    have hHi : H.Adj v w := ⟨hTB hv,hw,hAdj⟩
    have hvp := p.mem_verts_toSubgraph.mpr ((hsupp v).mp hv)
    have hsub := (hp.adj_toSubgraph_iff_of_isCycles hcycles hvp w).mpr hHi
    exact (hsupp w).mpr (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hsub.symm))
  obtain ⟨q,hq⟩ := exterior_closed_even G U T hTB hclosed hdeg hfiber
  have hcard : T.card=p.length := by
    simp [T,Finset.card_image_of_injective _ e.injective]
  have hEven : p.length%2=0 := by rw [←hcard,hq]; omega
  have hsucc : ∀ i : Fin p.length,H.Adj (e i) (e (succCyclic hn i)) := by
    intro i
    have he := (p.toSubgraph_adj_getVert i.isLt).adj_sub
    have hh : e (succCyclic hn i)=p.getVert (i.val+1) := by
      change p.getVert (if i.val+1=p.length then 0 else i.val+1)=_
      by_cases hi:i.val+1=p.length
      · simp [hi,p.getVert_zero,p.getVert_length]
      · simp [hi]
    exact hh.symm ▸ he
  have hpred : ∀ i : Fin p.length,H.Adj (e i) (e (predCyclic hn i)) := by
    intro i
    have h := hsucc (predCyclic hn i)
    rw [succ_predCyclic] at h
    exact h.symm
  have hmem : ∀ i : Fin p.length,e i∈T :=
    fun i=>Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨p.length,hn,e,T,h3,hEven,rfl,(hsupp x).mpr p.start_mem_support,hTB,?_⟩
  intro i j
  have hiB := hTB (hmem i)
  have hjB := hTB (hmem j)
  let N := H.neighborFinset (e i)
  let A : Finset V := {e (predCyclic hn i),e (succCyclic hn i)}
  have hA : A⊆N := by
    intro w hw
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact (H.mem_neighborFinset _ _).mpr (hpred i)
    · exact (H.mem_neighborFinset _ _).mpr (hsucc i)
  have hAc : A.card=2 := by
    have hne : e (predCyclic hn i)≠e (succCyclic hn i) :=
      fun he=>predCyclic_ne_succ hn h3 i (e.injective he)
    simp [A,hne]
  have hNc : N.card=2 := by
    change ((exteriorGraph G U).neighborFinset (e i)).card=2
    rw [exteriorGraph_neighbors G U _ hiB,(hdeg _ hiB).2]
  have heq : A=N := Finset.eq_of_subset_of_card_le hA (by rw [hAc,hNc])
  constructor
  · intro hj
    have hH : H.Adj (e i) (e j) := ⟨hiB,hjB,hj⟩
    have hh : e j∈A := heq.symm ▸ (H.mem_neighborFinset _ _).mpr hH
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with h|h
    · exact Or.inl (e.injective h)
    · exact Or.inr (e.injective h)
  · rintro (rfl|rfl)
    · exact (hpred i).2.2
    · exact (hsucc i).2.2

#print axioms exteriorGraph_isCycles
#print axioms exterior_even_rim
end P074
