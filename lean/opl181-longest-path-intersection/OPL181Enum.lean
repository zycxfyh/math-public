import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
import Init.Omega
import Init.Data.List.FinRange

namespace OPL181
variable {V : Type*} [DecidableEq V]

/-- All prefixes of paths extending x with a bounded number of further vertices. -/
def enumerate (next : V → List V) : Nat → V → List V → List (List V)
  | 0, x, _ => [[x]]
  | k+1, x, seen =>
    [x] :: ((next x).filter (fun y => decide (y ∉ seen))).flatMap
      (fun y => (enumerate next k y (y::seen)).map (fun p => x::p))

theorem enumerate_complete (next : V → List V) (fuel : Nat) (x : V)
    (r seen : List V) (hnd : (x::r).Nodup)
    (hc : (x::r).IsChain (fun a b => b ∈ next a))
    (ha : ∀ z ∈ r, z ∉ seen) (hlen : r.length ≤ fuel) :
    x::r ∈ enumerate next fuel x seen := by
  induction fuel generalizing x r seen with
  | zero =>
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    subst r
    simp [enumerate]
  | succ k ih =>
    cases r with
    | nil => simp [enumerate]
    | cons y t =>
      have hpair := List.isChain_cons_cons.mp hc
      have htail := (List.nodup_cons.mp hnd).2
      have hy : y ∉ seen := ha y (by simp)
      have ht : ∀ z ∈ t, z ∉ y::seen := by
        intro z hz
        have hzY : z ≠ y := fun h => (List.nodup_cons.mp htail).1 (h ▸ hz)
        have hzS : z ∉ seen := ha z (by simp [hz])
        simp [hzY,hzS]
      have hmem := ih y t (y::seen) htail hpair.2 ht (by simp at hlen; omega)
      rw [enumerate]
      apply List.mem_cons.mpr
      right
      apply List.mem_flatMap.mpr
      exact ⟨y,List.mem_filter.mpr ⟨hpair.1,by simpa using hy⟩,
        List.mem_map.mpr ⟨y::t,hmem,rfl⟩⟩

theorem enumerate_sound (next : V → List V) (fuel : Nat) (x : V)
    (seen : List V) (hx : x ∈ seen) (p : List V)
    (hp : p ∈ enumerate next fuel x seen) :
    ∃ r, p = x::r ∧ p.Nodup ∧ p.IsChain (fun a b => b ∈ next a) ∧
      (∀ z ∈ r, z ∉ seen) ∧ r.length ≤ fuel := by
  induction fuel generalizing x seen p with
  | zero =>
    have h : p = [x] := by simpa [enumerate] using hp
    subst p
    exact ⟨[],rfl,by simp,List.isChain_singleton x,by simp,by simp⟩
  | succ k ih =>
    rw [enumerate,List.mem_cons] at hp
    rcases hp with h|h
    · subst p
      exact ⟨[],rfl,by simp,List.isChain_singleton x,by simp,by simp⟩
    · obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp h
      have hy' := List.mem_filter.mp hy
      have hyS : y ∉ seen := by simpa using hy'.2
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      obtain ⟨r,rfl,hnd,hchain,hr,hlen⟩ := ih y (y::seen) (by simp) q hq
      have hxy : x ≠ y := fun h => hyS (h ▸ hx)
      have hxt : x ∉ r := fun h => hr x h (by simp [hx])
      refine ⟨y::r,rfl,List.nodup_cons.mpr ⟨by simp [hxy,hxt],hnd⟩,
        List.isChain_cons_cons.mpr ⟨hy'.1,hchain⟩,?_,by simp; omega⟩
      intro z hz
      rcases List.mem_cons.mp hz with h|h
      · subst z; exact hyS
      · exact fun hzS => hr z h (by simp [hzS])

abbrev Vertex := Fin 18

theorem length_le_eighteen {p : List Vertex} (hp : p.Nodup) : p.length ≤ 18 := by
  have h := Finset.card_le_card (Finset.subset_univ p.toFinset)
  rw [List.toFinset_card_of_nodup hp,Finset.card_univ,Fintype.card_fin] at h
  exact h

theorem all_prefix_complete (next : Vertex → List Vertex) (x : Vertex)
    (r : List Vertex) (hnd : (x::r).Nodup)
    (hc : (x::r).IsChain (fun a b => b ∈ next a)) :
    x::r ∈ enumerate next 17 x [x] := by
  apply enumerate_complete next 17 x r [x] hnd hc
  · intro z hz hzx
    have hz' : z = x := by simpa using hzx
    exact (List.nodup_cons.mp hnd).1 (hz' ▸ hz)
  · have h := length_le_eighteen hnd
    simp at h
    omega

end OPL181
