import P058BalancedCounts

namespace P058
open scoped BigOperators

variable {V C I : Type*} [Fintype V] [Fintype I]
  [DecidableEq V] [DecidableEq C] [DecidableEq I]
variable (c : V → C) (e : I × Bool ↪ V)

def endpointBlock (i : I) : Finset V := {start e i, finish e i}

theorem mem_endpointBlock (i : I) (v : V) :
    v ∈ endpointBlock e i ↔ ∃ b : Bool, v = e (i,b) := by
  constructor
  · intro h
    have h' : v = start e i ∨ v = finish e i := by simpa [endpointBlock] using h
    rcases h' with h' | h'
    · exact ⟨false,h'⟩
    · exact ⟨true,h'⟩
  · rintro ⟨b,rfl⟩
    cases b <;> simp [endpointBlock,start,finish]

theorem endpointBlock_disjoint (i j : I) (hij : i ≠ j) :
    Disjoint (endpointBlock e i) (endpointBlock e j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  obtain ⟨b,hb⟩ := (mem_endpointBlock e i v).mp hi
  obtain ⟨d,hd⟩ := (mem_endpointBlock e j v).mp hj
  exact hij (congrArg Prod.fst (e.injective (hb.symm.trans hd)))

theorem endpointBlock_card (i : I) : (endpointBlock e i).card = 2 := by
  have hn := start_ne_finish e i
  simp [endpointBlock, hn]

theorem endpointBlock_color_card (i : I) (k : C) :
    colorCard c k (endpointBlock e i) =
      indicator c k (start e i) + indicator c k (finish e i) := by
  have h : start e i ∉ ({finish e i} : Finset V) := by simpa using start_ne_finish e i
  unfold endpointBlock
  rw [colorCard_insert c k _ _ h]
  by_cases he : c (finish e i) = k <;> simp [colorCard, indicator, he, Finset.filter_singleton, Nat.add_comm]

/-- The incidence endpoint count is exactly the cardinality of actual designated vertices. -/
theorem endpointCount_eq_ends_color (k : C) :
    endpointCount c (start e) (finish e) k = colorCard c k (ends e) := by
  let F : I → Finset V := fun i => (endpointBlock e i).filter (fun v => c v = k)
  have he : Finset.univ.biUnion F = (ends e).filter (fun v => c v = k) := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨b,hb⟩ := (mem_endpointBlock e i v).mp (Finset.mem_filter.mp hi).1
      exact Finset.mem_filter.mpr
        ⟨hb.symm ▸ endpoint_mem e i b, (Finset.mem_filter.mp hi).2⟩
    · intro hv
      obtain ⟨⟨i,b⟩, -, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv).1
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨(mem_endpointBlock e i v).mpr ⟨b,he.symm⟩,
          (Finset.mem_filter.mp hv).2⟩⟩
  have hd : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro v hv hw
    exact Finset.disjoint_left.mp (endpointBlock_disjoint e i j hij)
      (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1
  have hc := Finset.card_biUnion hd
  rw [he] at hc
  have hsum : (∑ i, (F i).card) = endpointCount c (start e) (finish e) k := by
    unfold endpointCount
    apply Finset.sum_congr rfl
    intro i hi
    exact endpointBlock_color_card c e i k
  exact (hc.trans hsum).symm

/-- Each monochromatic demand consumes two distinct endpoints of that color,
    stronger than the one-endpoint injection used in the many-part cutoff. -/
theorem twice_demand_color_le_ends (k : C) :
    2*(Finset.univ.filter (fun i : Demand c e => demandColor c e i = k)).card ≤
      colorCard c k (ends e) := by
  let D := Finset.univ.filter (fun i : Demand c e => demandColor c e i = k)
  let F : Demand c e → Finset V := fun i => endpointBlock e i.1
  have hs : D.biUnion F ⊆ (ends e).filter (fun v => c v = k) := by
    intro v hv
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hv
    have hk : c (start e i.1) = k := (Finset.mem_filter.mp hi).2
    have hkt : c (finish e i.1) = k := i.2.symm.trans hk
    obtain ⟨b,he⟩ := (mem_endpointBlock e i.1 v).mp hm
    refine Finset.mem_filter.mpr ⟨he.symm ▸ endpoint_mem e i.1 b, ?_⟩
    rw [he]
    cases b
    · exact hk
    · exact hkt
  have hd : (↑D : Set (Demand c e)).PairwiseDisjoint F := by
    intro i hi j hj hij
    exact endpointBlock_disjoint e i.1 j.1 (fun h => hij (Subtype.ext h))
  have h := Finset.card_le_card hs
  rw [Finset.card_biUnion hd] at h
  have hc : (∑ i ∈ D, (F i).card) = 2*D.card := by
    have he : ∀ i : Demand c e, (F i).card = 2 := fun i => endpointBlock_card e i.1
    simp [he, Nat.mul_comm]
  rw [hc] at h
  exact h

/-- Two-color actual equal parts. -/
theorem bipartite_colorCard (m : ℕ) (k : Bool) :
    colorCard (Prod.fst : Bool × Fin m → Bool) k
      (Finset.univ : Finset (Bool × Fin m)) = m := by
  let f : Fin m → Bool × Fin m := fun j => (k,j)
  have hf : Function.Injective f := fun i j h => congrArg Prod.snd h
  have he : (Finset.univ : Finset (Bool × Fin m)).filter
      (fun v => v.1 = k) = Finset.univ.image f := by
    ext v
    rcases v with ⟨a,b⟩
    constructor
    · intro hv
      have ha := (Finset.mem_filter.mp hv).2
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, Prod.ext ha.symm rfl⟩
    · intro hv
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Prod.fst hj).symm⟩
  unfold colorCard
  rw [he, Finset.card_image_of_injective _ hf]
  simp

def BalancedEnds {m p : ℕ} (e : Fin p × Bool ↪ Bool × Fin m) : Prop :=
  ∀ k : Bool, colorCard Prod.fst k (ends e) = p

/-- The paper's balanced-endpoint notion (NOT pairwise cross-side admissibility). -/
theorem bipartite_balanced_sufficient (m p : ℕ) (hpos : 0 < p) (hcut : 3*p ≤ 2*m+1)
    (e : Fin p × Bool ↪ Bool × Fin m) (hb : BalancedEnds e) :
    Cover Prod.fst e := by
  classical
  letI : Nonempty (Fin p) := ⟨⟨0,hpos⟩⟩
  let c : Bool × Fin m → Bool := Prod.fst
  let q (k : Bool) :=
    (Finset.univ.filter (fun i : Demand c e => demandColor c e i = k)).card
  have hpm : p+p/2 ≤ m := (bipartite_floor_cutoff m p).mpr hcut
  have hq : ∀ k, q k ≤ p/2 := by
    intro k
    have h := twice_demand_color_le_ends c e k
    change 2*q k ≤ colorCard c k (ends e) at h
    rw [hb k] at h
    omega
  have htot : q false + q true = Fintype.card (Demand c e) := by
    have h := color_complement_card (demandColor c e)
      (Finset.univ : Finset (Demand c e)) false
    have he : (Finset.univ : Finset (Demand c e)).filter
        (fun i => demandColor c e i ≠ false) =
      Finset.univ.filter (fun i => demandColor c e i = true) := by
      ext i
      cases h : demandColor c e i <;> simp [h]
    rw [he, Finset.card_univ] at h
    exact h
  have hu : (unused e).card = 2*m - 2*p := by
    simpa using unused_card e
  apply sufficient c e
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hq false
    have h1 := hq true
    omega
  · intro k
    change q k ≤ _
    have hq0 := hq k
    have hpart := color_partition c e k
    have hclass := bipartite_colorCard m k
    rw [hb k,hclass] at hpart
    have hcomp := color_complement_card c (unused e) k
    omega
  · intro k
    rw [endpointCount_eq_ends_color c e k, hb k, bipartite_colorCard m k]
    simp

end P058
