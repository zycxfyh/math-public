import LovaszFourWitness
namespace LovaszMin

/-- A selected matching for each test covers the edge set, and each
neighbor of a is an actual partner in some selected matching. -/
theorem matched_partner_coverT {n t : Nat} {g : Graph n} {ds : Fin t → Option (Fin n)}
    (hmin : MinimalT g ds) (ms : Fin t → Fin n → Fin n)
    (hm : ∀ i, Matching g (ds i) (ms i)) (a b : Fin n) (he : g.adj a b=true) :
    ∃ i, ms i a=b := by
  obtain ⟨i,hi⟩ := chosen_matchings_coverT hmin ms hm a b he
  refine ⟨i,?_⟩
  rcases hi with hi | hi
  · exact hi
  · have hd : ds i ≠ some b := by
      intro h
      have hh := (hm i).1 b h
      rw [hi] at hh
      have hloop := g.loopless b
      rw [hh] at he
      rw [hloop] at he
      contradiction
    have hv := ((hm i).2 b hd).2.1
    simpa [hi] using hv

theorem neighbors_le_tests {n t : Nat} {g : Graph n} {ds : Fin t → Option (Fin n)}
    (ha : ∀ i, Perfect g (ds i)) (hmin : MinimalT g ds) (a : Fin n) :
    degree g a ≤ t := by
  classical
  let ms : Fin t → Fin n → Fin n := fun i => Classical.choose (ha i)
  have hm : ∀ i, Matching g (ds i) (ms i) := fun i => Classical.choose_spec (ha i)
  rw [degree,List.countP_eq_length_filter]
  have hs : (List.finRange n).filter (g.adj a) ⊆
      (List.finRange t).map (fun i => ms i a) := by
    intro b hb
    obtain ⟨i,hi⟩ := matched_partner_coverT hmin ms hm a b (List.mem_filter.mp hb).2
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,hi⟩
  have hn : ((List.finRange n).filter (g.adj a)).Nodup := (finRange_nodup n).filter _
  simpa using List.Nodup.length_le_of_subset hn hs

/-- A named deleted vertex never has an edge from its own deletion
matching, hence at most t−1 neighbors. This is a sound pruning
constraint for finite SAT encodings with any t. -/
theorem deleted_degree_le_tests_pred {n t : Nat} {g : Graph n} {ds : Fin t → Option (Fin n)}
    (ha : ∀ i, Perfect g (ds i)) (hmin : MinimalT g ds)
    (a : Fin n) (i0 : Fin t) (hd : ds i0 = some a) : degree g a ≤ t-1 := by
  classical
  let ms : Fin t → Fin n → Fin n := fun i => Classical.choose (ha i)
  have hm : ∀ i, Matching g (ds i) (ms i) := fun i => Classical.choose_spec (ha i)
  rw [degree,List.countP_eq_length_filter]
  have hs : (List.finRange n).filter (g.adj a) ⊆
      ((List.finRange t).erase i0).map (fun i => ms i a) := by
    intro b hb
    have he := (List.mem_filter.mp hb).2
    obtain ⟨i,hi⟩ := matched_partner_coverT hmin ms hm a b he
    have hne : i ≠ i0 := by
      intro hh
      subst i
      have hh' := (hm i0).1 a hd
      rw [hh'] at hi
      rw [← hi,g.loopless] at he
      contradiction
    have hmem : i ∈ (List.finRange t).erase i0 :=
      (List.Nodup.mem_erase_iff (finRange_nodup t)).mpr ⟨hne,List.mem_finRange i⟩
    exact List.mem_map.mpr ⟨i,hmem,hi⟩
  have hn : ((List.finRange n).filter (g.adj a)).Nodup := (finRange_nodup n).filter _
  have h := List.Nodup.length_le_of_subset hn hs
  simpa [List.length_erase_of_mem (List.mem_finRange i0)] using h

/-- Completeness uses existing pairings rather than a new SAT
encoding. Every returned partition consumes exactly two labels
per step (even if its input list were not Nodup). -/
theorem pairings_even_length {n : Nat} (l : List (Fin n)) (q : List (Fin n × Fin n))
    (h : q ∈ pairings l) : l.length % 2 = 0 := by
  cases hl : l with
  | nil => rfl
  | cons a t =>
    have hh : q ∈ pairings (a::t) := hl ▸ h
    rw [pairings] at hh
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hh
    obtain ⟨p,hp,_⟩ := List.mem_map.mp hb
    have hrec := pairings_even_length (t.erase b.val) p hp
    have hlen := List.length_erase_of_mem b.property
    have hpos : 0 < t.length := List.length_pos_of_mem b.property
    simp [hl,List.length_cons]
    omega
termination_by l.length
decreasing_by
  have hlen := List.length_erase_of_mem b.property
  simp [hl]
  omega

theorem matching_parity {n} {g : Graph n} {d m} (hm : Matching g d m) :
    (remaining d).length % 2 = 0 := by
  have h := allMatchingMaps_complete hm
  unfold allMatchingMaps at h
  obtain ⟨q,hq,_⟩ := List.mem_map.mp h
  exact pairings_even_length (remaining d) q hq

theorem matching_none_even {n} {g : Graph n} (hp : Perfect g none) : n % 2 = 0 := by
  obtain ⟨m,hm⟩ := hp
  simpa [remaining] using matching_parity hm

theorem matching_singleton_odd {n} {g : Graph n} (a : Fin n)
    (hp : Perfect g (some a)) : n % 2 = 1 := by
  obtain ⟨m,hm⟩ := hp
  have h := matching_parity hm
  change ((List.finRange n).erase a).length % 2 = 0 at h
  rw [List.length_erase_of_mem (List.mem_finRange a),List.length_finRange] at h
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  omega

/-- Feasibility rules out any mixture of singleton and empty tests. -/
theorem tests_homogeneous {n t : Nat} {g : Graph n} {ds : Fin t → Option (Fin n)}
    (ha : ∀ i, Perfect g (ds i)) (i j : Fin t)
    (hi : ds i=none) : ds j=none := by
  have h0 : Perfect g none := hi ▸ ha i
  have he := matching_none_even h0
  cases hj : ds j with
  | none => rfl
  | some v =>
    have h1 : Perfect g (some v) := hj ▸ ha j
    have ho := matching_singleton_odd v h1
    omega

#print axioms matched_partner_coverT
#print axioms neighbors_le_tests
#print axioms deleted_degree_le_tests_pred
#print axioms pairings_even_length
#print axioms tests_homogeneous
end LovaszMin
