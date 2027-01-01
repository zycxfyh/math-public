/- OPL295 Stage3: exact endpoint lists of all increasing pairs.
   Multiplicities are intentional: each increasing pair contributes one
   left and one right endpoint. Values uniquely identify positions for
   permutations (the subsequent run bound assumes Nodup). -/
import OPL295RunCount
import OPL295Marker

open scoped List
namespace OPL295

def leftEndpoints : List Nat → List Nat
  | [] => []
  | x :: xs =>
    List.replicate (xs.filter (fun y => decide (x < y))).length x ++
      leftEndpoints xs

def rightEndpoints : List Nat → List Nat
  | [] => []
  | x :: xs => xs.filter (fun y => decide (x < y)) ++ rightEndpoints xs

def allEndpoints (l : List Nat) : List Nat :=
  leftEndpoints l ++ rightEndpoints l

def mark (l : List Nat) (x : Nat) : Bool := decide (x ∈ allEndpoints l)

def markWord (l : List Nat) : List Bool := l.map (mark l)

theorem left_endpoint_length (l : List Nat) :
    (leftEndpoints l).length = noninv l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [leftEndpoints,noninv,ih]

theorem right_endpoint_length (l : List Nat) :
    (rightEndpoints l).length = noninv l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [rightEndpoints,noninv,ih]

theorem endpoint_length (l : List Nat) :
    (allEndpoints l).length = 2 * noninv l := by
  rw [allEndpoints,List.length_append,left_endpoint_length,right_endpoint_length]
  omega

theorem left_endpoints_subset (l : List Nat) :
    leftEndpoints l ⊆ l := by
  induction l with
  | nil => simp [leftEndpoints]
  | cons x xs ih =>
    intro a ha
    change a ∈ List.replicate (xs.filter (fun y => decide (x < y))).length x ++
      leftEndpoints xs at ha
    rcases List.mem_append.mp ha with hl | hr
    · exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp hl).2)
    · exact List.mem_cons.mpr (Or.inr (ih hr))

theorem left_endpoint_append_of_not_mem (p q : List Nat) (x : Nat)
    (hx : x ∉ p) :
    x ∈ leftEndpoints (p ++ q) ↔ x ∈ leftEndpoints q := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    have hxa : x ≠ a := by intro h; exact hx (List.mem_cons.mpr (Or.inl h))
    have hxt : x ∉ as := by intro h; exact hx (List.mem_cons.mpr (Or.inr h))
    simp only [List.cons_append,leftEndpoints,List.mem_append,List.mem_replicate]
    rw [ih hxt]
    simp [hxa]

/-- Both endpoints of a literal increasing two-element subsequence
    occur in the corresponding endpoint lists. -/
theorem inc_pair_endpoints (l : List Nat) (a b : Nat)
    (hab : a < b) (hp : [a,b] <+ l) :
    a ∈ leftEndpoints l ∧ b ∈ rightEndpoints l := by
  induction l with
  | nil => have hh := hp.length_le; simp at hh
  | cons x xs ih =>
    rcases List.sublist_cons_iff.mp hp with h | ⟨t,he,ht⟩
    · have hh := ih h
      exact ⟨List.mem_append.mpr (Or.inr hh.1),
        List.mem_append.mpr (Or.inr hh.2)⟩
    · have he' := List.cons.inj he
      have htb : [b] <+ xs := he'.2.symm ▸ ht
      have hb := List.singleton_sublist.mp htb
      have ha : a=x := he'.1
      subst x
      have hf : b ∈ xs.filter (fun y => decide (a < y)) :=
        List.mem_filter.mpr ⟨hb,by simpa using hab⟩
      have hh := List.length_pos_of_mem hf
      refine ⟨List.mem_append.mpr (Or.inl ?_),
        List.mem_append.mpr (Or.inl hf)⟩
      exact List.mem_replicate.mpr ⟨by omega,rfl⟩

theorem inc_pair_marked (l : List Nat) (a b : Nat)
    (hab : a < b) (hp : [a,b] <+ l) :
    mark l a = true ∧ mark l b = true := by
  have h := inc_pair_endpoints l a b hab hp
  simp [mark,allEndpoints,h.1,h.2]

theorem marks_count_le (l : List Nat) (hn : l.Nodup) :
    ((markWord l).filter id).length ≤ 2 * noninv l := by
  have hnd : (l.filter (mark l)).Nodup :=
    List.Nodup.sublist List.filter_sublist hn
  have hsub : l.filter (mark l) ⊆ allEndpoints l := by
    intro a ha
    have hh := (List.mem_filter.mp ha).2
    simpa [mark] using hh
  have hh := hnd.length_le_of_subset hsub
  rw [endpoint_length] at hh
  simpa [markWord,List.filter_map,Function.comp_def] using hh

theorem bool_mass_split (l : List Bool) :
    (l.filter id).length + falseMass l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [falseMass] at ih ⊢ <;> omega

theorem marked_word_mass (l : List Nat) (hn : l.Nodup) :
    l.length ≤ 2 * noninv l + falseMass (markWord l) := by
  have hb := marks_count_le l hn
  have hh := bool_mass_split (markWord l)
  have hh' : (markWord l).length = l.length := by simp [markWord]
  omega

end OPL295
