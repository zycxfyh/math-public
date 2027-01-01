/- OPL295 Stage 2: literal threshold decoder for the actual rank marker.
   The existence and rank-permutation construction of the source split
   are separate obligations. -/
import OPL295Skew
import Init.Data.List.Find
import Init.Data.List.TakeDrop

namespace OPL295

def outgoing : List Nat → List Nat
  | [] => []
  | x :: xs => (xs.filter (fun y => decide (x < y))).length :: outgoing xs

def markerIndex (t : Nat) (l : List Nat) : Nat :=
  (outgoing l).findIdx (fun n => decide (t ≤ n))

theorem outgoing_length (l : List Nat) : (outgoing l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [outgoing,ih]

theorem outgoing_le_noninv (l : List Nat) (k : Nat)
    (hk : k ∈ outgoing l) : k ≤ noninv l := by
  induction l with
  | nil => simp [outgoing] at hk
  | cons x xs ih =>
    change k ∈ (xs.filter (fun y => decide (x < y))).length :: outgoing xs at hk
    change k ≤ (xs.filter (fun y => decide (x < y))).length + noninv xs
    rcases List.mem_cons.mp hk with h | h
    · omega
    · have ht := ih h
      omega

theorem outgoing_shift (l : List Nat) : outgoing (shift l) = outgoing l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change ((shift xs).filter (fun y => decide (x.succ < y))).length :: outgoing (shift xs) =
      (xs.filter (fun y => decide (x < y))).length :: outgoing xs
    rw [noninv_filter_shift,ih]

theorem outgoing_descending_append (l r : List Nat)
    (h : DescendingAcross l r) : outgoing (l ++ r) = outgoing l ++ outgoing r := by
  induction l with
  | nil => simp [outgoing]
  | cons x xs ih =>
    have ht : DescendingAcross xs r := by
      intro a ha b hb
      exact h a (by simp [ha]) b hb
    have hz : r.filter (fun y => decide (x < y)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro y hy
      have hh := h x (by simp) y hy
      have hn : ¬ x < y := by omega
      simp [hn]
    simp only [List.cons_append,outgoing,List.filter_append,hz,List.append_nil,ih ht]

/-- A marker beginning with its minimum has t outgoing pairs when
    its tail length is t. If the original prefix had fewer than t
    noninversions in total, no earlier position can meet the threshold. -/
theorem marker_start (p : List Nat) (a : Nat) (tail s : List Nat)
    (hpM : DescendingAcross (shift p) (a :: tail))
    (hpS : DescendingAcross (shift p) s)
    (hMS : DescendingAcross (a :: tail) s)
    (hmin : ∀ y ∈ tail, a < y)
    (hbudget : noninv p < tail.length) :
    markerIndex tail.length (shift p ++ (a :: tail) ++ s) = p.length := by
  have hwhole : DescendingAcross (shift p ++ (a :: tail)) s := by
    intro x hx y hy
    rcases List.mem_append.mp hx with hx | hx
    · exact hpS x hx y hy
    · exact hMS x hx y hy
  have hprefix :
      (outgoing p).findIdx (fun n => decide (tail.length ≤ n)) = (outgoing p).length := by
    apply List.findIdx_eq_length_of_false
    intro n hn
    have hh := outgoing_le_noninv p n hn
    have hf : ¬ tail.length ≤ n := by omega
    simp [hf]
  have ht : tail.filter (fun y => decide (a < y)) = tail := by
    apply List.filter_eq_self.mpr
    intro y hy
    simpa using hmin y hy
  have hhere :
      (outgoing (a :: tail) ++ outgoing s).findIdx (fun n => decide (tail.length ≤ n)) = 0 := by
    simp [outgoing,ht,List.findIdx_cons]
  unfold markerIndex
  rw [outgoing_descending_append _ _ hwhole,outgoing_descending_append _ _ hpM,
      outgoing_shift,List.append_assoc,List.findIdx_append,hprefix]
  simp [hhere,outgoing_length]

/-- The start, original shifted prefix, marker minimum and suffix are
    determined by the resulting word and the known marker size. -/
theorem recover_marker_parts (p : List Nat) (a : Nat) (tail s : List Nat)
    (hpM : DescendingAcross (shift p) (a :: tail))
    (hpS : DescendingAcross (shift p) s)
    (hMS : DescendingAcross (a :: tail) s)
    (hmin : ∀ y ∈ tail, a < y)
    (hbudget : noninv p < tail.length) :
    let w := shift p ++ (a :: tail) ++ s
    let i := markerIndex tail.length w
    (w.take i).map Nat.pred = p ∧
      (w.drop i).head? = some a ∧
      w.drop (i + tail.length + 1) = s := by
  dsimp only
  rw [marker_start p a tail s hpM hpS hMS hmin hbudget]
  have hlen : (shift p).length = p.length := by simp [shift]
  have hlen' : (shift p ++ (a :: tail)).length = p.length+tail.length+1 := by
    simp [shift] <;> omega
  refine ⟨?_,?_,?_⟩
  · rw [List.append_assoc,List.take_left' hlen]
    simp [shift,List.map_map,Function.comp_def]
  · rw [List.append_assoc,List.drop_left' hlen] <;> rfl
  · exact List.drop_left' hlen'

/-- Two legal supplied replacements of equal marker length with the
    same output reconstruct the same original descending rank block. -/
theorem local_replacement_injective
    (p p' : List Nat) (a a' : Nat) (tail tail' s s' : List Nat)
    (hsize : tail.length = tail'.length)
    (hpM : DescendingAcross (shift p) (a :: tail))
    (hpS : DescendingAcross (shift p) s)
    (hMS : DescendingAcross (a :: tail) s)
    (hmin : ∀ y ∈ tail, a < y)
    (hbudget : noninv p < tail.length)
    (hpM' : DescendingAcross (shift p') (a' :: tail'))
    (hpS' : DescendingAcross (shift p') s')
    (hMS' : DescendingAcross (a' :: tail') s')
    (hmin' : ∀ y ∈ tail', a' < y)
    (hbudget' : noninv p' < tail'.length)
    (hout : shift p ++ (a :: tail) ++ s = shift p' ++ (a' :: tail') ++ s') :
    p ++ (List.range' a tail.length).reverse ++ s =
      p' ++ (List.range' a' tail'.length).reverse ++ s' := by
  have h1 := recover_marker_parts p a tail s hpM hpS hMS hmin hbudget
  have h2 := recover_marker_parts p' a' tail' s' hpM' hpS' hMS' hmin' hbudget'
  dsimp only at h1 h2
  rw [hout,hsize] at h1
  have hP : p = p' := h1.1.symm.trans h2.1
  have hA : a = a' := Option.some.inj (h1.2.1.symm.trans h2.2.1)
  have hS : s = s' := h1.2.2.symm.trans h2.2.2
  rw [hP,hA,hS,hsize]

end OPL295
