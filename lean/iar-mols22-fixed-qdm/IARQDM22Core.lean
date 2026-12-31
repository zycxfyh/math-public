/- Rosin QDM(21,6;1,1;1) fixed-seed extension obstruction.
   All arithmetic in the original cyclic group Z/21. A new column is
   represented by its unique hole x and arbitrary values g off x; g x is
   ignored. The old holes are exactly rows 0,...,5. This represents the
   literal common-finite difference permutation, not arbitrary OA/MOLS extension.
   UNCOMPILED candidate; no external oracle. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace IARQDM22
open scoped BigOperators

abbrev Row := Fin 23
abbrev Col := Fin 6
abbrev C := ZMod 21
abbrev Seed := Row → Col → C

def hole (j : Col) : Row := ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩

theorem hole_injective : Function.Injective hole := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun r : Row => r.val) h

def shared (x y : Row) : Finset Row :=
  (Finset.univ.erase x).erase y

theorem mem_shared {x y r : Row} :
    r ∈ shared x y ↔ r ≠ x ∧ r ≠ y := by
  simp [shared, and_comm]

-- Exactly once for every residue in the common-finite rows.
def PairGood (x y : Row) (f g : Row → C) : Prop :=
  (∀ r ∈ shared x y, ∀ s ∈ shared x y, f r - g r = f s - g s → r = s) ∧
  (∀ a : C, ∃ r ∈ shared x y, f r - g r = a)

def ValidColumn (q : Seed) (x : Row) (g : Row → C) : Prop :=
  (∀ j : Col, x ≠ hole j) ∧ ∀ j : Col, PairGood x (hole j) g (fun r => q r j)

theorem residue_sum_zero : (∑ a : C, a) = 0 := by decide +kernel

theorem pair_sum_zero {x y : Row} {f g : Row → C}
    (h : PairGood x y f g) :
    (∑ r ∈ shared x y, (f r - g r)) = 0 := by
  calc
    (∑ r ∈ shared x y, (f r - g r)) = ∑ a : C, a := by
      refine Finset.sum_bij (fun r _ => f r - g r)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · exact fun r hr s hs he => h.1 r hr s hs he
      · intro a _
        obtain ⟨r, hr, he⟩ := h.2 a
        exact ⟨r, hr, he⟩
    _ = 0 := residue_sum_zero

theorem sum_shared_add (x y : Row) (h : x ≠ y) (f : Row → C) :
    (∑ r ∈ shared x y, f r) + f y + f x = ∑ r : Row, f r := by
  have hy : y ∈ (Finset.univ : Finset Row).erase x := by
    simp [Ne.symm h]
  unfold shared
  rw [Finset.sum_erase_add _ _ hy, Finset.sum_erase_add _ _ (Finset.mem_univ x)]

-- Subtracting this common translation makes the relevant finite total zero
-- without ever using the ignored value g x as a finite entry.
def offset (x : Row) (g : Row → C) : C := (∑ r : Row, g r) - g x
def shifted (x : Row) (g : Row → C) (r : Row) : C := g r - offset x g
def forced (q : Seed) (x : Row) (j : Col) : C := q x j - 17

theorem shifted_forced (q : Seed) (x : Row) (g : Row → C)
    (h : ValidColumn q x g)
    (hs : ∀ j : Col, (∑ r : Row, q r j) = 17)
    (hz : ∀ j : Col, q (hole j) j = 0) (j : Col) :
    shifted x g (hole j) = forced q x j := by
  have hd := pair_sum_zero (h.2 j)
  rw [Finset.sum_sub_distrib] at hd
  have he := sub_eq_zero.mp hd
  have ha := sum_shared_add x (hole j) (h.1 j) g
  have hb := sum_shared_add x (hole j) (h.1 j) (fun r => q r j)
  rw [hz j, add_zero, hs j] at hb
  calc
    shifted x g (hole j) = -(∑ r ∈ shared x (hole j), g r) := by
      rw [shifted, offset, ← ha]
      ring
    _ = -(∑ r ∈ shared x (hole j), q r j) := by rw [he]
    _ = forced q x j := by
      rw [forced, ← hb]
      ring

theorem shifted_collision (q : Seed) (x : Row) (g : Row → C) (i : Col)
    {r s : Row}
    (he : shifted x g r - q r i = shifted x g s - q s i) :
    g r - q r i = g s - q s i := by
  have hm : (g r - q r i) - offset x g = (g s - q s i) - offset x g := by
    calc
      (g r - q r i) - offset x g = shifted x g r - q r i := by
        unfold shifted
        ring
      _ = shifted x g s - q s i := he
      _ = (g s - q s i) - offset x g := by
        unfold shifted
        ring
  have hm' := congrArg (fun z : C => z + offset x g) hm
  calc
    g r - q r i = ((g r - q r i) - offset x g) + offset x g := by ring
    _ = ((g s - q s i) - offset x g) + offset x g := hm'
    _ = g s - q s i := by ring

def RowValid (x r : Row) : Prop := r ≠ x ∧ ∀ j : Col, r ≠ hole j
instance (x r : Row) : Decidable (RowValid x r) := by unfold RowValid; infer_instance

def fits (q : Seed) (x r : Row) (a : C) : Prop :=
  ∀ i j : Col, i ≠ j → a - q r i ≠ forced q x j - q (hole j) i
instance (q : Seed) (x r : Row) (a : C) : Decidable (fits q x r a) := by
  unfold fits
  infer_instance

def compatible (q : Seed) (u v : Row × C) : Prop :=
  ∀ i : Col, u.2 - q u.1 i ≠ v.2 - q v.1 i
instance (q : Seed) : DecidableRel (compatible q) := fun _ _ => by
  unfold compatible
  infer_instance

theorem shifted_fits (q : Seed) (x : Row) (g : Row → C)
    (h : ValidColumn q x g)
    (hs : ∀ j : Col, (∑ r : Row, q r j) = 17)
    (hz : ∀ j : Col, q (hole j) j = 0) {r : Row} (hr : RowValid x r) :
    fits q x r (shifted x g r) := by
  intro i j hij he
  rw [← shifted_forced q x g h hs hz j] at he
  have hri : r ∈ shared x (hole i) := mem_shared.mpr ⟨hr.1, hr.2 i⟩
  have hji : hole j ∈ shared x (hole i) := mem_shared.mpr
    ⟨Ne.symm (h.1 j), fun heq => hij (hole_injective heq).symm⟩
  exact hr.2 j ((h.2 i).1 r hri (hole j) hji (shifted_collision q x g i he))

theorem shifted_compatible (q : Seed) (x : Row) (g : Row → C)
    (h : ValidColumn q x g) {r s : Row} (hr : RowValid x r) (ht : RowValid x s)
    (hne : r ≠ s) : compatible q (r, shifted x g r) (s, shifted x g s) := by
  intro i he
  exact hne ((h.2 i).1 r (mem_shared.mpr ⟨hr.1,hr.2 i⟩)
    s (mem_shared.mpr ⟨ht.1,ht.2 i⟩) (shifted_collision q x g i he))

-- The domain and the Cartesian product are reconstructed by the kernel,
-- not consumed as externally asserted lists or UNSAT certificates.
def domain (q : Seed) (x r : Row) : List C :=
  ((List.range 21).map (fun a : Nat => (a : C))).filter (fun a => decide (fits q x r a))

theorem mem_domain {q : Seed} {x r : Row} {a : C} (h : fits q x r a) :
    a ∈ domain q x r := by
  apply List.mem_filter.mpr
  refine ⟨?_, by simp [h]⟩
  exact List.mem_map.mpr ⟨a.val, List.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩

def tuples (q : Seed) (x : Row) : List Row → List (List (Row × C))
  | [] => [[]]
  | r :: rs => (domain q x r).flatMap (fun a =>
      (tuples q x rs).map (fun t => (r,a) :: t))

def survivors (q : Seed) (x : Row) (rs : List Row) : List (List (Row × C)) :=
  (tuples q x rs).filter (fun t => decide (t.Pairwise (compatible q)))

theorem map_mem_tuples (q : Seed) (x : Row) (f : Row → C) (rs : List Row)
    (hd : ∀ r ∈ rs, f r ∈ domain q x r) :
    rs.map (fun r => (r,f r)) ∈ tuples q x rs := by
  induction rs with
  | nil => simp [tuples]
  | cons r rs ih =>
    simp only [tuples, List.map_cons]
    apply List.mem_flatMap.mpr
    refine ⟨f r, hd r (by simp), ?_⟩
    apply List.mem_map.mpr
    refine ⟨rs.map (fun s => (s,f s)), ih (fun s hs => hd s (by simp [hs])), rfl⟩

theorem no_column_of_blocker (q : Seed) (x : Row) (rs : List Row)
    (hs : ∀ j : Col, (∑ r : Row, q r j) = 17)
    (hz : ∀ j : Col, q (hole j) j = 0)
    (hr : ∀ r ∈ rs, RowValid x r) (hn : rs.Nodup)
    (hb : survivors q x rs = []) (g : Row → C) :
    ¬ ValidColumn q x g := by
  intro h
  have hm := map_mem_tuples q x (shifted x g) rs
    (fun r hm => mem_domain (shifted_fits q x g h hs hz (hr r hm)))
  have hp : (rs.map (fun r => (r,shifted x g r))).Pairwise (compatible q) := by
    apply List.pairwise_map.mpr
    change rs.Pairwise (fun r s => r ≠ s) at hn
    exact hn.imp_of_mem (fun hr' hs' hne =>
      shifted_compatible q x g h (hr _ hr') (hr _ hs') hne)
  have hsurv : rs.map (fun r => (r,shifted x g r)) ∈ survivors q x rs := by
    exact List.mem_filter.mpr ⟨hm, by simp [hp]⟩
  rw [hb] at hsurv
  exact List.not_mem_nil hsurv
end IARQDM22
