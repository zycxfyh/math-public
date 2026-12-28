import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation

namespace LovaszMin.BipartiteReach
open Relation

/-- A matching after deleting s, compressed against a reference matching
deleting r, supplies an injection on the two complements. Each image is
either the old partner (a fixed point) or a nonmatching directed arc.
A finite reachable subset cannot map injectively into itself minus r. -/
theorem reach_of_complement_injection {A : Type*} [Finite A]
    (D : A → A → Prop) (r s : A)
    (f : {u : A // u ≠ s} → {v : A // v ≠ r})
    (hf : Function.Injective f)
    (hstep : ∀ u, (f u).val = u.val ∨ D u.val (f u).val) :
    ReflTransGen D r s := by
  classical
  by_contra hn
  let R := {u : A // ReflTransGen D r u}
  have hne (u : R) : u.val ≠ s := by
    intro h
    exact hn (h ▸ u.property)
  let dom (u : R) : {v : A // v ≠ s} := ⟨u.val, hne u⟩
  have hclosed (u : R) : ReflTransGen D r (f (dom u)).val := by
    rcases hstep (dom u) with e | e
    · change (f (dom u)).val = u.val at e
      rw [e]
      exact u.property
    · exact u.property.tail e
  let g (u : R) : R := ⟨(f (dom u)).val, hclosed u⟩
  have hg : Function.Injective g := by
    intro a b hab
    have h : f (dom a) = f (dom b) :=
      Subtype.ext (congrArg (fun z : R => z.val) hab)
    exact Subtype.ext (congrArg (fun z : {v : A // v ≠ s} => z.val) (hf h))
  let : Finite R := Finite.of_injective (fun z : R => z.val) Subtype.val_injective
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hg
    (⟨r, ReflTransGen.refl⟩ : R)
  exact (f (dom x)).property (congrArg (fun z : R => z.val) hx)

/-- A length refinement of the native ReflTransGen relation, for choosing
a shortest-path predecessor. It is an auxiliary proof witness, not a new
graph or matching library. -/
inductive Len {A : Type*} (D : A → A → Prop) (r : A) : Nat → A → Prop
  | nil : Len D r 0 r
  | snoc {n : Nat} {u v : A} : Len D r n u → D u v → Len D r (n+1) v

theorem exists_len {A : Type*} {D : A → A → Prop} {r v : A}
    (h : ReflTransGen D r v) : ∃ n, Len D r n v := by
  induction h with
  | refl => exact ⟨0, Len.nil⟩
  | tail _ he ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, hn.snoc he⟩

theorem len_reach {A : Type*} {D : A → A → Prop} {r v : A} {n : Nat}
    (h : Len D r n v) : ReflTransGen D r v := by
  induction h with
  | nil => exact .refl
  | snoc _ he ih => exact ih.tail he

noncomputable def rank {A : Type*} (D : A → A → Prop) (r v : A) : Nat := by
  classical
  exact if h : ReflTransGen D r v then Nat.find (exists_len h) else 0

theorem rank_spec {A : Type*} {D : A → A → Prop} {r v : A}
    (hv : ReflTransGen D r v) : Len D r (rank D r v) v := by
  classical
  simp only [rank, dite_eq_left hv]
  exact Nat.find_spec (exists_len hv)

theorem rank_le {A : Type*} {D : A → A → Prop} {r v : A} {n : Nat}
    (h : Len D r n v) : rank D r v ≤ n := by
  classical
  have hv := len_reach h
  simp only [rank, dite_eq_left hv]
  exact Nat.find_min' (exists_len hv) h

theorem predecessor_exists {A : Type*} {D : A → A → Prop} {r v : A}
    (hv : ReflTransGen D r v) (hne : v ≠ r) :
    ∃ u, D u v ∧ ReflTransGen D r u ∧ rank D r u < rank D r v := by
  have h := rank_spec hv
  generalize e : rank D r v = n at h
  cases h with
  | nil => exact False.elim (hne rfl)
  | @snoc j u v hprev hend =>
    exact ⟨u, hend, len_reach hprev, Nat.lt_succ_of_le (rank_le hprev)⟩

noncomputable def parent {A : Type*} (D : A → A → Prop) (r v : A)
    (h : ReflTransGen D r v ∧ v ≠ r) : A :=
  Classical.choose (predecessor_exists h.1 h.2)

theorem parent_spec {A : Type*} {D : A → A → Prop} {r v : A}
    (h : ReflTransGen D r v ∧ v ≠ r) :
    D (parent D r v h) v ∧ ReflTransGen D r (parent D r v h) ∧
      rank D r (parent D r v h) < rank D r v :=
  Classical.choose_spec (predecessor_exists h.1 h.2)

/-- Parent arcs in a shortest path arborescence, as a native relation. -/
def TreeArc {A : Type*} (D : A → A → Prop) (r u v : A) : Prop :=
  ∃ h : ReflTransGen D r v ∧ v ≠ r, u = parent D r v h

theorem tree_edge {A : Type*} {D : A → A → Prop} {r u v : A}
    (h : TreeArc D r u v) : D u v := by
  obtain ⟨hv, rfl⟩ := h
  exact (parent_spec hv).1

theorem tree_rank_strict {A : Type*} {D : A → A → Prop} {r u v : A}
    (h : TreeArc D r u v) : rank D r u < rank D r v := by
  obtain ⟨hv, rfl⟩ := h
  exact (parent_spec hv).2.2

theorem tree_no_root_in {A : Type*} {D : A → A → Prop} {r u : A} :
    ¬ TreeArc D r u r := by
  rintro ⟨h, _⟩
  exact h.2 rfl

theorem tree_parent_unique {A : Type*} {D : A → A → Prop} {r u w v : A}
    (hu : TreeArc D r u v) (hw : TreeArc D r w v) : u = w := by
  obtain ⟨h, rfl⟩ := hu
  obtain ⟨h', rfl⟩ := hw
  rfl

theorem tree_preserves_reach {A : Type*} (D : A → A → Prop) (r v : A) :
    ReflTransGen D r v ↔ ReflTransGen (TreeArc D r) r v := by
  refine ⟨?_, fun h => ReflTransGen.mono (fun _ _ he => tree_edge he) r v h⟩
  have go : ∀ n (w : A), rank D r w = n → ReflTransGen D r w →
       ReflTransGen (TreeArc D r) r w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w he hw
      by_cases hwr : w = r
      · rw [hwr]
      · let hs : ReflTransGen D r w ∧ w ≠ r := ⟨hw, hwr⟩
        let u := parent D r w hs
        have hspec := parent_spec hs
        have hlt : rank D r u < n := hspec.2.2.trans_eq he
        exact (ih (rank D r u) hlt u rfl hspec.2.1).tail ⟨hs, rfl⟩
  exact go (rank D r v) v rfl

#print axioms reach_of_complement_injection
#print axioms tree_preserves_reach
#print axioms tree_no_root_in
#print axioms tree_parent_unique
#print axioms tree_rank_strict
end LovaszMin.BipartiteReach
