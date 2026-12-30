import P088MinorModel
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

namespace P088
open SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)

/-- At least k distant minor-models. Equivalent to exactly k by choosing
    k members of the finite packing; no distinctness ambiguity. -/
def FarPacking (d k : ℕ) : Prop :=
  ∃ P : Finset (Model G H), k ≤ P.card ∧
    ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Far G d (ModelSupport i.1) (ModelSupport j.1)

/-- The complement of the union of the actual graph balls. -/
def Outside (X : Finset V) (r : ℕ) : Set V :=
  {v | ∀ x ∈ X, r < G.dist x v}

variable [Fintype V] [Fintype W]

/-- The family consists of ALL finite branch-set models of H in G, not a
    caller-supplied list of representative models. -/
theorem tree_minor_hitting (hG : G.IsTree) (hH : H.Connected)
    (d k : ℕ) (hn : ¬ FarPacking G H d k) :
    ∃ X : Finset V, X.card < k ∧
      ∀ i : Model G H, ∃ x ∈ X, ∃ y ∈ ModelSupport i.1, G.dist x y ≤ (d+1)/2 := by
  classical
  letI : Finite (Model G H) :=
    Finite.of_injective (fun i : Model G H => i.1) (fun _ _ h => Subtype.ext h)
  letI : Fintype (Model G H) := Fintype.ofFinite _
  let S : Model G H → Set V := fun i => ModelSupport i.1
  have hS : ∀ i, WalkConnected G (S i) :=
    fun i => model_support_connected G H i.1 i.2 hH
  have hnp : ∀ P : Finset (Model G H), P ⊆ Finset.univ →
      (∀ i ∈ P, ∀ j ∈ P, i ≠ j → Far G d (S i) (S j)) → P.card < k := by
    intro P hP hpair
    by_contra hp
    exact hn ⟨P,Nat.le_of_not_gt hp,hpair⟩
  let r : V := hG.connected.nonempty.some
  obtain ⟨X,hX,hhit⟩ := tree_far_apart hG r S hS Finset.univ d k hnp
  exact ⟨X,hX,fun i => hhit i (Finset.mem_univ i)⟩

/-- Original finite far-apart tree-minor problem, restricted to actual finite
    TREE HOSTS, with center count <k and radius ceil(d/2).
    In fact H may be any connected finite pattern (including a tree).
    No remainder minor is allowed in the native induced deleted-ball graph. -/
theorem tree_host_minor_alternative (hG : G.IsTree) (hH : H.Connected)
    (d k : ℕ) :
    FarPacking G H d k ∨
      ∃ X : Finset V, X.card < k ∧
        ¬ (∃ B : W → Finset ↥(Outside G X ((d+1)/2)),
          IsMinorModel (G.induce (Outside G X ((d+1)/2))) H B) := by
  classical
  by_cases hp : FarPacking G H d k
  · exact Or.inl hp
  · obtain ⟨X,hX,hhit⟩ := tree_minor_hitting G H hG hH d k hp
    refine Or.inr ⟨X,hX,?_⟩
    rintro ⟨B,hB⟩
    let C : W → Finset V := fun i => (B i).image Subtype.val
    have hC : IsMinorModel G H C := lift_model G H _ B hB
    obtain ⟨x,hx,y,hy,hxy⟩ := hhit ⟨C,hC⟩
    obtain ⟨i,hi⟩ := hy
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hi
    have hfar := z.property x hx
    rw [he] at hfar
    omega

end P088
