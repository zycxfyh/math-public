/- An import-only consumer. State the hypothesis using actual endomorphism
   images and ideal products. Check arbitrary complete irredundant families. -/
import FieldCatalog
set_option autoImplicit false
open scoped Pointwise
namespace P029.FieldAudit
open P029.ArbitraryField
universe u v
variable {K : Type u} [Field K]

abbrev S (K : Type*) [Field K] := TrivSqZeroExt K (Fin 3 → K)

def ImageProperty (M : Type*) [AddCommGroup M] [Module (S K) M] : Prop :=
  ∀ f : M →ₗ[S K] M, ∃ I : Ideal (S K), LinearMap.range f = I • (⊤ : Submodule (S K) M)

theorem exactly_one (M : Type*) [AddCommGroup M] [Module (S K) M]
    [Module.Finite (S K) M] [FaithfulSMul (S K) M] (h : ImageProperty (K:=K) M) :
    ∃! i : Index K, Nonempty (Model i ≃ₗ[S K] M) :=
  classification (K:=K) M h

theorem all_valid (i : Index K) : Module.Finite (S K) (Model i) ∧
    FaithfulSMul (S K) (Model i) ∧ ImageProperty (K:=K) (Model i) := accepted i

/-- The number of classes is intrinsic. The statement makes no reference to
    the indexing type or models chosen in the construction. -/
theorem census [Fintype K] (J : Type v) (N : J → Type u)
    [∀ j, AddCommGroup (N j)] [∀ j, Module (S K) (N j)]
    [∀ j, Module.Finite (S K) (N j)] [∀ j, FaithfulSMul (S K) (N j)]
    (valid : ∀ j, ImageProperty (K:=K) (N j))
    (irredundant : ∀ a b, Nonempty (N a ≃ₗ[S K] N b) → a = b)
    (complete : ∀ (M : Type u) [AddCommGroup M] [Module (S K) M]
      [Module.Finite (S K) M] [FaithfulSMul (S K) M],
      ImageProperty (K:=K) M → ∃ j, Nonempty (N j ≃ₗ[S K] M)) :
    Nat.card J =
      2 + (Fintype.card K ^ 2 + Fintype.card K + 1) *
        (Fintype.card K ^ 3 + Fintype.card K + 1) +
        (if Fintype.card K = 2 then 28 else 0) := by
  have each (j : J) : ∃ i : Index K, Nonempty (Model i ≃ₗ[S K] N j) :=
    (exactly_one (K:=K) _ (valid j)).exists
  choose f hf using each
  have hi : Function.Injective f := by
    intro a b h
    obtain ⟨ea⟩ := hf a
    have hb := hf b
    rw [← h] at hb
    obtain ⟨eb⟩ := hb
    exact irredundant a b ⟨ea.symm.trans eb⟩
  have hs : Function.Surjective f := by
    intro i
    let : Module.Finite (S K) (Model i) := (all_valid i).1
    let : FaithfulSMul (S K) (Model i) := (all_valid i).2.1
    obtain ⟨j,⟨e⟩⟩ := complete (Model i) (all_valid i).2.2
    obtain ⟨ej⟩ := hf j
    exact ⟨j,model_unique (f j) i ⟨ej.trans e⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).trans (total (K:=K))

theorem two [Fintype K] (h : Fintype.card K = 2) : Nat.card (Index K) = 107 := by
  rw [total,h]
  decide

theorem three [Fintype K] (h : Fintype.card K = 3) : Nat.card (Index K) = 405 := by
  rw [total,h]
  decide

/-- Counting a further 28 classes at q=4 would give the wrong answer. -/
theorem four [Fintype K] (h : Fintype.card K = 4) :
    Nat.card (Index K) = 1451 ∧ Nat.card (Index K) ≠ 1479 := by
  rw [total,h]
  decide

#print axioms exactly_one
#print axioms all_valid
#print axioms census
#print axioms two
#print axioms three
#print axioms four
end P029.FieldAudit
