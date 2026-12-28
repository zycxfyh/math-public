import BlockCore
namespace BlockIsolation
open Finset SimpleGraph
variable {q t s k ℓ : ℕ}

theorem outside_image {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (X : Finset β)
    (h : X.card < Fintype.card α) : ∃ a, f a∉X := by
  classical
  by_contra! hh
  have hsub : Finset.univ.image f ⊆ X := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact hh x
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ] at hc
  omega

/-- Deleting any set of fewer than ell vertices leaves the actual induced
    SimpleGraph preconnected. The order condition is stated separately. -/
def VertexConnectedAtLeast {α : Type*} (G : SimpleGraph α) (l : ℕ) : Prop :=
  ∀ X : Finset α, X.card<l → (G.induce {v | v∉X}).Preconnected

theorem vertex_connected (ht : ℓ≤t) (hs : ℓ≤s) :
    VertexConnectedAtLeast (graph q t s k) ℓ := by
  classical
  intro X hX
  let H := (graph q t s k).induce {v | v∉X}
  have hC (x : Fin q) : ∃ i : Fin t, C (s:=s) (k:=k) x i∉X :=
    outside_image (C x) (by intro a b he; simpa [C] using he) X (by simpa using hX.trans_le ht)
  have hS (x : Fin q) : ∃ i : Fin s, S (t:=t) (k:=k) x i∉X :=
    outside_image (S x) (by intro a b he; simpa [S] using he) X (by simpa using hX.trans_le hs)
  have CC (a b : {v : V q t s k // v∉X}) (ha : isC a.val) (hb : isC b.val) :
      H.Reachable a b := by
    by_cases he : a=b
    · subst b; exact .rfl
    · exact (show H.Adj a b from adj_C_C ha hb (fun h => he (Subtype.ext h))).reachable
  have toC (u : {v : V q t s k // v∉X}) :
      ∃ v : {v : V q t s k // v∉X}, isC v.val ∧ H.Reachable u v := by
    obtain ⟨i,hi⟩ := hC u.val.1
    let vc : {v : V q t s k // v∉X} := ⟨C u.val.1 i,hi⟩
    refine ⟨vc,isC_C _ _,?_⟩
    by_cases hc : isC u.val
    · exact CC u vc hc (isC_C _ _)
    · obtain ⟨j,hj⟩ := hS u.val.1
      let vs : {v : V q t s k // v∉X} := ⟨S u.val.1 j,hj⟩
      have h1 : H.Reachable u vs := by
        by_cases he : u=vs
        · rw [he]
        · exact (show H.Adj u vs from adj_U_U hc (not_isC_S _ _) rfl (fun h=>he (Subtype.ext h))).reachable
      have h2 : H.Reachable vs vc := (show H.Adj vs vc from (adj_C_S _ _ _).symm).reachable
      exact h1.trans h2
  intro a b
  obtain ⟨ac,ha,hr⟩ := toC a
  obtain ⟨bc,hb,hs'⟩ := toC b
  exact hr.trans ((CC ac bc ha hb).trans hs'.symm)

theorem orders (q t s k : ℕ) : Fintype.card (V q t s k)=q*(t+s+k) := by
  simp [V, Nat.add_assoc]

#print axioms outside_image
#print axioms vertex_connected
#print axioms orders
end BlockIsolation



