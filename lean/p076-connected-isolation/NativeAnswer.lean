import EdgeConnectivity
namespace BlockIsolation
open Finset SimpleGraph
variable {α : Type*} [DecidableEq α]

def remainder (G : SimpleGraph α) (D : Finset α) : Set α :=
  {x | x∉D ∧ ∀ y∈D, ¬G.Adj x y}

/-- Literal paper definition via native induced graphs with k-clique freedom. -/
def NativeTotal (G : SimpleGraph α) (k : ℕ) (D : Finset α) : Prop :=
  (∀ u : (D : Set α), ∃ v : (D : Set α), (G.induce (D : Set α)).Adj u v) ∧
  (G.induce (remainder G D)).CliqueFree k

theorem total_native_equiv (G : SimpleGraph α) (k : ℕ) (D : Finset α) :
    TotalKIsolating G k D ↔ NativeTotal G k D := by
  classical
  constructor
  · rintro ⟨ht,hc⟩
    constructor
    · intro u
      obtain ⟨v,hv,he⟩ := ht u u.property
      exact ⟨⟨v,hv⟩,he⟩
    · intro K hK
      have hh := (isNClique_induce_iff (remainder G D) K k).mp hK
      obtain ⟨hcl,hcard⟩ := (G.isNClique_iff).mp hh
      apply hc
      refine ⟨K.map (Function.Embedding.subtype _),hcard,hcl,?_⟩
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      exact a.property
  · rintro ⟨ht,hc⟩
    constructor
    · intro u hu
      obtain ⟨v,hv⟩ := ht ⟨u,hu⟩
      exact ⟨v,v.property,hv⟩
    · rintro ⟨K,hcard,hcl,hr⟩
      let J := K.subtype (fun x => x∈remainder G D)
      have he : J.map (Function.Embedding.subtype _) = K :=
        Finset.subtype_map_of_mem hr
      have hK : G.IsNClique k K := (G.isNClique_iff).mpr ⟨hcl,hcard⟩
      have hJ : (G.induce (remainder G D)).IsNClique k J := by
        apply (isNClique_induce_iff (remainder G D) J k).mpr
        rw [he]; exact hK
      exact hc J hJ

def NativeIsolationExactly (G : SimpleGraph α) (k m : ℕ) : Prop :=
  (∃ D : Finset α, NativeTotal G k D ∧ D.card=m) ∧
  ∀ D : Finset α, NativeTotal G k D → m≤D.card

variable {q t s k ℓ : ℕ}
theorem exact_native_isolation (ht : 0<t) (hs : 0<s) (hk : 0<k) :
    NativeIsolationExactly (graph q t s k) k (2*q) := by
  have he := exact_isolation (q:=q) ht hs hk
  constructor
  · obtain ⟨D,hD,hc⟩ := he.1
    exact ⟨D,(total_native_equiv _ _ _).mp hD,hc⟩
  · intro D hD
    exact he.2 D ((total_native_equiv _ _ _).mpr hD)

theorem vertex_family (q k ℓ : ℕ) (hq : 2≤q) (hk : 3≤k) (hl : 2≤ℓ) :
    VertexConnectedAtLeast (graph q ℓ ℓ k) ℓ ∧
    NativeIsolationExactly (graph q ℓ ℓ k) k (2*q) ∧
    Fintype.card (V q ℓ ℓ k)=q*(k+2*ℓ) ∧
    k+2<Fintype.card (V q ℓ ℓ k) ∧ ℓ<Fintype.card (V q ℓ ℓ k) := by
  have he : Fintype.card (V q ℓ ℓ k)=q*(k+2*ℓ) := by rw [orders]; congr 1; omega
  refine ⟨vertex_connected le_rfl le_rfl,exact_native_isolation (by omega) (by omega) (by omega),he,?_⟩
  constructor <;> rw [he] <;> nlinarith

theorem edge_family (q k ℓ : ℕ) (hq : 2≤q) (hk : 3≤k) (hl : 2≤ℓ) (hlk : ℓ≤k) :
    (graph q ℓ 1 k).IsEdgeConnected (ℓ : ℕ∞) ∧
    NativeIsolationExactly (graph q ℓ 1 k) k (2*q) ∧
    Fintype.card (V q ℓ 1 k)=q*(k+ℓ+1) ∧
    k+2<Fintype.card (V q ℓ 1 k) := by
  have he : Fintype.card (V q ℓ 1 k)=q*(k+ℓ+1) := by rw [orders]; congr 1; omega
  refine ⟨edge_connected ℓ (by nlinarith) (by omega) (by simp) (by omega),
    exact_native_isolation (by omega) (by decide) (by omega),he,?_⟩
  rw [he]; nlinarith

theorem edge_family_general (q k t s ℓ : ℕ)
    (hq : 2≤q) (hk : 3≤k) (ht : 0<t) (hs : 0<s)
    (hl : 0<ℓ) (hc : ℓ+1≤q*t) (hu : ℓ+1≤k+s) (hbridge : ℓ≤s*t) :
    (graph q t s k).IsEdgeConnected (ℓ : ℕ∞) ∧
    NativeIsolationExactly (graph q t s k) k (2*q) ∧
    Fintype.card (V q t s k)=q*(k+s+t) ∧
    k+2<Fintype.card (V q t s k) := by
  have he : Fintype.card (V q t s k)=q*(k+s+t) := by rw [orders]; congr 1; omega
  refine ⟨edge_connected ℓ hc (by omega) (by simpa [Nat.mul_comm] using hbridge) hl,
    exact_native_isolation ht hs (by omega),he,?_⟩
  rw [he]; nlinarith
#print axioms total_native_equiv
#print axioms exact_native_isolation
#print axioms vertex_family
#print axioms edge_family
#print axioms edge_family_general
end BlockIsolation


