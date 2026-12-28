import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Tactic
namespace BlockIsolation
open Finset SimpleGraph
abbrev V (q t s k : ℕ) := Fin q × (Fin t ⊕ (Fin s ⊕ Fin k))
variable {q t s k : ℕ}

def C (x : Fin q) (i : Fin t) : V q t s k := (x,.inl i)
def S (x : Fin q) (i : Fin s) : V q t s k := (x,.inr (.inl i))
def Q (x : Fin q) (i : Fin k) : V q t s k := (x,.inr (.inr i))

def isC (u : V q t s k) : Prop :=
  match u.2 with | .inl _ => True | .inr _ => False
def isS (u : V q t s k) : Prop :=
  match u.2 with | .inr (.inl _) => True | _ => False

def adjRule (a b : V q t s k) : Prop :=
  a≠b ∧ ((isC a ∧ isC b) ∨
    (a.1=b.1 ∧ ((¬isC a ∧ ¬isC b) ∨ (isC a ∧ isS b) ∨ (isS a ∧ isC b))))

def graph (q t s k : ℕ) : SimpleGraph (V q t s k) where
  Adj := adjRule
  symm := by
    constructor
    intro a b h
    rcases h with ⟨hne,h⟩
    refine ⟨Ne.symm hne,?_⟩
    rcases h with h|⟨he,h⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨he.symm, by tauto⟩
  loopless := by constructor; intro a h; exact h.1 rfl

@[simp] theorem isC_C (x : Fin q) (i : Fin t) :
    isC (C (s:=s) (k:=k) x i) := by trivial
@[simp] theorem not_isC_S (x : Fin q) (i : Fin s) :
    ¬isC (S (t:=t) (k:=k) x i) := by simp [isC,S]
@[simp] theorem not_isC_Q (x : Fin q) (i : Fin k) :
    ¬isC (Q (t:=t) (s:=s) x i) := by simp [isC,Q]
@[simp] theorem isS_S (x : Fin q) (i : Fin s) :
    isS (S (t:=t) (k:=k) x i) := by trivial
@[simp] theorem not_isS_C (x : Fin q) (i : Fin t) :
    ¬isS (C (s:=s) (k:=k) x i) := by simp [isS,C]
@[simp] theorem not_isS_Q (x : Fin q) (i : Fin k) :
    ¬isS (Q (t:=t) (s:=s) x i) := by simp [isS,Q]

theorem adj_C_C {a b : V q t s k} (ha : isC a) (hb : isC b) (hne : a≠b) :
    (graph q t s k).Adj a b :=
  ⟨hne,Or.inl ⟨ha,hb⟩⟩
theorem adj_U_U {a b : V q t s k} (ha : ¬isC a) (hb : ¬isC b)
    (he : a.1=b.1) (hne : a≠b) : (graph q t s k).Adj a b :=
  ⟨hne,Or.inr ⟨he,Or.inl ⟨ha,hb⟩⟩⟩
theorem adj_C_S (x : Fin q) (i : Fin t) (j : Fin s) :
    (graph q t s k).Adj (C x i) (S x j) := by
  exact ⟨by simp [C,S],Or.inr ⟨rfl,Or.inr (Or.inl ⟨isC_C x i,isS_S x j⟩)⟩⟩
theorem local_of_U {a b : V q t s k} (ha : ¬isC a) (h : (graph q t s k).Adj a b) :
    a.1=b.1 := by
  rcases h.2 with h|h
  · exact (ha h.1).elim
  · exact h.1
theorem private_adj_U (x : Fin q) (i : Fin k) {u : V q t s k}
    (h : (graph q t s k).Adj (Q x i) u) :
    u.1=x ∧ ¬isC u := by
  refine ⟨(local_of_U (not_isC_Q x i) h).symm,?_⟩
  rcases h.2 with hc|⟨hl,hc⟩
  · exact ((not_isC_Q x i) hc.1).elim
  · rcases hc with hc|hc|hc
    · exact hc.2
    · exact ((not_isC_Q x i) hc.1).elim
    · exact ((not_isS_Q x i) hc.1).elim

/-- Actual total k-clique isolation: no isolated selected vertex;
    no k-clique disjoint from the selected closed neighborhood. -/
def TotalKIsolating {α : Type*} (G : SimpleGraph α) (k : ℕ) (D : Finset α) : Prop :=
  (∀ u∈D, ∃ v∈D, G.Adj u v) ∧
  ¬∃ K : Finset α, K.card=k ∧ G.IsClique (K : Set α) ∧
      ∀ x∈K, x∉D ∧ ∀ y∈D, ¬G.Adj x y

noncomputable def privateSet (x : Fin q) : Finset (V q t s k) :=
  Finset.univ.image (Q x)

theorem privateSet_card (x : Fin q) : (privateSet (t:=t) (s:=s) (k:=k) x).card=k := by
  rw [privateSet,Finset.card_image_of_injective]
  · simp
  · intro i j h; simpa [Q] using h

theorem privateSet_clique (x : Fin q) :
    (graph q t s k).IsClique ((privateSet (t:=t) (s:=s) (k:=k) x : Finset (V q t s k)) : Set (V q t s k)) := by
  classical
  intro u hu v hv hne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  exact adj_U_U (not_isC_Q x i) (not_isC_Q x j) rfl hne

theorem selects_U (D : Finset (V q t s k)) (hD : TotalKIsolating (graph q t s k) k D)
    (x : Fin q) : ∃ u∈D, u.1=x ∧ ¬isC u := by
  classical
  by_contra! h
  apply hD.2
  refine ⟨privateSet x,privateSet_card x,privateSet_clique x,?_⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  constructor
  · intro hd; exact (not_isC_Q x i) (h _ hd rfl)
  · intro y hy he
    exact (private_adj_U x i he).2 (h y hy (private_adj_U x i he).1)

theorem block_two (D : Finset (V q t s k)) (hD : TotalKIsolating (graph q t s k) k D)
    (x : Fin q) : 2≤(D.filter (fun v => v.1=x)).card := by
  classical
  obtain ⟨u,hu,hx,hU⟩ := selects_U D hD x
  obtain ⟨v,hv,ha⟩ := hD.1 u hu
  have hvx : v.1=x := (local_of_U hU ha).symm.trans hx
  have hsub : ({u,v} : Finset (V q t s k)) ⊆ D.filter (fun a => a.1=x) := by
    intro a ha'
    simp at ha'
    rcases ha' with rfl|rfl <;> simp [hu,hv,hx,hvx]
  have hh := Finset.card_le_card hsub
  simpa [ha.ne] using hh

theorem isolation_lower (D : Finset (V q t s k))
    (hD : TotalKIsolating (graph q t s k) k D) : 2*q≤D.card := by
  classical
  have he : D.card = ∑ x : Fin q, (D.filter (fun v => v.1=x)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  calc
    2*q = ∑ _x : Fin q, (2:ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ x : Fin q, (D.filter (fun v => v.1=x)).card :=
      Finset.sum_le_sum (fun x _ => block_two D hD x)
    _ = D.card := he.symm

def chosen (ht : 0<t) (hs : 0<s) : Finset (V q t s k) :=
  Finset.univ.image (fun x : Fin q => C x ⟨0,ht⟩) ∪
  Finset.univ.image (fun x : Fin q => S x ⟨0,hs⟩)

theorem chosen_card (ht : 0<t) (hs : 0<s) :
    (chosen (q:=q) (k:=k) ht hs).card=2*q := by
  classical
  have hc : (Finset.univ.image (fun x : Fin q => C (s:=s) (k:=k) x ⟨0,ht⟩)).card=q := by
    rw [Finset.card_image_of_injective]; simp
    intro x y h; exact congrArg Prod.fst h
  have hsup : (Finset.univ.image (fun x : Fin q => S (t:=t) (k:=k) x ⟨0,hs⟩)).card=q := by
    rw [Finset.card_image_of_injective]; simp
    intro x y h; exact congrArg Prod.fst h
  have hd : Disjoint (Finset.univ.image (fun x : Fin q => C (s:=s) (k:=k) x ⟨0,ht⟩))
      (Finset.univ.image (fun x : Fin q=> S (t:=t) (k:=k) x ⟨0,hs⟩)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hb
    simp [C,S] at he
  rw [chosen,Finset.card_union_of_disjoint hd,hc,hsup]; omega

theorem chosen_total (ht : 0<t) (hs : 0<s) (hk : 0<k) :
    TotalKIsolating (graph q t s k) k (chosen ht hs) := by
  classical
  have hc (x : Fin q) : C (s:=s) (k:=k) x ⟨0,ht⟩ ∈ chosen ht hs :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have hsup (x : Fin q) : S (t:=t) (k:=k) x ⟨0,hs⟩ ∈ chosen ht hs :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  constructor
  · intro u hu
    rcases Finset.mem_union.mp hu with huv|huv
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp huv
      exact ⟨S x ⟨0,hs⟩,hsup x,adj_C_S x _ _⟩
    · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp huv
      exact ⟨C x ⟨0,ht⟩,hc x,(adj_C_S x _ _).symm⟩
  · rintro ⟨K,hcard,hcl,hrem⟩
    obtain ⟨u,hu⟩ : K.Nonempty := by rw [← Finset.card_pos,hcard]; omega
    obtain ⟨hne,hnadj⟩ := hrem u hu
    by_cases hC : isC u
    · exact hnadj _ (hc u.1) (adj_C_C hC (isC_C _ _) (fun h => hne (h ▸ hc u.1)))
    · exact hnadj _ (hsup u.1) (adj_U_U hC (not_isC_S _ _) rfl (fun h => hne (h ▸ hsup u.1)))

theorem exact_isolation (ht : 0<t) (hs : 0<s) (hk : 0<k) :
  (∃ D : Finset (V q t s k), TotalKIsolating (graph q t s k) k D ∧ D.card=2*q) ∧
  ∀ D : Finset (V q t s k), TotalKIsolating (graph q t s k) k D → 2*q≤D.card :=
  ⟨⟨chosen ht hs,chosen_total ht hs hk,chosen_card ht hs⟩,isolation_lower⟩
end BlockIsolation


