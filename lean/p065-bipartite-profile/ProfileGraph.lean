import ProfileExact
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

open scoped BigOperators
open SimpleGraph
namespace SparsePartition
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

abbrev Fiber (p : A→C) (i : C) := {v : A // p v=i}
def fiberCount (p : A→C) (i : C) : ℕ := Fintype.card (Fiber p i)
lemma fiber_sum (p : A→C) : ∑ i, fiberCount p i=Fintype.card A := by
  unfold fiberCount
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv p)

def leftMap (p : A ⊕ B → C) : A→C := p ∘ Sum.inl
def rightMap (p : A ⊕ B → C) : B→C := p ∘ Sum.inr
def leftCount (p : A ⊕ B → C) (i : C) := fiberCount (leftMap p) i
def rightCount (p : A ⊕ B → C) (i : C) := fiberCount (rightMap p) i

def partEquiv (p : A ⊕ B → C) (i : C) :
    (Fiber (leftMap p) i ⊕ Fiber (rightMap p) i) ≃ Fiber p i where
  toFun
    | .inl ⟨a,h⟩ => ⟨.inl a,h⟩
    | .inr ⟨b,h⟩ => ⟨.inr b,h⟩
  invFun
    | ⟨.inl a,h⟩ => .inl ⟨a,h⟩
    | ⟨.inr b,h⟩ => .inr ⟨b,h⟩
  left_inv := by rintro (⟨a,h⟩|⟨b,h⟩)<;>rfl
  right_inv := by rintro ⟨a|b,h⟩<;>rfl

lemma part_counts (p : A ⊕ B → C) (i : C) :
    fiberCount p i=leftCount p i+rightCount p i := by
  have h := Fintype.card_congr (partEquiv p i)
  simpa [fiberCount,leftCount,rightCount] using h.symm

/-- Native induced edge set on a balanced part (not a directed edge count). -/
noncomputable def partEdges (G : SimpleGraph (A ⊕ B)) (p : A ⊕ B→C) (i : C) : ℕ :=
  (G.induce {v | p v=i}).edgeSet.ncard

def crossEdge (p : A ⊕ B → C) (i : C) :
    Fiber (leftMap p) i × Fiber (rightMap p) i → Sym2 (Fiber p i) :=
  fun v => s(⟨.inl v.1.val,v.1.property⟩, ⟨.inr v.2.val,v.2.property⟩)

lemma crossEdge_injective (p : A ⊕ B→C) (i : C) : Function.Injective (crossEdge p i) := by
  intro u v h
  change s((⟨.inl u.1.val,u.1.property⟩ : Fiber p i), (⟨.inr u.2.val,u.2.property⟩ : Fiber p i)) =
    s((⟨.inl v.1.val,v.1.property⟩ : Fiber p i), (⟨.inr v.2.val,v.2.property⟩ : Fiber p i)) at h
  rcases Sym2.eq_iff.mp h with h|h
  · apply Prod.ext
    · apply Subtype.ext
      exact Sum.inl.inj (congrArg Subtype.val h.1)
    · apply Subtype.ext
      exact Sum.inr.inj (congrArg Subtype.val h.2)
  · have hh := congrArg Subtype.val h.1
    cases hh

lemma crossEdge_range (p : A ⊕ B→C) (i : C) :
    ((completeBipartiteGraph A B).induce {v | p v=i}).edgeSet=Set.range (crossEdge p i) := by
  refine Set.ext (Sym2.ind (fun u v => ?_))
  constructor
  · intro h
    have ha : ((completeBipartiteGraph A B).induce {v | p v=i}).Adj u v := h
    rcases u with ⟨u,hu⟩
    rcases v with ⟨v,hv⟩
    cases u with
    | inl a =>
      cases v with
      | inl b => simpa [SimpleGraph.induce_adj,completeBipartiteGraph] using ha
      | inr b => exact ⟨(⟨a,hu⟩,⟨b,hv⟩),rfl⟩
    | inr b =>
      cases v with
      | inl a =>
        refine ⟨(⟨a,hv⟩,⟨b,hu⟩),?_⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)
      | inr a => simpa [SimpleGraph.induce_adj,completeBipartiteGraph] using ha
  · rintro ⟨⟨a,b⟩,h⟩
    rw [←h]
    simp [crossEdge,SimpleGraph.induce_adj,completeBipartiteGraph]

theorem complete_part_edges (p : A ⊕ B→C) (i : C) :
    partEdges (completeBipartiteGraph A B) p i = leftCount p i*rightCount p i := by
  unfold partEdges
  rw [crossEdge_range,Set.ncard_range_of_injective (crossEdge_injective p i)]
  simp [leftCount,rightCount,fiberCount]

def balanced (m : ℕ) (p : A ⊕ B→C) : Prop := ∀ i, fiberCount p i=m
noncomputable def graphCost (G : SimpleGraph (A ⊕ B)) (p : A ⊕ B→C) : ℤ :=
  ∑ i, (partEdges G p i : ℤ)^2

lemma complete_quota (p : A ⊕ B→C) (m : ℕ) (hp : balanced m p) :
    feasible m (Fintype.card A) (leftCount p) ∧
    graphCost (completeBipartiteGraph A B) p = score m (leftCount p) := by
  have he : ∀ i, rightCount p i=m-leftCount p i := by
    intro i
    have := part_counts p i
    have := hp i
    omega
  refine ⟨⟨fun i=>?_, fiber_sum (leftMap p)⟩,?_⟩
  · have := part_counts p i
    have := hp i
    omega
  · unfold graphCost score
    apply Finset.sum_congr rfl
    intro i _
    rw [complete_part_edges,he i, Nat.cast_mul,Int.ofNat_sub (by have := part_counts p i; have := hp i; omega)]
    rfl

/-- Realize any list of exact nonnegative fiber sizes by a native finite map. -/
theorem quota_map {k n : ℕ} (x : Fin k→ℕ) (h : ∑ i,x i=n) :
    ∃ p : Fin n→Fin k, ∀ i, fiberCount p i=x i := by
  classical
  have hc : Fintype.card (Fin n)=Fintype.card (Σ i, Fin (x i)) := by
    simp [h]
  let e := Fintype.equivOfCardEq hc
  let p : Fin n→Fin k := fun v => (e v).1
  refine ⟨p,fun i=>?_⟩
  let F₀ : Fiber p i ≃ {u : Σ j, Fin (x j) // u.1=i} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  let F₁ : {u : Σ j, Fin (x j) // u.1=i} ≃ Fin (x i) :=
    { toFun := fun v => cast (congrArg (fun j => Fin (x j)) v.property) v.val.2
      invFun := fun v => ⟨⟨i,v⟩,rfl⟩
      left_inv := by rintro ⟨⟨j,u⟩,hj⟩; dsimp at hj; subst j; rfl
      right_inv := by intro v; rfl }
  let F := F₀.trans F₁
  exact (Fintype.card_congr F).trans (Fintype.card_fin _)

theorem quota_balanced {k m a : ℕ} {x : Fin k→ℕ} (hx : feasible m a x) :
    ∃ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p ∧
      leftCount p=x ∧ graphCost (completeBipartiteGraph (Fin a) (Fin (k*m-a))) p=score m x := by
  have hc : (∑ i, complement m x i)=k*m-a := by
    simpa using (complement_feasible hx).2
  obtain ⟨l,hl⟩ := quota_map x hx.2
  obtain ⟨r,hr⟩ := quota_map (complement m x) hc
  let p : Fin a ⊕ Fin (k*m-a)→Fin k := Sum.elim l r
  have heL : leftCount p=x := by funext i; exact hl i
  have heR : rightCount p=complement m x := by funext i; exact hr i
  have hp : balanced m p := by
    intro i
    rw [part_counts,heL,heR]
    simp only [complement]
    have := hx.1 i
    omega
  exact ⟨p,hp,heL, by simpa [heL] using (complete_quota p m hp).2⟩

/-- The original squared ell-two balanced-partition minimum on every finite
    complete bipartite graph is exactly the explicit candidate minimum. -/
theorem original_complete_bipartite_exact {k m a : ℕ} (hk : k>0) (hm : m>0)
    (ha : a≤k*m) :
    ∃ c : ℤ, candidate k m a c ∧ (∀ d, candidate k m a d → c≤d) ∧
      (∃ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p ∧
        graphCost (completeBipartiteGraph (Fin a) (Fin (k*m-a))) p=c) ∧
      ∀ p : Fin a ⊕ Fin (k*m-a)→Fin k, balanced m p →
        c≤graphCost (completeBipartiteGraph (Fin a) (Fin (k*m-a))) p := by
  classical
  have hn : a≤∑ i : Fin k, m := by simpa using ha
  obtain ⟨x,hx,_,hs⟩ := trim (Finset.univ : Finset (Fin k)) (fun _=>m) a hn
  obtain ⟨c,hc,hmin,⟨y,hy,hyc⟩,hall⟩ := exact_minimum hm ⟨hx,hs⟩
  obtain ⟨p,hp,_,hpc⟩ := quota_balanced hy
  refine ⟨c,hc,hmin,⟨p,hp,hpc.trans hyc⟩,?_⟩
  intro z hz
  have hq := complete_quota z m hz
  have hfeas : feasible m a (leftCount z) := by simpa using hq.1
  rw [hq.2]
  exact hall _ hfeas

end SparsePartition
