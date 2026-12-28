import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace LovaszBipartiteTreeCount
open Classical
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- The root is the only unpaired A-vertex in the compressed tree. -/
def childDegree (S : Finset V) (r : V) (p : V→V) (v : V) : ℕ :=
  ((S.erase r).filter fun x=>p x=v).card

def High (r : V) (d : V→ℕ) (v : V) : Prop :=
  if v=r then 3≤d v else 2≤d v

def highSet (S : Finset V) (r : V) (d : V→ℕ) : Finset V :=
  S.filter (High r d)

def innerSet (S : Finset V) (d : V→ℕ) : Finset V :=
  S.filter fun v=>0<d v

def leafSet (S : Finset V) (d : V→ℕ) : Finset V :=
  S.filter fun v=>¬0<d v

theorem child_sum (S : Finset V) (r : V) (p : V→V)
    (hr : r∈S) (hp : ∀ x∈S.erase r,p x∈S) :
    ∑ v∈S, childDegree S r p v = S.card-1 := by
  classical
  have hmaps : ((S.erase r : Finset V) : Set V).MapsTo p (S : Set V) := by
    intro x hx
    exact hp x (show x ∈ S.erase r from hx)
  have h := Finset.card_eq_sum_card_fiberwise hmaps
  simpa only [childDegree,Finset.card_erase_of_mem hr] using h.symm

/-- The degree mass pays one for each internal vertex, a second for
    each high A-vertex, and a third at the root iff it is high. -/
theorem degree_mass (S : Finset V) (r : V) (d : V→ℕ)
    (hr : r∈S) :
    (innerSet S d).card + (highSet S r d).card +
      (if High r d r then 1 else 0) ≤ ∑ v∈S,d v := by
  classical
  have hsI : (∑ v∈S, (if 0<d v then (1:ℕ) else 0)) = (innerSet S d).card := by
    calc
      _ = ∑ v∈S.filter (fun v=>0<d v),(1:ℕ) :=
        (Finset.sum_filter (fun v=>0<d v) (fun _=>(1:ℕ))).symm
      _ = _ := by simp [innerSet]
  have hsH : (∑ v∈S,(if High r d v then (1:ℕ) else 0)) = (highSet S r d).card := by
    calc
      _ = ∑ v∈S.filter (High r d),(1:ℕ) :=
        (Finset.sum_filter (High r d) (fun _=>(1:ℕ))).symm
      _ = _ := by simp [highSet]
  have hsR : (∑ v∈S,(if v=r ∧ High r d r then (1:ℕ) else 0)) =
      (if High r d r then 1 else 0) := by
    rw [Finset.sum_eq_single_of_mem r hr]
    · simp
    · intro v hv hn
      simp [hn]
  have hle : (∑ v∈S, ((if 0<d v then (1:ℕ) else 0) +
      (if High r d v then 1 else 0) +
      (if v=r ∧ High r d r then 1 else 0))) ≤ ∑ v∈S,d v := by
    apply Finset.sum_le_sum
    intro v hv
    by_cases hvr : v=r
    · subst v
      by_cases h3 : 3≤d r <;> by_cases h0 : 0<d r <;>
        simp [High,h3,h0] <;> omega
    · by_cases h2 : 2≤d v <;> by_cases h0 : 0<d v <;>
        simp [High,hvr,h2,h0] <;> omega
  simpa only [Finset.sum_add_distrib,hsI,hsH,hsR] using hle

/-- The rooted tree count, with only the degree mass and non-leaf root.
    The parent/arc theorem supplies mass below; reachability supplies
    non-leaf root whenever a high point exists. -/
theorem leaf_inner_bound (S : Finset V) (r : V) (d : V→ℕ)
    (hr : r∈S) (hrpos : 0<d r)
    (hsum : (∑ v∈S,d v)=S.card-1) :
    (highSet S r d).card + 1 ≤ (leafSet S d).card ∧
    2*(highSet S r d).card+2 ≤ S.card := by
  classical
  have hpart : (innerSet S d).card + (leafSet S d).card = S.card := by
    exact Finset.card_filter_add_card_filter_not (s:=S) (fun v=>0<d v)
  have hsub : highSet S r d ⊆ innerSet S d := by
    intro v hv
    obtain ⟨hvs,hvh⟩ := Finset.mem_filter.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨hvs,?_⟩
    by_cases hvr : v=r
    · have hh : 3≤d v := by simpa [High,hvr] using hvh
      omega
    · have hh : 2≤d v := by simpa [High,hvr] using hvh
      omega
  have hmass := degree_mass S r d hr
  rw [hsum] at hmass
  have hspos : 0<S.card := Finset.card_pos.mpr ⟨r,hr⟩
  by_cases hh : High r d r
  · have hcard := Finset.card_le_card hsub
    have hcost : (innerSet S d).card + (highSet S r d).card + 1 ≤ S.card-1 := by
      simpa [hh] using hmass
    omega
  · have hnr : r∉highSet S r d := by simp [highSet,hh]
    have hri : r∈innerSet S d := by simp [innerSet,hr,hrpos]
    have hins : insert r (highSet S r d) ⊆ innerSet S d := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact hri
      · exact hsub hv
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hnr] at hcard
    have hcost : (innerSet S d).card + (highSet S r d).card ≤ S.card-1 := by
      simpa [hh] using hmass
    omega

/-- Every non-root leaf is a tested deletion root; the root is tested too. -/
theorem tested_leaf_bound (S X : Finset V) (r : V) (d : V→ℕ)
    (hrX : r∈X) (hrpos : 0<d r)
    (hmark : ∀ v∈S, v≠r → d v=0 → v∈X) :
    (leafSet S d).card+1 ≤ X.card := by
  classical
  have hrL : r∉leafSet S d := by
    intro hh
    exact (Finset.mem_filter.mp hh).2 hrpos
  have hsub : insert r (leafSet S d) ⊆ X := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact hrX
    · obtain ⟨hvs,hvl⟩ := Finset.mem_filter.mp hv
      have hvn : v≠r := fun h=>hrL (h ▸ hv)
      exact hmark v hvs hvn (by omega)
  simpa [Finset.card_insert_of_notMem hrL] using Finset.card_le_card hsub

/-- Apply to the active tree, without charging any isolated K2 pairs.
    q counts all A vertices, and the original odd order is 2q-1. -/
theorem parent_high_bound (S X : Finset V) (r : V) (p : V→V) (q : ℕ)
    (hr : r∈S) (hrX : r∈X) (hq : S.card≤q)
    (hp : ∀ x∈S.erase r,p x∈S)
    (hroot : 0<(highSet S r (childDegree S r p)).card →
      0<childDegree S r p r)
    (hmark : ∀ v∈S, v≠r → childDegree S r p v=0 → v∈X) :
    (highSet S r (childDegree S r p)).card ≤
      min (X.card-2) ((2*q-1-3)/4) := by
  classical
  by_cases hz : (highSet S r (childDegree S r p)).card=0
  · simp [hz]
  · have hpos : 0<(highSet S r (childDegree S r p)).card := by omega
    have hrpos := hroot hpos
    obtain ⟨hL,hS⟩ := leaf_inner_bound S r (childDegree S r p) hr hrpos
      (child_sum S r p hr hp)
    have hX := tested_leaf_bound S X r (childDegree S r p) hrX hrpos hmark
    exact le_min (by omega) (by omega)

#print axioms child_sum
#print axioms degree_mass
#print axioms leaf_inner_bound
#print axioms tested_leaf_bound
#print axioms parent_high_bound
end
end LovaszBipartiteTreeCount
