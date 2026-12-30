/- P074 follow-on K5 boundary certificate, UNCOMPILED.
   The 81 words are transported from the seven prior explicit canonical
   witnesses, not a repeated solver. Ordinary bounded kernel checks only. -/
import P074FlowBoundary
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
namespace P074
open SimpleGraph Finset
open scoped BigOperators

def k5EdgeIndex (i j : Fin 5) : Nat :=
  if i.val=0 then j.val-1 else if i.val=1 then j.val+2
  else if i.val=2 then j.val+4 else 9

def k5Upper (w : Nat) (i j : Fin 5) : Three :=
  if w.testBit (k5EdgeIndex i j) then 1 else -1

def k5Assignment (w : Nat) (i j : Fin 5) : Three :=
  if i=j then 0 else if i<j then k5Upper w i j else -k5Upper w j i

theorem k5Upper_nonzero (w : Nat) (i j : Fin 5) : k5Upper w i j≠0 := by
  unfold k5Upper
  split <;> decide +kernel

theorem k5Assignment_skew (w : Nat) : Skew (k5Assignment w) := by
  intro i j
  rcases lt_trichotomy i j with hij|hij|hij
  · simp [k5Assignment,hij,hij.ne,hij.ne.symm,not_lt_of_gt hij]
  · subst j; simp [k5Assignment]
  · simp [k5Assignment,hij,hij.ne,hij.ne.symm,not_lt_of_gt hij]

theorem k5Assignment_supported (w : Nat) :
    SupportedOn (completeGraph (Fin 5)) Finset.univ (k5Assignment w) := by
  intro i j
  change k5Assignment w i j≠0 ↔
    i∈Finset.univ ∧ j∈Finset.univ ∧ i≠j
  by_cases he:i=j
  · simp [k5Assignment,he]
  · by_cases hl:i<j
    · simp [k5Assignment,he,hl,k5Upper_nonzero]
    · simp [k5Assignment,he,hl,k5Upper_nonzero]

/-- Index a.val+3b.val+9c.val in each fixed fourth-residue block;
    each table entry is the original directed mask transported by a stable
    permutation of the five boundary values. -/
def k5Word (a b c d : Three) : Nat :=
  let k := a.val+3*b.val+9*c.val
  if d=0 then
    ([76,68,334,41,4,77,377,104,304,154,20,286,35,392,551,371,564,734,
      458,408,192,451,644,813,137,868,352] : List Nat).getD k 0
  else if d=1 then
    ([44,162,686,149,520,407,757,434,366,38,536,103,579,47,382,60,383,318,
      934,225,477,140,463,205,490,232,141] : List Nat).getD k 0
  else
    ([588,552,64,581,258,923,9,978,720,790,81,619,10,591,75,604,88,11,
      26,865,800,780,264,27,773,82,781] : List Nat).getD k 0

def k5Boundary (a b c d : Three) (i : Fin 5) : Three :=
  if i=0 then a else if i=1 then b else if i=2 then c
  else if i=3 then d else -(a+b+c+d)

theorem k5Block0 : ∀ a b c : Three, ∀ i : Fin 5,
    divOn Finset.univ (k5Assignment (k5Word a b c 0)) i=k5Boundary a b c 0 i := by
  decide +kernel

theorem k5Block1 : ∀ a b c : Three, ∀ i : Fin 5,
    divOn Finset.univ (k5Assignment (k5Word a b c 1)) i=k5Boundary a b c 1 i := by
  decide +kernel

theorem k5Block2 : ∀ a b c : Three, ∀ i : Fin 5,
    divOn Finset.univ (k5Assignment (k5Word a b c 2)) i=k5Boundary a b c 2 i := by
  decide +kernel

theorem k5AllRows (a b c d : Three) (i : Fin 5) :
    divOn Finset.univ (k5Assignment (k5Word a b c d)) i=k5Boundary a b c d i := by
  have hsmall : ∀ x : Three, x=0 ∨ x=1 ∨ x=2 := by decide +kernel
  rcases hsmall d with rfl|rfl|rfl
  · exact k5Block0 a b c i
  · exact k5Block1 a b c i
  · exact k5Block2 a b c i

/-- A one-bit mutation of the zero-boundary word 76 fails at vertex zero. -/
theorem k5WrongMask : divOn Finset.univ (k5Assignment 77) 0 ≠ 0 := by
  decide +kernel

theorem k5_connected : ZThreeConnectedOn (completeGraph (Fin 5)) Finset.univ := by
  intro b hb
  have h5 : b 0+b 1+b 2+b 3+b 4=0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hb
  have hlast : b 4= -(b 0+b 1+b 2+b 3) := by linear_combination h5
  let w := k5Word (b 0) (b 1) (b 2) (b 3)
  refine ⟨k5Assignment w,k5Assignment_skew w,k5Assignment_supported w,?_⟩
  intro i hi
  rw [show divOn Finset.univ (k5Assignment w) i=k5Boundary (b 0) (b 1) (b 2) (b 3) i from
    k5AllRows _ _ _ _ _]
  fin_cases i <;> simp [k5Boundary,hlast]

/-- Transfer the actual all-boundaries property from a labelled complete
graph to any native clique of the same cardinality. -/
theorem clique_connected_transfer {V : Type*} (G : SimpleGraph V) (S : Finset V)
    {n : Nat} (hC : G.IsNClique n S)
    (hconn : ZThreeConnectedOn (completeGraph (Fin n)) Finset.univ) :
    ZThreeConnectedOn G S := by
  classical
  intro b hb
  let e : Fin n ≃ ↥S := Fintype.equivOfCardEq (by simp [hC.card_eq])
  let b0 : Fin n → Three := fun i=>b (e i).val
  have hsum : (∑ i : Fin n,b0 i)=0 := by
    calc
      (∑ i : Fin n,b0 i) = ∑ v : ↥S,b v.val := by
        change (∑ i : Fin n,b (e i).val)=_
        exact e.sum_comp (fun v : ↥S=>b v.val)
      _ = ∑ v∈S,b v := Finset.sum_coe_sort S b
      _ = 0 := hb
  obtain ⟨f,hf,hfs,hfb⟩ := hconn b0 hsum
  let g : Assignment V := fun v w=>if hv:v∈S then
    if hw:w∈S then f (e.symm ⟨v,hv⟩) (e.symm ⟨w,hw⟩) else 0 else 0
  refine ⟨g,?_,?_,?_⟩
  · intro v w
    by_cases hv:v∈S
    · by_cases hw:w∈S
      · simpa only [g,dif_pos hv,dif_pos hw] using
          hf (e.symm ⟨v,hv⟩) (e.symm ⟨w,hw⟩)
      · simp [g,hv,hw]
    · by_cases hw:w∈S <;> simp [g,hv,hw]
  · intro v w
    by_cases hv:v∈S
    · by_cases hw:w∈S
      · have he : e.symm ⟨v,hv⟩ ≠ e.symm ⟨w,hw⟩ ↔ G.Adj v w := by
          constructor
          · intro hne
            apply hC.isClique hv hw
            intro heq
            exact hne (congrArg e.symm (Subtype.ext heq))
          · intro hadj heq
            exact hadj.ne (congrArg Subtype.val (e.symm.injective heq))
        have hh : f (e.symm ⟨v,hv⟩) (e.symm ⟨w,hw⟩)≠0 ↔
            e.symm ⟨v,hv⟩ ≠ e.symm ⟨w,hw⟩ := by
          simpa using hfs (e.symm ⟨v,hv⟩) (e.symm ⟨w,hw⟩)
        simp only [g,dif_pos hv,dif_pos hw,hv,hw,true_and]
        exact hh.trans he
      · simp [g,hv,hw]
    · simp [g,hv]
  · intro v hv
    calc
      divOn S g v = ∑ w : ↥S,g v w.val := (Finset.sum_coe_sort S (g v)).symm
      _ = ∑ w : ↥S,f (e.symm ⟨v,hv⟩) (e.symm w) := by
        apply Finset.sum_congr rfl
        intro w hw
        simp [g,hv,w.property]
      _ = ∑ j : Fin n,f (e.symm ⟨v,hv⟩) j := e.symm.sum_comp _
      _ = b0 (e.symm ⟨v,hv⟩) := hfb _ (Finset.mem_univ _)
      _ = b v := by simp [b0]

theorem clique5_connected {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (hC : G.IsNClique 5 S) : ZThreeConnectedOn G S :=
  clique_connected_transfer G S hC k5_connected

/-- The six-clique seed in the original forbidden-pair proof is genuinely
ZMod3 boundary-connected, not simply a clique-size assertion. -/
theorem clique6_connected {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (hC : G.IsNClique 6 S) : ZThreeConnectedOn G S := by
  classical
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by rw [hC.card_eq]; decide)
  let U := S.erase x
  have hU : G.IsNClique 5 U := by simpa [U] using hC.erase_of_mem hx
  have hxU : x∉U := by simp [U]
  have hN : U.filter (fun v=>G.Adj x v)=U := by
    apply Finset.filter_eq_self.mpr
    intro v hv
    exact hC.isClique hx (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm
  have h2 : 2≤(U.filter (fun v=>G.Adj x v)).card := by rw [hN,hU.card_eq]; decide
  have h := absorb_one G U x hxU (clique5_connected G U hU) h2
  have he : U∪{x}=S := by
    ext v
    by_cases hv:v=x
    · subst v; simp [U,hx]
    · simp [U,hv]
  exact he ▸ h

#print axioms k5Block0
#print axioms k5Block1
#print axioms k5Block2
#print axioms k5WrongMask
#print axioms k5_connected
#print axioms clique_connected_transfer
#print axioms clique6_connected
end P074
