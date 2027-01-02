import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WildRamseySparse
open Classical
noncomputable section

variable {X : Type*} [DecidableEq X]
/-- Orientation is an edge cover, permitting duplicate orientations.
    An independent set for its symmetrization is independent for every
    graph whose edges have been covered by the orientation. -/
def SymAdj (out : X→Finset X) (x y : X) : Prop :=
  x≠y ∧ (y∈out x ∨ x∈out y)

def neighbors (out : X→Finset X) (S : Finset X) (x : X) : Finset X :=
  S.filter (SymAdj out x)

theorem neighbors_card_le (out : X→Finset X) (S : Finset X) (x : X) :
    (neighbors out S x).card ≤
      (S.filter (fun y=>y∈out x)).card+
      (S.filter (fun y=>x∈out y)).card := by
  apply le_trans (Finset.card_le_card (t:=S.filter (fun y=>y∈out x) ∪
      S.filter (fun y=>x∈out y)) ?_) (Finset.card_union_le _ _)
  intro y hy
  obtain ⟨hS,hne,hout|hin⟩ := Finset.mem_filter.mp hy
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hS,hout⟩))
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hS,hin⟩))

/-- Native double counting of the induced oriented arcs. -/
theorem sum_neighbors_le (out : X→Finset X) (d : ℕ) (hcard : ∀ x,(out x).card≤d)
    (S : Finset X) : ∑ x ∈ S,(neighbors out S x).card ≤ 2*d*S.card := by
  let above (x : X) := (S.filter (fun y=>y∈out x)).card
  let below (x : X) := (S.filter (fun y=>x∈out y)).card
  have hA : ∑ x ∈ S,above x ≤ ∑ _x ∈ S,d := by
    apply Finset.sum_le_sum
    intro x _
    exact (Finset.card_le_card (fun y hy=>(Finset.mem_filter.mp hy).2)).trans (hcard x)
  have hdiag : ∑ x ∈ S,above x = ∑ x ∈ S,below x := by
    dsimp [above,below]
    simp_rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  calc
    ∑ x ∈ S,(neighbors out S x).card ≤ ∑ x ∈ S,(above x+below x) :=
      Finset.sum_le_sum (fun x _=>neighbors_card_le out S x)
    _ = 2*(∑ x ∈ S,above x) := by rw [Finset.sum_add_distrib,←hdiag]; omega
    _ ≤ 2*(∑ _x ∈ S,d) := Nat.mul_le_mul_left 2 hA
    _ = 2*d*S.card := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem exists_low_neighbor (out : X→Finset X) (d : ℕ) (hcard : ∀ x,(out x).card≤d)
    (S : Finset X) (hS : S.Nonempty) :
    ∃ x∈S,(neighbors out S x).card≤2*d := by
  by_contra hn
  push_neg at hn
  have hh : ∑ _x ∈ S, (2*d+1) ≤ ∑ x ∈ S,(neighbors out S x).card :=
    Finset.sum_le_sum (fun x hx=>by have h:=hn x hx;omega)
  have hh' := hh.trans (sum_neighbors_le out d hcard S)
  have hpos : 0<S.card := Finset.card_pos.mpr hS
  have heq : (∑ _x ∈ S, (2*d+1)) = S.card*(2*d+1) := by simp
  rw [heq] at hh'
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm S.card (2*d)] at hh'
  omega

/-- Independent-set lower bound for any directed cover with outdegree≤d,
    established by deleting a low-degree vertex and its neighbours. -/
theorem sparse_independent (out : X→Finset X) (d : ℕ) (hcard : ∀ x,(out x).card≤d)
    (S : Finset X) :
    ∃ T : Finset X,T⊆S ∧ S.card≤(2*d+1)*T.card ∧
      ∀ x∈T,∀ y∈T,x≠y → ¬SymAdj out x y := by
  suffices h : ∀ m,∀ S : Finset X,S.card=m →
      ∃ T : Finset X,T⊆S ∧ S.card≤(2*d+1)*T.card ∧
        ∀ x∈T,∀ y∈T,x≠y → ¬SymAdj out x y from h S.card S rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSC
    by_cases he : S=∅
    · subst S
      exact ⟨∅,by simp,by simp,by simp⟩
    · have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨x,hx,hlo⟩ := exists_low_neighbor out d hcard S hS
      let D := insert x (neighbors out S x)
      let U := S \ D
      have hDS : D⊆S := by
        intro y hy
        rcases Finset.mem_insert.mp hy with hxy|hn
        · exact hxy ▸ hx
        · exact (Finset.mem_filter.mp hn).1
      have hUS : U⊆S := fun y hy=>(Finset.mem_sdiff.mp hy).1
      have hxnot : x∉U := by simp [U,D]
      have hUerase : U⊆S.erase x := by
        intro y hy
        refine Finset.mem_erase.mpr ⟨?_,hUS hy⟩
        intro h
        exact hxnot (h ▸ hy)
      have hlt : U.card<S.card :=
        (Finset.card_le_card hUerase).trans_lt (Finset.card_erase_lt_of_mem hx)
      obtain ⟨T,hTU,hsize,hind⟩ := ih U.card (by omega) U rfl
      have hDcount : D.card≤2*d+1 := (Finset.card_insert_le _ _).trans (by omega)
      have hcover : S=U∪D := by
        ext y
        simp only [U,Finset.mem_union,Finset.mem_sdiff]
        constructor
        · intro hy
          by_cases hdy : y∈D
          · exact Or.inr hdy
          · exact Or.inl ⟨hy,hdy⟩
        · rintro (h | h)
          · exact h.1
          · exact hDS h
      have hsized : S.card≤U.card+D.card := by
        rw [hcover]
        exact Finset.card_union_le _ _
      have hxt : x∉T := fun ht=>hxnot (hTU ht)
      refine ⟨insert x T,?_,?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hx
        · exact hUS (hTU hy)
      · rw [Finset.card_insert_of_notMem hxt,Nat.mul_add,Nat.mul_one]
        omega
      · intro u hu v hv huv hbad
        rcases Finset.mem_insert.mp hu with hux|huT
        · subst u
          rcases Finset.mem_insert.mp hv with hvx|hvT
          · exact huv hvx.symm
          · have hvU := hTU hvT
            exact (Finset.mem_sdiff.mp hvU).2
              (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hUS hvU,hbad⟩)))
        · rcases Finset.mem_insert.mp hv with hvx|hvT
          · subst v
            have huU := hTU huT
            have hs : SymAdj out x u := ⟨hbad.1.symm,hbad.2.symm⟩
            exact (Finset.mem_sdiff.mp huU).2
              (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hUS huU,hs⟩)))
          · exact hind u huT v hvT huv hbad

/-- A missing outdegree hypothesis is a real failure, not merely a
    type mismatch: a complete cover on two points has no independent set
    of size two. -/
theorem missing_degree_guard_fails :
    ¬∃ T : Finset (Fin 2),2≤T.card ∧
      ∀ x∈T,∀ y∈T,x≠y→¬SymAdj (fun _=>Finset.univ) x y := by
  rintro ⟨T,hT,hind⟩
  have he : T=(Finset.univ : Finset (Fin 2)) :=
    Finset.eq_of_subset_of_card_le (fun x _=>Finset.mem_univ x) (by simpa using hT)
  subst T
  exact hind 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
    ⟨by decide,Or.inl (Finset.mem_univ _)⟩

#print axioms sum_neighbors_le
#print axioms exists_low_neighbor
#print axioms sparse_independent
#print axioms missing_degree_guard_fails
end
end WildRamseySparse
