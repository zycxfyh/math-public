import FCSullivanGraphStrongOrder
namespace FCSullivanGraph
open FCSullivanLocal

-- A cycle with one pure sending and one pure receiving vertex.
-- This checks the actual directed reachability orientation and shows
-- the strong-connectivity condition cannot be silently dropped.
def layered9 : Digraph (Fin 9) :=
  ⟨fun i j => (i.val<7 ∧ j.val<7 ∧ (i.val+1)%7=j.val) ∨
    (i.val=7 ∧ j.val<7) ∨ (i.val<7 ∧ j.val=8)⟩
def fixtureLevel (i : Fin 9) : Nat :=
  if i.val=7 then 0 else if i.val=8 then 2 else 1

def fixtureCycle (i : Fin 7) : Fin 9 :=
  ⟨i.val,by have hi := i.isLt; omega⟩

theorem fixture_sending_level : graphLevel layered9 fixtureCycle 7 = 0 := by
  classical
  have hx : ¬ ∃ i, (7 : Fin 9)=fixtureCycle i := by
    rintro ⟨i,hi⟩
    have he := congrArg Fin.val hi
    change 7=i.val at he
    have hlt := i.isLt
    omega
  have hn : ∀ i, ¬ layered9.Adj (fixtureCycle i) 7 := by
    intro i he
    change (i.val<7 ∧ 7<7 ∧ (i.val+1)%7=7) ∨
      (i.val=7 ∧ 7<7) ∨ (i.val<7 ∧ 7=8) at he
    omega
  simp [graphLevel,hx,hn]

theorem fixture_receiving_level : graphLevel layered9 fixtureCycle 8 = 2 := by
  classical
  have hx : ¬ ∃ i, (8 : Fin 9)=fixtureCycle i := by
    rintro ⟨i,hi⟩
    have he := congrArg Fin.val hi
    change 8=i.val at he
    have hlt := i.isLt
    omega
  have hi : ¬ ∀ i, ¬ layered9.Adj (fixtureCycle i) 8 := by
    intro hn
    exact hn 0 (Or.inr (Or.inr ⟨by decide,rfl⟩))
  have ho : ∀ i, ¬ layered9.Adj 8 (fixtureCycle i) := by
    intro i he
    change (8<7 ∧ i.val<7 ∧ (8+1)%7=i.val) ∨
      (8=7 ∧ i.val<7) ∨ (8<7 ∧ i.val=8) at he
    omega
  simp [graphLevel,hx,hi,ho]

theorem fixture_mono : ∀ i j, layered9.Adj i j → fixtureLevel i ≤ fixtureLevel j := by
  change ∀ i j : Fin 9, ((i.val<7 ∧ j.val<7 ∧ (i.val+1)%7=j.val) ∨
    (i.val=7 ∧ j.val<7) ∨ (i.val<7 ∧ j.val=8)) → fixtureLevel i ≤ fixtureLevel j
  decide +kernel

theorem fixture_path_forward : Relation.ReflTransGen layered9.Adj 7 8 := by
  have h1 : layered9.Adj 7 0 := Or.inr (Or.inl ⟨rfl,by decide⟩)
  have h2 : layered9.Adj 0 8 := Or.inr (Or.inr ⟨by decide,rfl⟩)
  exact (Relation.ReflTransGen.refl.tail h1).tail h2

theorem fixture_no_backward : ¬ Relation.ReflTransGen layered9.Adj 8 7 := by
  intro h
  have hh := reach_level_mono layered9.Adj fixtureLevel fixture_mono h
  change (2:Nat) ≤ 0 at hh
  omega

theorem fixture_order_large : ¬ Fintype.card (Fin 9) ≤ 6+2 := by
  rw [Fintype.card_fin]
  decide +kernel

#print axioms cycle_level_one
#print axioms graph_level_cases
#print axioms mixed_forces_shorter
#print axioms graph_level_mono
#print axioms cycle_mutual_reach_middle
#print axioms strong_cycle_order_bound
#print axioms original_strong_order_bound
#print axioms fixture_sending_level
#print axioms fixture_receiving_level
#print axioms fixture_mono
#print axioms fixture_path_forward
#print axioms fixture_no_backward
#print axioms fixture_order_large
end FCSullivanGraph
