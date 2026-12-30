import P111CellRollback

namespace P111BinaryFlip.Audit
open Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

abbrev V := Fin 2 × Fin 4
abbrev E := V

def graph : LooplessGraph V E where
  src := id
  tgt := fun e => (e.1,e.2+1)
  loopless := by
    intro e he
    have h := congrArg Prod.snd he
    change e.2 = e.2+1 at h
    rcases e with ⟨i,j⟩
    fin_cases j <;> norm_num at h

def X : Finset E := Finset.univ.filter fun e => e.2.val % 2 = 1
def M : Finset E := Finset.univ.filter fun e => e.2.val % 2 = 0
def cost (e : E) : ℚ := if e.2.val = 1 then 1 else 0

abbrev B := Fin 2 → ZMod 2
def unit (i : Fin 2) : B := fun j => if j = i then 1 else 0
def label (e : E) : B := if e.2.val = 1 then unit e.1 else 0
def F : Finset B := {0, unit 0, unit 1}
def cell (v : V) : Fin 2 := v.1
def S : Finset (Fin 2) := Finset.univ

-- Explicit unfolding keeps the finite computation constructive.
instance perfectDec (Y : Finset E) : Decidable (Perfect graph Y) :=
  inferInstanceAs (Decidable (∀ v : V, (incident graph v Y).card = 1))

theorem perfect_both : Perfect graph X ∧ Perfect graph M := by decide
theorem forbidden_card : F.card = 3 := by decide
theorem allowed_expensive : (∑ e ∈ X, label e) ∉ F := by decide
theorem X_explicit : X = {(0,1),(0,3),(1,1),(1,3)} := by decide
theorem M_explicit : M = {(0,0),(0,2),(1,0),(1,2)} := by decide
theorem ordinary_cheap : (∑ e ∈ M, cost e) = 0 := by
  rw [M_explicit]
  norm_num [cost, Finset.sum_insert]
theorem unique_allowed :
    ∀ Y : Finset E, Perfect graph Y →
      (∑ e ∈ Y, label e) ∉ F → Y = X := by decide
theorem costly_expensive : (∑ e ∈ X, cost e) = 2 := by
  rw [X_explicit]
  norm_num [cost, Finset.sum_insert]
  norm_cast

theorem closed_X : closed graph cell X := by
  change ∀ e ∈ X, cell (graph.src e) = cell (graph.tgt e)
  decide
theorem closed_M : closed graph cell M := by
  change ∀ e ∈ M, cell (graph.src e) = cell (graph.tgt e)
  decide
theorem negative_gains : ∀ j ∈ S, gain graph cell cost X M j < 0 := by
  intro j hj
  fin_cases j <;> norm_num [gain, X_explicit, M_explicit, graph, cell, cost, Finset.filter_insert, Finset.sum_insert] <;> norm_cast
theorem binary_gains :
    ∀ j ∈ S, gain graph cell label X M j + gain graph cell label X M j = 0 := by decide

theorem concrete_consumer : 2 ^ S.card ≤ F.card + 1 := by
  apply strict_cell_proximity graph cell X M S label cost F
    perfect_both.1 perfect_both.2 closed_X closed_M allowed_expensive
  · intro Y hy ha
    rw [unique_allowed Y hy ha]
  · exact negative_gains
  · exact binary_gains

theorem sharp_example :
    2 ^ S.card = F.card + 1 := by decide

-- Same original graph, repeated one-valued change over ZMod 4.
def badLabel (e : E) : ZMod 4 := if e.2.val = 1 then 1 else 0
def badF : Finset (ZMod 4) := {0,1}

theorem bad_unique_allowed :
    ∀ Y : Finset E, Perfect graph Y →
      (∑ e ∈ Y, badLabel e) ∉ badF → Y = X := by decide
theorem bad_rollback_gains :
    ∀ j ∈ S, gain graph cell badLabel X M j = -1 := by decide
theorem bad_card_control : ¬ (2 ^ S.card ≤ badF.card + 1) := by decide
theorem bad_two_torsion_control :
    ¬ (∀ j ∈ S, gain graph cell badLabel X M j +
       gain graph cell badLabel X M j = 0) := by decide

#print axioms binary_cube_bound
#print axioms incident_rollback
#print axioms rollback_perfect
#print axioms rollback_sum
#print axioms strict_cell_proximity
#print axioms lex_cell_proximity
#print axioms concrete_consumer
#print axioms unique_allowed
#print axioms bad_unique_allowed
#print axioms bad_card_control

end P111BinaryFlip.Audit

