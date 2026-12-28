import LovaszFoundation
namespace LovaszMin
theorem fin7Cases (P : Fin 7 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ v, P v := by
  intro ⟨i, hi⟩
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hc with h | h | h | h | h | h | h <;> subst i <;> assumption

theorem fin3Cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ v, P v := by
  intro ⟨i, hi⟩
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hc with h | h | h <;> subst i <;> assumption

def raw7 (u v : Fin 7) : Bool := decide (
  (u = 0 ∧ v = 6) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨
  (u = 2 ∧ v = 5) ∨ (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 5))

def g7 : Graph 7 where
  adj u v := raw7 u v || raw7 v u
  symm u v := Bool.or_comm _ _
  loopless := fin7Cases _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

def marks (i : Fin 3) : Option (Fin 7) :=
  if i = 0 then some 0 else if i = 1 then some 1 else some 2

def m0 (v : Fin 7) : Fin 7 :=
  if v = 0 then 0 else if v = 1 then 4 else if v = 2 then 5 else
  if v = 3 then 6 else if v = 4 then 1 else if v = 5 then 2 else 3
def m1 (v : Fin 7) : Fin 7 :=
  if v = 0 then 6 else if v = 1 then 1 else if v = 2 then 5 else
  if v = 3 then 4 else if v = 4 then 3 else if v = 5 then 2 else 0
def m2 (v : Fin 7) : Fin 7 :=
  if v = 0 then 6 else if v = 1 then 3 else if v = 2 then 2 else
  if v = 3 then 1 else if v = 4 then 5 else if v = 5 then 4 else 0

theorem pm0 : Matching g7 (some 0) m0 := by
  constructor <;> apply fin7Cases <;> decide
theorem pm1 : Matching g7 (some 1) m1 := by
  constructor <;> apply fin7Cases <;> decide
theorem pm2 : Matching g7 (some 2) m2 := by
  constructor <;> apply fin7Cases <;> decide

theorem g7_admissible : Admissible g7 marks := by
  apply fin3Cases
  · exact ⟨m0, pm0⟩
  · exact ⟨m1, pm1⟩
  · exact ⟨m2, pm2⟩

theorem g7_nonbipartite : ¬ Bipartite g7 := by
  rintro ⟨c,h⟩
  have h13 := h 1 3 (by decide)
  have h14 := h 1 4 (by decide)
  have h34 := h 3 4 (by decide)
  cases h1 : c 1 <;> cases h3 : c 3 <;> cases h4 : c 4 <;> simp_all

theorem g7_violates : Violates g7 :=
  ⟨3,4,by decide,by decide,by decide⟩

#print axioms g7_admissible
#print axioms g7_nonbipartite
#print axioms g7_violates
end LovaszMin
