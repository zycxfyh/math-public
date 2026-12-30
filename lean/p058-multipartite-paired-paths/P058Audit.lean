import P058Criterion

namespace P058.Audit
open P058

/-- Three independent failures, one per criterion. Embeddings encode concrete distinct endpoints. -/
def c1 (v : Fin 5) : Fin 3 := if v.val = 0 then 0 else if v.val ≤ 2 then 1 else 2
def e1 : Fin 2 × Bool ↪ Fin 5 where
  toFun x := ⟨2*x.1.val + (if x.2 then 1 else 0) + 1, by
    have h := x.1.isLt
    cases x.2 <;> simp <;> omega⟩
  inj' := by
    rintro ⟨i,b⟩ ⟨j,d⟩ h
    have hv := congrArg Fin.val h
    change 2*i.val + (if b then 1 else 0) + 1 =
      2*j.val + (if d then 1 else 0) + 1 at hv
    cases b <;> cases d <;> simp at hv <;> (try omega) <;>
      exact Prod.ext (Fin.ext (by omega)) rfl

def c2 (v : Fin 7) : Fin 5 := if h : v.val < 4 then ⟨v.val, by omega⟩ else 4
def e2 : Fin 3 × Bool ↪ Fin 7 where
  toFun x := ⟨2*x.1.val + (if x.2 then 1 else 0), by
    have h := x.1.isLt
    cases x.2 <;> simp <;> omega⟩
  inj' := by
    rintro ⟨i,b⟩ ⟨j,d⟩ h
    have hv := congrArg Fin.val h
    change 2*i.val + (if b then 1 else 0) =
      2*j.val + (if d then 1 else 0) at hv
    cases b <;> cases d <;> simp at hv <;> (try omega) <;>
      exact Prod.ext (Fin.ext (by omega)) rfl

def c3 (v : Fin 3) : Fin 2 := if v.val = 0 then 0 else 1
def e3 : Fin 1 × Bool ↪ Fin 3 where
  toFun x := if x.2 then 1 else 0
  inj' := by
    rintro ⟨i,b⟩ ⟨j,d⟩ h
    have hij : i = j := Subsingleton.elim _ _
    subst j
    cases b <;> cases d <;> simp at h ⊢

theorem condition1_independent :
    ¬ (Fintype.card (Demand c1 e1) ≤ (unused e1).card) ∧
    (∀ k, (Finset.univ.filter (fun i : Demand c1 e1 => demandColor c1 e1 i = k)).card ≤
      ((unused e1).filter (fun v => c1 v ≠ k)).card) ∧
    (∀ k, 2 * colorCard c1 k (Finset.univ : Finset (Fin 5)) + 2 ≤
      5 + endpointCount c1 (start e1) (finish e1) k) := by decide

theorem condition2_independent :
    Fintype.card (Demand c2 e2) ≤ (unused e2).card ∧
    ¬ (∀ k, (Finset.univ.filter (fun i : Demand c2 e2 => demandColor c2 e2 i = k)).card ≤
      ((unused e2).filter (fun v => c2 v ≠ k)).card) ∧
    (∀ k, 2 * colorCard c2 k (Finset.univ : Finset (Fin 7)) + 3 ≤
      7 + endpointCount c2 (start e2) (finish e2) k) := by decide

theorem condition3_independent :
    Fintype.card (Demand c3 e3) ≤ (unused e3).card ∧
    (∀ k, (Finset.univ.filter (fun i : Demand c3 e3 => demandColor c3 e3 i = k)).card ≤
      ((unused e3).filter (fun v => c3 v ≠ k)).card) ∧
    ¬ (∀ k, 2 * colorCard c3 k (Finset.univ : Finset (Fin 3)) + 1 ≤
      3 + endpointCount c3 (start e3) (finish e3) k) := by decide

theorem no_cover1 : ¬ Cover c1 e1 := by
  intro h
  exact condition1_independent.1 (necessary c1 e1 h).1

theorem no_cover2 : ¬ Cover c2 e2 := by
  intro h
  exact condition2_independent.2.1 (necessary c2 e2 h).2.1

theorem no_cover3 : ¬ Cover c3 e3 := by
  intro h
  exact condition3_independent.2.2 (by simpa using (necessary c3 e3 h).2.2)

#print axioms P058.cover_iff
#print axioms no_cover1
#print axioms no_cover2
#print axioms no_cover3

end P058.Audit
