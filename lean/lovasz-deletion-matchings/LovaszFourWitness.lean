import LovaszMatching
namespace LovaszMin
open Classical

/-- Four tests, using the already kernel-verified Graph and Matching.
The finite witness is independent of the unresolved eleven-vertex case. -/
def AdmissibleT {n t : Nat} (g : Graph n) (ds : Fin t → Option (Fin n)) : Prop :=
  ∀ i, Perfect g (ds i)
def MinimalT {n t : Nat} (g : Graph n) (ds : Fin t → Option (Fin n)) : Prop :=
  ∀ u v, g.adj u v = true → ∃ i, ¬ Perfect (removeEdge g u v) (ds i)

theorem chosen_matchings_coverT {n t : Nat} {g : Graph n} {ds : Fin t → Option (Fin n)}
    (hmin : MinimalT g ds) (ms : Fin t → Fin n → Fin n)
    (hm : ∀ i, Matching g (ds i) (ms i)) (a b : Fin n) (he : g.adj a b=true) :
    ∃ i, ms i a=b ∨ ms i b=a := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,hi⟩ := hmin a b he
  exact hi ⟨ms i, matching_survives (hm i)
    (fun h => hn ⟨i,Or.inl h⟩) (fun h => hn ⟨i,Or.inr h⟩)⟩

theorem fin13Cases (P : Fin 13 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) : ∀ v, P v := by
  intro ⟨i,hi⟩
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> assumption

theorem fin4Cases (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ v, P v := by
  intro ⟨i,hi⟩
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hc with h | h | h | h <;> subst i <;> assumption

/-- Original fixed witness; two triangles 5-6-9 and 6-7-11,
with four length-two arms. -/
def E13 (u v : Fin 13) : Prop :=
  (u=1 ∧ v=4) ∨
  (u=4 ∧ v=7) ∨
  (u=7 ∧ v=11) ∨
  (u=5 ∧ v=8) ∨
  (u=5 ∧ v=9) ∨
  (u=2 ∧ v=10) ∨
  (u=9 ∧ v=10) ∨
  (u=6 ∧ v=11) ∨
  (u=6 ∧ v=7) ∨
  (u=6 ∧ v=9) ∨
  (u=11 ∧ v=12) ∨
  (u=3 ∧ v=8) ∨
  (u=0 ∧ v=12) ∨
  (u=5 ∧ v=6)
instance (u v : Fin 13) : Decidable (E13 u v) := by
  unfold E13
  infer_instance
def raw13 (u v : Fin 13) : Bool := decide (E13 u v)
def g13 : Graph 13 where
  adj u v := raw13 u v || raw13 v u
  symm u v := Bool.or_comm _ _
  loopless := fin13Cases (fun u => (raw13 u u || raw13 u u) = false)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def marks4 (i : Fin 4) : Option (Fin 13) :=
  if i=0 then some 0 else if i=1 then some 1 else if i=2 then some 2 else some 3

def mm0 (v : Fin 13) : Fin 13 :=
  if v=0 then 0 else
  if v=1 then 4 else
  if v=2 then 10 else
  if v=3 then 8 else
  if v=4 then 1 else
  if v=5 then 9 else
  if v=6 then 7 else
  if v=7 then 6 else
  if v=8 then 3 else
  if v=9 then 5 else
  if v=10 then 2 else
  if v=11 then 12 else 11
theorem pm13_0 : Matching g13 (some 0) mm0 := by
  constructor <;> apply fin13Cases <;> decide +kernel

def mm1 (v : Fin 13) : Fin 13 :=
  if v=0 then 12 else
  if v=1 then 1 else
  if v=2 then 10 else
  if v=3 then 8 else
  if v=4 then 7 else
  if v=5 then 9 else
  if v=6 then 11 else
  if v=7 then 4 else
  if v=8 then 3 else
  if v=9 then 5 else
  if v=10 then 2 else
  if v=11 then 6 else 0
theorem pm13_1 : Matching g13 (some 1) mm1 := by
  constructor <;> apply fin13Cases <;> decide +kernel

def mm2 (v : Fin 13) : Fin 13 :=
  if v=0 then 12 else
  if v=1 then 4 else
  if v=2 then 2 else
  if v=3 then 8 else
  if v=4 then 1 else
  if v=5 then 6 else
  if v=6 then 5 else
  if v=7 then 11 else
  if v=8 then 3 else
  if v=9 then 10 else
  if v=10 then 9 else
  if v=11 then 7 else 0
theorem pm13_2 : Matching g13 (some 2) mm2 := by
  constructor <;> apply fin13Cases <;> decide +kernel

def mm3 (v : Fin 13) : Fin 13 :=
  if v=0 then 12 else
  if v=1 then 4 else
  if v=2 then 10 else
  if v=3 then 3 else
  if v=4 then 1 else
  if v=5 then 8 else
  if v=6 then 9 else
  if v=7 then 11 else
  if v=8 then 5 else
  if v=9 then 6 else
  if v=10 then 2 else
  if v=11 then 7 else 0
theorem pm13_3 : Matching g13 (some 3) mm3 := by
  constructor <;> apply fin13Cases <;> decide +kernel

theorem g13_admissible : AdmissibleT g13 marks4 := by
  apply fin4Cases
  · exact ⟨mm0,pm13_0⟩
  · exact ⟨mm1,pm13_1⟩
  · exact ⟨mm2,pm13_2⟩
  · exact ⟨mm3,pm13_3⟩

theorem g13_nonbipartite : ¬ Bipartite g13 := by
  rintro ⟨c,h⟩
  have h56 := h 5 6 (by decide +kernel)
  have h59 := h 5 9 (by decide +kernel)
  have h69 := h 6 9 (by decide +kernel)
  cases h5 : c 5 <;> cases h6 : c 6 <;> cases h9 : c 9 <;> simp_all

/-- Coordinate neighbor classes; each proof covers all 13 vertices
with kernel-checked closed Boolean facts. -/
theorem neigh13_0 (v : Fin 13) : g13.adj 0 v = true ↔ v=12 := by
  exact fin13Cases (fun w => g13.adj 0 w = true ↔ w=12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_1 (v : Fin 13) : g13.adj 1 v = true ↔ v=4 := by
  exact fin13Cases (fun w => g13.adj 1 w = true ↔ w=4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_2 (v : Fin 13) : g13.adj 2 v = true ↔ v=10 := by
  exact fin13Cases (fun w => g13.adj 2 w = true ↔ w=10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_3 (v : Fin 13) : g13.adj 3 v = true ↔ v=8 := by
  exact fin13Cases (fun w => g13.adj 3 w = true ↔ w=8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_4 (v : Fin 13) : g13.adj 4 v = true ↔ v=1 ∨ v=7 := by
  exact fin13Cases (fun w => g13.adj 4 w = true ↔ w=1 ∨ w=7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_5 (v : Fin 13) : g13.adj 5 v = true ↔ v=6 ∨ v=8 ∨ v=9 := by
  exact fin13Cases (fun w => g13.adj 5 w = true ↔ w=6 ∨ w=8 ∨ w=9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_6 (v : Fin 13) : g13.adj 6 v = true ↔ v=5 ∨ v=7 ∨ v=9 ∨ v=11 := by
  exact fin13Cases (fun w => g13.adj 6 w = true ↔ w=5 ∨ w=7 ∨ w=9 ∨ w=11)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_7 (v : Fin 13) : g13.adj 7 v = true ↔ v=4 ∨ v=6 ∨ v=11 := by
  exact fin13Cases (fun w => g13.adj 7 w = true ↔ w=4 ∨ w=6 ∨ w=11)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_8 (v : Fin 13) : g13.adj 8 v = true ↔ v=3 ∨ v=5 := by
  exact fin13Cases (fun w => g13.adj 8 w = true ↔ w=3 ∨ w=5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_9 (v : Fin 13) : g13.adj 9 v = true ↔ v=5 ∨ v=6 ∨ v=10 := by
  exact fin13Cases (fun w => g13.adj 9 w = true ↔ w=5 ∨ w=6 ∨ w=10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_10 (v : Fin 13) : g13.adj 10 v = true ↔ v=2 ∨ v=9 := by
  exact fin13Cases (fun w => g13.adj 10 w = true ↔ w=2 ∨ w=9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_11 (v : Fin 13) : g13.adj 11 v = true ↔ v=6 ∨ v=7 ∨ v=12 := by
  exact fin13Cases (fun w => g13.adj 11 w = true ↔ w=6 ∨ w=7 ∨ w=12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v
theorem neigh13_12 (v : Fin 13) : g13.adj 12 v = true ↔ v=0 ∨ v=11 := by
  exact fin13Cases (fun w => g13.adj 12 w = true ↔ w=0 ∨ w=11)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) v

/-- A retained vertex cannot partner with a deleted endpoint. -/
theorem blockDeleted {n} {g : Graph n} {d m} (h : Matching g d m)
    {u v : Fin n} (hu : d ≠ some u) (hv : d = some v) : m u ≠ v := by
  intro he
  exact (h.2 u hu).1 (he.symm ▸ hv)

/-- Involution protects every already matched endpoint. -/
theorem blockPartner {n} {g : Graph n} {d m} (h : Matching g d m)
    {u v p : Fin n} (hu : d ≠ some u) (hv : m v = p) (hup : u ≠ p) : m u ≠ v := by
  intro he
  have hinv := (h.2 u hu).2.1
  rw [he,hv] at hinv
  exact hup hinv.symm

theorem backwardPartner {n} {g : Graph n} {d m} (h : Matching g d m)
    {a b : Fin n} (ha : d ≠ some a) (he : m a=b) : m b=a := by
  have hi := (h.2 a ha).2.1
  simpa [he] using hi

/-- Forced six matching edges for deletion 0. No SAT/externally trusted proof. -/
theorem force13_0 (m : Fin 13 → Fin 13) (h : Matching g13 (some 0) m) :
  m 1=4 ∧ m 2=10 ∧ m 3=8 ∧ m 12=11 ∧ m 7=6 ∧ m 5=9 := by
  have m1 : m 1=4 := by
    exact (neigh13_1 (m 1)).mp ((h.2 1 (by decide)).2.2)
  have m4 : m 4=1 := backwardPartner h (by decide) m1
  have m2 : m 2=10 := by
    exact (neigh13_2 (m 2)).mp ((h.2 2 (by decide)).2.2)
  have m10 : m 10=2 := backwardPartner h (by decide) m2
  have m3 : m 3=8 := by
    exact (neigh13_3 (m 3)).mp ((h.2 3 (by decide)).2.2)
  have m8 : m 8=3 := backwardPartner h (by decide) m3
  have m12 : m 12=11 := by
    rcases (neigh13_12 (m 12)).mp ((h.2 12 (by decide)).2.2) with he | he
    · exact False.elim (blockDeleted h (by decide) (by decide) he)
    · exact he
  have m11 : m 11=12 := backwardPartner h (by decide) m12
  have m7 : m 7=6 := by
    rcases (neigh13_7 (m 7)).mp ((h.2 7 (by decide)).2.2) with he | he | he
    · exact False.elim (blockPartner h (by decide) m4 (by decide) he)
    · exact he
    · exact False.elim (blockPartner h (by decide) m11 (by decide) he)
  have m6 : m 6=7 := backwardPartner h (by decide) m7
  have m5 : m 5=9 := by
    rcases (neigh13_5 (m 5)).mp ((h.2 5 (by decide)).2.2) with he | he | he
    · exact False.elim (blockPartner h (by decide) m6 (by decide) he)
    · exact False.elim (blockPartner h (by decide) m8 (by decide) he)
    · exact he
  have m9 : m 9=5 := backwardPartner h (by decide) m5
  exact ⟨m1,m2,m3,m12,m7,m5⟩

/-- Forced six matching edges for deletion 1. No SAT/externally trusted proof. -/
theorem force13_1 (m : Fin 13 → Fin 13) (h : Matching g13 (some 1) m) :
  m 0=12 ∧ m 2=10 ∧ m 3=8 ∧ m 4=7 ∧ m 11=6 ∧ m 5=9 := by
  have m0 : m 0=12 := by
    exact (neigh13_0 (m 0)).mp ((h.2 0 (by decide)).2.2)
  have m12 : m 12=0 := backwardPartner h (by decide) m0
  have m2 : m 2=10 := by
    exact (neigh13_2 (m 2)).mp ((h.2 2 (by decide)).2.2)
  have m10 : m 10=2 := backwardPartner h (by decide) m2
  have m3 : m 3=8 := by
    exact (neigh13_3 (m 3)).mp ((h.2 3 (by decide)).2.2)
  have m8 : m 8=3 := backwardPartner h (by decide) m3
  have m4 : m 4=7 := by
    rcases (neigh13_4 (m 4)).mp ((h.2 4 (by decide)).2.2) with he | he
    · exact False.elim (blockDeleted h (by decide) (by decide) he)
    · exact he
  have m7 : m 7=4 := backwardPartner h (by decide) m4
  have m11 : m 11=6 := by
    rcases (neigh13_11 (m 11)).mp ((h.2 11 (by decide)).2.2) with he | he | he
    · exact he
    · exact False.elim (blockPartner h (by decide) m7 (by decide) he)
    · exact False.elim (blockPartner h (by decide) m12 (by decide) he)
  have m6 : m 6=11 := backwardPartner h (by decide) m11
  have m5 : m 5=9 := by
    rcases (neigh13_5 (m 5)).mp ((h.2 5 (by decide)).2.2) with he | he | he
    · exact False.elim (blockPartner h (by decide) m6 (by decide) he)
    · exact False.elim (blockPartner h (by decide) m8 (by decide) he)
    · exact he
  have m9 : m 9=5 := backwardPartner h (by decide) m5
  exact ⟨m0,m2,m3,m4,m11,m5⟩

/-- Forced six matching edges for deletion 2. No SAT/externally trusted proof. -/
theorem force13_2 (m : Fin 13 → Fin 13) (h : Matching g13 (some 2) m) :
  m 0=12 ∧ m 1=4 ∧ m 3=8 ∧ m 10=9 ∧ m 5=6 ∧ m 7=11 := by
  have m0 : m 0=12 := by
    exact (neigh13_0 (m 0)).mp ((h.2 0 (by decide)).2.2)
  have m12 : m 12=0 := backwardPartner h (by decide) m0
  have m1 : m 1=4 := by
    exact (neigh13_1 (m 1)).mp ((h.2 1 (by decide)).2.2)
  have m4 : m 4=1 := backwardPartner h (by decide) m1
  have m3 : m 3=8 := by
    exact (neigh13_3 (m 3)).mp ((h.2 3 (by decide)).2.2)
  have m8 : m 8=3 := backwardPartner h (by decide) m3
  have m10 : m 10=9 := by
    rcases (neigh13_10 (m 10)).mp ((h.2 10 (by decide)).2.2) with he | he
    · exact False.elim (blockDeleted h (by decide) (by decide) he)
    · exact he
  have m9 : m 9=10 := backwardPartner h (by decide) m10
  have m5 : m 5=6 := by
    rcases (neigh13_5 (m 5)).mp ((h.2 5 (by decide)).2.2) with he | he | he
    · exact he
    · exact False.elim (blockPartner h (by decide) m8 (by decide) he)
    · exact False.elim (blockPartner h (by decide) m9 (by decide) he)
  have m6 : m 6=5 := backwardPartner h (by decide) m5
  have m7 : m 7=11 := by
    rcases (neigh13_7 (m 7)).mp ((h.2 7 (by decide)).2.2) with he | he | he
    · exact False.elim (blockPartner h (by decide) m4 (by decide) he)
    · exact False.elim (blockPartner h (by decide) m6 (by decide) he)
    · exact he
  have m11 : m 11=7 := backwardPartner h (by decide) m7
  exact ⟨m0,m1,m3,m10,m5,m7⟩

/-- Forced six matching edges for deletion 3. No SAT/externally trusted proof. -/
theorem force13_3 (m : Fin 13 → Fin 13) (h : Matching g13 (some 3) m) :
  m 0=12 ∧ m 1=4 ∧ m 2=10 ∧ m 8=5 ∧ m 9=6 ∧ m 7=11 := by
  have m0 : m 0=12 := by
    exact (neigh13_0 (m 0)).mp ((h.2 0 (by decide)).2.2)
  have m12 : m 12=0 := backwardPartner h (by decide) m0
  have m1 : m 1=4 := by
    exact (neigh13_1 (m 1)).mp ((h.2 1 (by decide)).2.2)
  have m4 : m 4=1 := backwardPartner h (by decide) m1
  have m2 : m 2=10 := by
    exact (neigh13_2 (m 2)).mp ((h.2 2 (by decide)).2.2)
  have m10 : m 10=2 := backwardPartner h (by decide) m2
  have m8 : m 8=5 := by
    rcases (neigh13_8 (m 8)).mp ((h.2 8 (by decide)).2.2) with he | he
    · exact False.elim (blockDeleted h (by decide) (by decide) he)
    · exact he
  have m5 : m 5=8 := backwardPartner h (by decide) m8
  have m9 : m 9=6 := by
    rcases (neigh13_9 (m 9)).mp ((h.2 9 (by decide)).2.2) with he | he | he
    · exact False.elim (blockPartner h (by decide) m5 (by decide) he)
    · exact he
    · exact False.elim (blockPartner h (by decide) m10 (by decide) he)
  have m6 : m 6=9 := backwardPartner h (by decide) m9
  have m7 : m 7=11 := by
    rcases (neigh13_7 (m 7)).mp ((h.2 7 (by decide)).2.2) with he | he | he
    · exact False.elim (blockPartner h (by decide) m4 (by decide) he)
    · exact False.elim (blockPartner h (by decide) m6 (by decide) he)
    · exact he
  have m11 : m 11=7 := backwardPartner h (by decide) m7
  exact ⟨m0,m1,m2,m8,m9,m7⟩

/-- Each present edge has an explicit deletion for which every
perfect matching uses it; forced_remove was previously kernel verified. -/
theorem g13_minimal : MinimalT g13 marks4 := by
  intro u v he
  have hh : E13 u v ∨ E13 v u := by simpa [g13,raw13] using he
  rcases hh with hh | hh
  · rcases hh with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_0 m hm).1)⟩
    · subst u; subst v
      exact ⟨1, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_1 m hm).2.2.2.1)⟩
    · subst u; subst v
      exact ⟨2, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_2 m hm).2.2.2.2.2)⟩
    · subst u; subst v
      exact ⟨3, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_3 m hm).2.2.2.1)⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_0 m hm).2.2.2.2.2)⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_0 m hm).2.1)⟩
    · subst u; subst v
      exact ⟨2, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_2 m hm).2.2.2.1)⟩
    · subst u; subst v
      exact ⟨1, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_1 m hm).2.2.2.2.1)⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_0 m hm).2.2.2.2.1)⟩
    · subst u; subst v
      exact ⟨3, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_3 m hm).2.2.2.2.1)⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_0 m hm).2.2.2.1)⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_0 m hm).2.2.1)⟩
    · subst u; subst v
      exact ⟨1, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_1 m hm).1)⟩
    · subst u; subst v
      exact ⟨2, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_2 m hm).2.2.2.2.1)⟩
  · rcases hh with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_0 m hm).1)⟩
    · subst u; subst v
      exact ⟨1, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_1 m hm).2.2.2.1)⟩
    · subst u; subst v
      exact ⟨2, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_2 m hm).2.2.2.2.2)⟩
    · subst u; subst v
      exact ⟨3, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_3 m hm).2.2.2.1)⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_0 m hm).2.2.2.2.2)⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_0 m hm).2.1)⟩
    · subst u; subst v
      exact ⟨2, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_2 m hm).2.2.2.1)⟩
    · subst u; subst v
      exact ⟨1, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_1 m hm).2.2.2.2.1)⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_0 m hm).2.2.2.2.1)⟩
    · subst u; subst v
      exact ⟨3, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_3 m hm).2.2.2.2.1)⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inl (force13_0 m hm).2.2.2.1)⟩
    · subst u; subst v
      exact ⟨0, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_0 m hm).2.2.1)⟩
    · subst u; subst v
      exact ⟨1, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_1 m hm).1)⟩
    · subst u; subst v
      exact ⟨2, forced_remove (by decide) (by decide)
        (fun m hm => Or.inr (force13_2 m hm).2.2.2.2.1)⟩

/-- Exact five high-degree vertices in the fixed witness. -/
theorem g13_high_degree :
    3 ≤ degree g13 5 ∧ 3 ≤ degree g13 6 ∧ 3 ≤ degree g13 7 ∧
    3 ≤ degree g13 9 ∧ 3 ≤ degree g13 11 := by decide +kernel

noncomputable section
def nativeMarks4 (i : Fin 4) : Finset (Fin 13) :=
  match marks4 i with
  | none => ∅
  | some x => {x}

theorem nativeMarks4_card (i : Fin 4) : (nativeMarks4 i).card ≤ 1 := by
  unfold nativeMarks4
  cases marks4 i <;> simp

theorem nativeMarks4_mem (i : Fin 4) (v : Fin 13) :
    v ∈ nativeMarks4 i ↔ marks4 i = some ((Equiv.refl (Fin 13)) v) := by
  unfold nativeMarks4
  cases marks4 i <;> simp [eq_comm]

/-- Native Mathlib matching version of the exact r=1,t=4 violation.
Only an upper bound on minimal counterexample size, NOT minimum 13. -/
theorem matching_thirteen_count :
    ∃ (G : SimpleGraph (Fin 13)) (Z : Fin 4 → Finset (Fin 13)),
      (∀ i, (Z i).card ≤ 1) ∧
      (∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set (Fin 13))ᶜ ∧ M.IsMatching) ∧
      (∀ a b, G.Adj a b → ∃ i,
        ¬ ∃ M : (nativeRemove G a b).Subgraph,
          M.verts = (↑(Z i) : Set (Fin 13))ᶜ ∧ M.IsMatching) ∧
      ¬NativeBipartite G ∧
      4 < (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card := by
  let e := Equiv.refl (Fin 13)
  let G := decode g13
  have he : encode e G = g13 := encode_decode g13
  refine ⟨G,nativeMarks4,nativeMarks4_card,?_,?_,?_,?_⟩
  · intro i
    apply (nativePerfect_iff_subgraphMatching G (nativeMarks4 i)).mp
    apply (pairing_transport e G (nativeMarks4 i) (marks4 i) (nativeMarks4_mem i)).mpr
    rw [he]
    exact g13_admissible i
  · intro a b hab
    have ha : g13.adj a b=true := by
      rw [← he]
      exact (encode_adj e G a b).mpr hab
    obtain ⟨i,hi⟩ := g13_minimal a b ha
    refine ⟨i,?_⟩
    intro hp
    apply hi
    have hp' := (nativePerfect_iff_subgraphMatching _ _).mpr hp
    have ht := (pairing_transport e (nativeRemove G a b) (nativeMarks4 i)
      (marks4 i) (nativeMarks4_mem i)).mp hp'
    rw [encode_remove,he] at ht
    exact ht
  · intro h
    apply g13_nonbipartite
    simpa [he] using (bipartite_transport e G).mp h
  · have hdeg (v : Fin 13) : G.degree v = degree g13 v := by
      rw [← nativeDegree_eq_mathlib]
      have hh := degree_transport e G v
      simpa [he, e] using hh.symm
    let S : Finset (Fin 13) := {5,6,7,9,11}
    have hs : S ⊆ Finset.univ.filter (fun v => 3 ≤ G.degree v) := by
      intro v hv
      have hh : v=5 ∨ v=6 ∨ v=7 ∨ v=9 ∨ v=11 := by simpa [S] using hv
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _,?_⟩
      rw [hdeg]
      rcases hh with h | h | h | h | h <;> subst v
      · exact g13_high_degree.1
      · exact g13_high_degree.2.1
      · exact g13_high_degree.2.2.1
      · exact g13_high_degree.2.2.2.1
      · exact g13_high_degree.2.2.2.2
    have hc : S.card=5 := by decide +kernel
    have hl := Finset.card_le_card hs
    omega

#check matching_thirteen_count
#print axioms chosen_matchings_coverT
#print axioms g13_admissible
#print axioms g13_minimal
#print axioms g13_nonbipartite
#print axioms matching_thirteen_count
end
end LovaszMin
