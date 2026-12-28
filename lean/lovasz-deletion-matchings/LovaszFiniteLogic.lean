import LovaszMinimal
namespace LovaszMin

/-- Enumerate pair partitions by matching the first remaining label with
each other remaining label; only the finite enumeration is computational. -/
def pairings {n : Nat} (l : List (Fin n)) : List (List (Fin n × Fin n)) :=
  match l with
  | [] => [[]]
  | a :: t => t.attach.flatMap fun b =>
      (pairings (t.erase b.val)).map fun q => (a,b.val) :: q
termination_by l.length
decreasing_by
  have h := List.length_erase_of_mem b.property
  simp
  omega

def respects {n : Nat} (m : Fin n → Fin n) (l : List (Fin n × Fin n)) : Prop :=
  ∀ a b, (a,b) ∈ l → m a = b ∧ m b = a

def Covers {n : Nat} (l : List (Fin n)) (q : List (Fin n × Fin n)) : Prop :=
  ∀ w, w ∈ l → ∃ a b, (a,b) ∈ q ∧ (w = a ∨ w = b)

/-- Completeness: every fixed-point-free involution on a duplicate-free
finite list has one of the actual generated pair partitions. -/
theorem pairings_complete {n : Nat} (m : Fin n → Fin n) (l : List (Fin n))
    (nd : l.Nodup)
    (h : ∀ u, u ∈ l → m u ∈ l ∧ m u ≠ u ∧ m (m u) = u) :
    ∃ q, q ∈ pairings l ∧ respects m q ∧ Covers l q := by
  cases hlt : l with
  | nil =>
    exact ⟨[], by simp [pairings], by simp [respects], by simp [Covers]⟩
  | cons a t =>
    rw [hlt] at nd h
    have ha := h a (by simp)
    have htnd := (List.nodup_cons.mp nd).2
    have haNot := (List.nodup_cons.mp nd).1
    let b := m a
    have hba : b ≠ a := ha.2.1
    have hmb : m b = a := ha.2.2
    have hb : b ∈ t := by
      have hh := List.mem_cons.mp ha.1
      exact hh.resolve_left hba
    have hrec : ∀ u, u ∈ t.erase b → m u ∈ t.erase b ∧ m u ≠ u ∧ m (m u) = u := by
      intro u hu
      have hu' := (List.Nodup.mem_erase_iff htnd).mp hu
      have hv := h u (List.mem_cons_of_mem a hu'.2)
      have hua : u ≠ a := fun he => haNot (he ▸ hu'.2)
      have hmua : m u ≠ a := by
        intro he
        have hh := hv.2.2
        rw [he] at hh
        exact hu'.1 hh.symm
      have hmub : m u ≠ b := by
        intro he
        have hh := hv.2.2
        rw [he, hmb] at hh
        exact hua hh.symm
      exact ⟨(List.Nodup.mem_erase_iff htnd).mpr ⟨hmub, (List.mem_cons.mp hv.1).resolve_left hmua⟩,
        hv.2.1,hv.2.2⟩
    obtain ⟨q, hq, hres, hcov⟩ :=
      pairings_complete m (t.erase b) (htnd.erase b) hrec
    refine ⟨(a,b)::q, ?_, ?_, ?_⟩
    · rw [pairings]
      apply List.mem_flatMap.mpr
      exact ⟨⟨b,hb⟩, List.mem_attach _ _, List.mem_map.mpr ⟨q,hq,rfl⟩⟩
    · intro x y hxy
      rcases List.mem_cons.mp hxy with he | he
      · cases he
        exact ⟨rfl,hmb⟩
      · exact hres x y he
    · intro w hw
      rcases List.mem_cons.mp hw with he | hw
      · exact ⟨a,b,by simp,Or.inl he⟩
      · by_cases he : w = b
        · exact ⟨a,b,by simp,Or.inr he⟩
        · obtain ⟨x,y,hxy,hd⟩ := hcov w ((List.Nodup.mem_erase_iff htnd).mpr ⟨he,hw⟩)
          exact ⟨x,y,List.mem_cons_of_mem _ hxy,hd⟩
termination_by l.length
decreasing_by
  simp [hlt]
  exact Nat.lt_succ_of_le List.length_erase_le

def fromPairs {n : Nat} (q : List (Fin n × Fin n)) (w : Fin n) : Fin n :=
  match q with
  | [] => w
  | (a,b) :: t => if w = a then b else if w = b then a else fromPairs t w

theorem fromPairs_agrees {n} (m : Fin n → Fin n) (q : List (Fin n × Fin n)) (w : Fin n)
    (hr : respects m q) (hc : ∃ a b, (a,b) ∈ q ∧ (w = a ∨ w = b)) :
    fromPairs q w = m w := by
  induction q with
  | nil => simp at hc
  | cons h t ih =>
    rcases h with ⟨a,b⟩
    have hh := hr a b (by simp)
    by_cases ha : w = a
    · simp [fromPairs,ha,hh.1]
    · by_cases hb : w = b
      · simp [fromPairs,ha,hb,hh.2]
      · simp only [fromPairs,if_neg ha,if_neg hb]
        apply ih
        · intro x y hx
          exact hr x y (List.mem_cons_of_mem _ hx)
        · obtain ⟨x,y,hxy,hw⟩ := hc
          rcases List.mem_cons.mp hxy with he | he
          · cases he
            exact False.elim (hw.elim ha hb)
          · exact ⟨x,y,he,hw⟩

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj he
  rw [List.getElem_finRange, List.getElem_finRange] at he
  exact congrArg Fin.val he

def remaining {n : Nat} (d : Option (Fin n)) : List (Fin n) :=
  match d with | none => List.finRange n | some v => (List.finRange n).erase v

theorem mem_remaining {n} (d : Option (Fin n)) (u : Fin n) :
    u ∈ remaining d ↔ d ≠ some u := by
  cases d with
  | none => simp [remaining]
  | some v =>
    rw [remaining, List.Nodup.mem_erase_iff (finRange_nodup n)]
    simp [ne_comm]

theorem remaining_nodup {n} (d : Option (Fin n)) : (remaining d).Nodup := by
  cases d with
  | none => exact finRange_nodup n
  | some v => exact (finRange_nodup n).erase v

def allMatchingMaps {n : Nat} (d : Option (Fin n)) : List (Fin n → Fin n) :=
  (pairings (remaining d)).map fun q => fun u =>
    if d = some u then u else fromPairs q u

theorem allMatchingMaps_complete {n} {g : Graph n} {d m}
    (h : Matching g d m) : m ∈ allMatchingMaps d := by
  have hh : ∀ u, u ∈ remaining d → m u ∈ remaining d ∧ m u ≠ u ∧ m (m u) = u := by
    intro u hu
    have hdu := (mem_remaining d u).mp hu
    exact ⟨(mem_remaining d (m u)).mpr (h.2 u hdu).1,
      matching_noFixed h hdu,(h.2 u hdu).2.1⟩
  obtain ⟨q,hq,hr,hc⟩ := pairings_complete m (remaining d) (remaining_nodup d) hh
  apply List.mem_map.mpr
  refine ⟨q,hq,?_⟩
  funext u
  by_cases hd : d = some u
  · simp [hd,h.1 u hd]
  · simp only [if_neg hd]
    exact fromPairs_agrees m q u hr (hc u ((mem_remaining d u).mpr hd))

#print axioms pairings_complete
#print axioms allMatchingMaps_complete

def matchingB {n} (g : Graph n) (d : Option (Fin n)) (m : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun v =>
    if d = some v then decide (m v = v)
    else decide (d ≠ some (m v) ∧ m (m v) = v ∧ g.adj v (m v) = true)

theorem matchingB_iff {n} (g : Graph n) (d : Option (Fin n)) (m : Fin n → Fin n) :
    matchingB g d m = true ↔ Matching g d m := by
  unfold matchingB
  rw [List.all_eq_true]
  constructor
  · intro h
    constructor
    · intro v hv
      simpa [hv] using h v (List.mem_finRange v)
    · intro v hv
      simpa [hv] using h v (List.mem_finRange v)
  · intro h v hv
    by_cases hd : d = some v
    · simpa [hd] using h.1 v hd
    · simpa [hd] using h.2 v hd

def perfectB {n} (g : Graph n) (d : Option (Fin n)) : Bool :=
  (allMatchingMaps d).any (matchingB g d)

theorem perfectB_iff {n} (g : Graph n) (d : Option (Fin n)) :
    perfectB g d = true ↔ Perfect g d := by
  rw [perfectB, List.any_eq_true]
  constructor
  · rintro ⟨m, _, hm⟩
    exact ⟨m,(matchingB_iff g d m).mp hm⟩
  · rintro ⟨m,hm⟩
    exact ⟨m,allMatchingMaps_complete hm,(matchingB_iff g d m).mpr hm⟩

def minimalB {n} (g : Graph n) (ds : Fin 3 → Option (Fin n)) : Bool :=
  (List.finRange n).all fun u => (List.finRange n).all fun v =>
    if g.adj u v then (List.finRange 3).any fun i => !(perfectB (removeEdge g u v) (ds i))
    else true

theorem minimalB_of_minimal {n} {g : Graph n} {ds} (h : Minimal g ds) :
    minimalB g ds = true := by
  unfold minimalB
  rw [List.all_eq_true]
  intro u hu
  rw [List.all_eq_true]
  intro v hv
  by_cases he : g.adj u v = true
  · simp only [he, if_true, List.any_eq_true]
    obtain ⟨i,hi⟩ := h u v he
    refine ⟨i,List.mem_finRange i,?_⟩
    cases hp : perfectB (removeEdge g u v) (ds i)
    · rfl
    · exact False.elim (hi ((perfectB_iff _ _).mp hp))
  · cases hp : g.adj u v
    · rfl
    · contradiction

def violatesB {n} (g : Graph n) : Bool :=
  (List.finRange n).any fun u => (List.finRange n).any fun v =>
    decide (u ≠ v ∧ 3 ≤ degree g u ∧ 3 ≤ degree g v)

theorem violatesB_of_violates {n} {g : Graph n} (h : Violates g) : violatesB g = true := by
  obtain ⟨u,v,hne,hu,hv⟩ := h
  unfold violatesB
  rw [List.any_eq_true]
  refine ⟨u,List.mem_finRange u,?_⟩
  rw [List.any_eq_true]
  exact ⟨v,List.mem_finRange v,by simp [hne,hu,hv]⟩

/-- Explicit union of the three matching edge sets. Orientation and
fixed points are handled in the boolean definition. -/
def unionGraph {n} (ms : Fin 3 → Fin n → Fin n) : Graph n where
  adj a b := decide (a ≠ b) &&
    (List.finRange 3).any (fun i => decide (ms i a = b ∨ ms i b = a))
  symm a b := by
    congr 1
    · simp [ne_comm]
    · congr 1
      funext i
      simp [or_comm]
  loopless a := by simp

theorem union_adj_iff {n} (ms : Fin 3 → Fin n → Fin n) (a b : Fin n) :
    (unionGraph ms).adj a b = true ↔ a ≠ b ∧ ∃ i, ms i a = b ∨ ms i b = a := by
  simp [unionGraph, List.any_eq_true]

theorem chosen_union_eq {n} {g : Graph n} {ds} (hmin : Minimal g ds)
    (ms : Fin 3 → Fin n → Fin n) (hm : ∀ i, Matching g (ds i) (ms i)) :
    unionGraph ms = g := by
  have heq : (unionGraph ms).adj = g.adj := by
    funext a b
    have hiff : (unionGraph ms).adj a b = true ↔ g.adj a b = true := by
      rw [union_adj_iff]
      constructor
      · rintro ⟨hne,i,he | he⟩
        · have hd : ds i ≠ some a := by
            intro hh
            exact hne ((hm i).1 a hh ▸ he)
          simpa [he] using ((hm i).2 a hd).2.2
        · have hd : ds i ≠ some b := by
            intro hh
            exact hne (((hm i).1 b hh ▸ he).symm)
          have hh := ((hm i).2 b hd).2.2
          rw [he, g.symm] at hh
          exact hh
      · intro h
        have hne : a ≠ b := by
          intro he
          rw [he,g.loopless] at h
          contradiction
        exact ⟨hne,chosen_matchings_cover hmin ms hm a b h⟩
    cases ha : (unionGraph ms).adj a b <;> cases hb : g.adj a b <;> simp_all
  cases h : unionGraph ms
  cases g
  congr
  simpa [h] using heq

def options (n : Nat) : List (Option (Fin n)) :=
  none :: (List.finRange n).map some

theorem mem_options {n} (d : Option (Fin n)) : d ∈ options n := by
  cases d <;> simp [options]

def Candidate (n : Nat) := Option (Fin n) × (Fin n → Fin n)
def candidates (n : Nat) : List (Candidate n) :=
  (options n).flatMap fun d => (allMatchingMaps d).map fun m => (d,m)

theorem mem_candidates {n} {g : Graph n} {d m} (h : Matching g d m) :
    (d,m) ∈ candidates n := by
  unfold candidates
  exact List.mem_flatMap.mpr ⟨d,mem_options d,List.mem_map.mpr ⟨m,allMatchingMaps_complete h,rfl⟩⟩

def triple {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

theorem triple_eq {α : Type} (f : Fin 3 → α) :
    triple (f 0) (f 1) (f 2) = f := by
  funext i
  exact fin3Cases (fun j => triple (f 0) (f 1) (f 2) j = f j)
    (by simp [triple]) (by simp [triple]) (by simp [triple]) i

def check (n : Nat) : Bool :=
  (candidates n).all fun a => (candidates n).all fun b => (candidates n).all fun c =>
    let g := unionGraph (triple a.2 b.2 c.2)
    !(violatesB g && minimalB g (triple a.1 b.1 c.1))

theorem check_excludes {n} (hn : check n = true) (g : Graph n)
    (ds : Fin 3 → Option (Fin n)) (ha : Admissible g ds) (hm : Minimal g ds) :
    ¬ Violates g := by
  classical
  intro hv
  let ms : Fin 3 → Fin n → Fin n := fun i => Classical.choose (ha i)
  have hms : ∀ i, Matching g (ds i) (ms i) := fun i => Classical.choose_spec (ha i)
  have hg := chosen_union_eq hm ms hms
  have h := (List.all_eq_true.mp hn) (ds 0,ms 0) (mem_candidates (hms 0))
  have h := (List.all_eq_true.mp h) (ds 1,ms 1) (mem_candidates (hms 1))
  have h := (List.all_eq_true.mp h) (ds 2,ms 2) (mem_candidates (hms 2))
  change !(violatesB (unionGraph (triple (ms 0) (ms 1) (ms 2))) &&
     minimalB (unionGraph (triple (ms 0) (ms 1) (ms 2))) (triple (ds 0) (ds 1) (ds 2))) = true at h
  rw [triple_eq ms,triple_eq ds,hg,violatesB_of_violates hv,minimalB_of_minimal hm] at h
  contradiction

#print axioms check_excludes
end LovaszMin
