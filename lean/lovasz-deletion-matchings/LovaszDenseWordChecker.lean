import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace LovaszDenseWitness
abbrev Vertex := Fin 13
abbrev EdgeId := Fin 18
abbrev Colour := Fin 4
structure Edge where
  left : Vertex
  right : Vertex
  colour : Colour
  deriving DecidableEq

def incident (E : EdgeId → Edge) (x : Vertex) (i : EdgeId) : Prop :=
  (E i).left=x ∨ (E i).right=x

instance (E : EdgeId→Edge) (x : Vertex) (i : EdgeId) : Decidable (incident E x i) := by
  unfold incident
  infer_instance

def chosen (w : ℕ) : Finset EdgeId :=
  Finset.univ.filter (fun i => w.testBit i.val = true)

def rootIndex (w : ℕ) : Colour :=
  ⟨(w / 2^18)%4,Nat.mod_lt _ (by decide)⟩

def missIndex (w : ℕ) : ℕ := (w/2^20)%32

/-- The exact 18-bit mask must select six disjoint genuine nonloop edges
covering every vertex except the named root, regardless of its ordering. -/
def coverage (E : EdgeId→Edge) (roots : Colour→Vertex) (w : ℕ) : Prop :=
  (chosen w).card=6 ∧
  (∀i∈chosen w,(E i).left≠(E i).right) ∧
  ∀x : Vertex, ((chosen w).filter (incident E x)).card =
    if x=roots (rootIndex w) then 0 else 1

instance (E : EdgeId→Edge) (roots : Colour→Vertex) (w : ℕ) :
    Decidable (coverage E roots w) := by
  unfold coverage
  infer_instance

/-- Mode0 is an explicit different matching from the exact colour0
matching. Mode1 omits an actual edge claimed forced by its colour test. -/
def reason (E : EdgeId→Edge) (w : ℕ) : Prop :=
  if w.testBit 25 then
    ∃ i : EdgeId, i.val=missIndex w ∧ (E i).colour=rootIndex w ∧ i∉chosen w
  else
    rootIndex w=0 ∧ missIndex w=31 ∧
    ∃ i : EdgeId,i∈chosen w ∧ (E i).colour≠0

instance (E : EdgeId→Edge) (w : ℕ) : Decidable (reason E w) := by
  unfold reason
  split <;> infer_instance

def valid (E : EdgeId→Edge) (roots : Colour→Vertex) (w : ℕ) : Prop :=
  coverage E roots w ∧ reason E w

instance (E : EdgeId→Edge) (roots : Colour→Vertex) (w : ℕ) :
    Decidable (valid E roots w) := by unfold valid; infer_instance

def check (E : EdgeId→Edge) (roots : Colour→Vertex) (w : ℕ) : Bool :=
  decide (valid E roots w)

theorem check_sound (E : EdgeId→Edge) (roots : Colour→Vertex) (w : ℕ)
    (hc : check E roots w = true) : valid E roots w := by
  unfold check at hc
  exact of_decide_eq_true hc

/-- A true certificate exposes the unique selected edge incident to
each nonroot, exactly the semantic interface for native matching. -/
theorem unique_edge_of_check (E : EdgeId→Edge) (roots : Colour→Vertex) (w : ℕ)
    (hc : check E roots w = true) (x : Vertex) (hx : x≠roots (rootIndex w)) :
    ∃! i : EdgeId, i∈chosen w ∧ incident E x i := by
  have h := (check_sound E roots w hc).1.2.2 x
  rw [if_neg hx] at h
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have hmem : i∈(chosen w).filter (incident E x) := by rw [hi]; simp
  refine ⟨i,Finset.mem_filter.mp hmem,?_⟩
  intro j hj
  have hm := Finset.mem_filter.mpr hj
  rw [hi] at hm
  simpa using hm

theorem root_no_edge_of_check (E : EdgeId→Edge) (roots : Colour→Vertex) (w : ℕ)
    (hc : check E roots w = true) (i : EdgeId) (hi : i∈chosen w) :
    ¬incident E (roots (rootIndex w)) i := by
  have h := (check_sound E roots w hc).1.2.2 (roots (rootIndex w))
  rw [if_pos rfl] at h
  have hempty := Finset.card_eq_zero.mp h
  intro ha
  have hm : i∈(chosen w).filter (incident E (roots (rootIndex w))) :=
    Finset.mem_filter.mpr ⟨hi,ha⟩
  rw [hempty] at hm
  exact Finset.notMem_empty _ hm

#print axioms check_sound
#print axioms unique_edge_of_check
#print axioms root_no_edge_of_check
end LovaszDenseWitness

