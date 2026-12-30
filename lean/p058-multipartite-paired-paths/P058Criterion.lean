import P058Hall
import P058System

namespace P058
open SimpleGraph
open scoped BigOperators

variable {V C I : Type*} [Fintype V] [Fintype I]
    [DecidableEq V] [DecidableEq C] [DecidableEq I]
variable (c : V → C) (e : I × Bool ↪ V)

def start (i : I) : V := e (i, false)
def finish (i : I) : V := e (i, true)
def ends : Finset V := Finset.univ.image e
def unused : Finset V := Finset.univ \ ends e
def Demand := {i : I // c (start e i) = c (finish e i)}
instance : Fintype (Demand c e) := inferInstanceAs (Fintype {i : I // c (start e i) = c (finish e i)})
instance : DecidableEq (Demand c e) := inferInstanceAs (DecidableEq {i : I // c (start e i) = c (finish e i)})

def demandColor (i : Demand c e) : C := c (start e i.1)

theorem start_ne_finish (i : I) : start e i ≠ finish e i := by
  intro he
  have hh : (i, false) = (i, true) := e.injective he
  have hh' := congrArg Prod.snd hh
  simp at hh'

theorem endpoint_mem (i : I) (b : Bool) : e (i,b) ∈ ends e :=
  Finset.mem_image.mpr ⟨(i,b), Finset.mem_univ _, rfl⟩

theorem unused_ne_end {v : V} (hv : v ∈ unused e) (i : I) (b : Bool) :
    v ≠ e (i,b) := by
  intro he
  exact (Finset.mem_sdiff.mp hv).2 (he.symm ▸ endpoint_mem e i b)

/-- Exact three inequalities, expressed without subtraction in per-color counts. -/
def Conditions : Prop :=
  Fintype.card (Demand c e) ≤ (unused e).card ∧
  (∀ k, (Finset.univ.filter (fun i : Demand c e => demandColor c e i = k)).card ≤
    ((unused e).filter (fun v => c v ≠ k)).card) ∧
  (∀ k, 2 * colorCard c k (Finset.univ : Finset V) + Fintype.card I ≤
    Fintype.card V + endpointCount c (start e) (finish e) k)

/-- The native original endpoint-constrained spanning disjoint path cover. -/
def Cover : Prop :=
  ∃ P : Partial c (start e) (finish e),
    used c (start e) (finish e) P = Finset.univ

section Construct
variable (f : Demand c e → V)
variable (hf : ∀ i, f i ∈ unused e ∧ c (f i) ≠ demandColor c e i)

def baseWalk (i : I) : (multipartite c).Walk (start e i) (finish e i) :=
  if h : c (start e i) = c (finish e i) then
    .cons (Ne.symm (hf ⟨i,h⟩).2)
      (.cons (by simpa [demandColor, ← h] using (hf ⟨i,h⟩).2) .nil)
  else .cons h .nil

theorem endpoint_choice (i : I) (v : V) :
    (∃ b : Bool, v = e (i,b)) ↔ v = start e i ∨ v = finish e i := by
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

theorem base_mem (i : I) (v : V) :
    v ∈ (baseWalk c e f hf i).support ↔
      (∃ b : Bool, v = e (i,b)) ∨
        ∃ h : c (start e i) = c (finish e i), v = f ⟨i,h⟩ := by
  by_cases h : c (start e i) = c (finish e i)
  · rw [baseWalk, dif_pos h]
    change v ∈ [start e i, f ⟨i,h⟩, finish e i] ↔ _
    rw [endpoint_choice]
    simp [h, or_assoc, or_left_comm, or_comm]
  · rw [baseWalk, dif_neg h]
    change v ∈ [start e i, finish e i] ↔ _
    rw [endpoint_choice]
    simp [h]

theorem base_path (i : I) : (baseWalk c e f hf i).IsPath := by
  apply SimpleGraph.Walk.IsPath.mk'
  by_cases h : c (start e i) = c (finish e i)
  · have hs := unused_ne_end e (hf ⟨i,h⟩).1 i false
    have ht := unused_ne_end e (hf ⟨i,h⟩).1 i true
    have hn := start_ne_finish e i
    change f ⟨i,h⟩ ≠ start e i at hs
    change f ⟨i,h⟩ ≠ finish e i at ht
    rw [baseWalk, dif_pos h]
    change [start e i, f ⟨i,h⟩, finish e i].Nodup
    simp [Ne.symm hs, ht, hn, List.nodup_cons]
  · rw [baseWalk, dif_neg h]
    change [start e i, finish e i].Nodup
    simp [start_ne_finish e i]

theorem base_sep (hinj : Function.Injective f) (i j : I) (hij : i ≠ j)
    (v : V) (hi : v ∈ (baseWalk c e f hf i).support)
    (hj : v ∈ (baseWalk c e f hf j).support) : False := by
  rcases (base_mem c e f hf i v).mp hi with ⟨bi, hi⟩ | ⟨hi0, hi⟩
  · rcases (base_mem c e f hf j v).mp hj with ⟨bj, hj⟩ | ⟨hj0, hj⟩
    · exact hij (congrArg Prod.fst (e.injective (hi.symm.trans hj)))
    · exact unused_ne_end e (hf ⟨j,hj0⟩).1 i bi (hj.symm.trans hi)
  · rcases (base_mem c e f hf j v).mp hj with ⟨bj, hj⟩ | ⟨hj0, hj⟩
    · exact unused_ne_end e (hf ⟨i,hi0⟩).1 j bj (hi.symm.trans hj)
    · exact hij (congrArg Subtype.val (hinj (hi.symm.trans hj)))

def initial (hinj : Function.Injective f) : Partial c (start e) (finish e) :=
  ⟨baseWalk c e f hf, base_path c e f hf, base_sep c e f hf hinj⟩

end Construct

theorem sufficient [Nonempty I] (h : Conditions c e) : Cover c e := by
  obtain ⟨ht, hp, hb⟩ := h
  obtain ⟨f, hinj, hf⟩ :=
    avoid_same_color_matching (demandColor c e) c (unused e) ht hp
  exact completes c (start e) (finish e) (initial c e f hf hinj)
    (start_ne_finish e) hb

/-- Every same-color endpoint path supplies a vertex distinct from every prescribed endpoint. -/
theorem connector_exists (P : Partial c (start e) (finish e)) (i : Demand c e) :
    ∃ v, v ∈ (P.walk i.1).support ∧ v ∈ unused e ∧ c v ≠ demandColor c e i := by
  obtain ⟨v, h, q, hq⟩ :=
    SimpleGraph.Walk.exists_eq_cons_of_ne (start_ne_finish e i.1) (P.walk i.1)
  have hv : v ∈ (P.walk i.1).support := by rw [hq]; simp
  have hc : c v ≠ demandColor c e i := Ne.symm h
  refine ⟨v, hv, ?_, hc⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro he
  obtain ⟨⟨j,b⟩, hj, hjv⟩ := Finset.mem_image.mp he
  by_cases hj' : j = i.1
  · subst j
    cases b
    · exact hc (congrArg c hjv.symm)
    · exact hc ((congrArg c hjv.symm).trans i.2.symm)
  · have hje : v ∈ (P.walk j).support := by
      rw [← hjv]
      cases b
      · exact (P.walk j).start_mem_support
      · exact (P.walk j).end_mem_support
    exact P.sep i.1 j (Ne.symm hj') v hv hje

theorem necessary (h : Cover c e) : Conditions c e := by
  classical
  obtain ⟨P, hP⟩ := h
  choose f hf using connector_exists c e P
  have hi : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    exact P.sep i.1 j.1 hne (f i) (hf i).1 (hij.symm ▸ (hf j).1)
  refine ⟨?_, ?_, ?_⟩
  · have hs : (Finset.univ.image f) ⊆ unused e := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (hf i).2.1
    have hcard := Finset.card_le_card hs
    simpa [Finset.card_image_of_injective _ hi] using hcard
  · intro k
    let L := Finset.univ.filter (fun i : Demand c e => demandColor c e i = k)
    have hs : L.image f ⊆ (unused e).filter (fun v => c v ≠ k) := by
      intro v hv
      obtain ⟨i, hi0, rfl⟩ := Finset.mem_image.mp hv
      have hk : demandColor c e i = k := (Finset.mem_filter.mp hi0).2
      exact Finset.mem_filter.mpr ⟨(hf i).2.1, hk ▸ (hf i).2.2⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hi] at hc
    exact hc
  · intro k
    have hh := partial_incidence c (start e) (finish e) P k
    simpa [hP] using hh

theorem cover_iff [Nonempty I] : Cover c e ↔ Conditions c e :=
  ⟨necessary c e, sufficient c e⟩

end P058
