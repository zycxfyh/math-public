/- UNCOMPILED OPL154: strictly distinct outgoing neighbourhoods in a
one-tail-per-coordinate refinement of Zeng's countable tree of fibres.
No native finitary-minor statement in this module. -/
import OPL154OneBitTail

namespace OPL154

abbrev Vertex := List ℕ × ℕ

def edge (u v : Vertex) : Prop :=
  ∃ j : ℕ, v.1=u.1++[j] ∧ u.2≤j

def Respects (E : Vertex → Vertex → Prop) (F : (Vertex → Bool) → Vertex → Bool) : Prop :=
  ∀ u x y, (∀ v, E u v → x v=y v) → F x u=F y u

def Dangerous (E : Vertex → Vertex → Prop) : Prop :=
  ∃ F : (Vertex → Bool) → Vertex → Bool, Respects E F ∧ ¬∃ x, F x=x

noncomputable def childRanks (x : Vertex → Bool) (s : List ℕ) : NSeq :=
  fun j => decode (fun k => x (s++[j],k))

noncomputable def network (x : Vertex → Bool) (u : Vertex) : Bool :=
  encode (childRanks x u.1) u.2

theorem network_respects : Respects edge network := by
  intro u x y h
  apply encode_tail
  intro j hj
  unfold childRanks
  congr 1
  funext k
  exact h (u.1++[j],k) ⟨j,rfl,hj⟩

theorem no_child_descent (r : List ℕ → ℕ)
    (h : ∀ s, ∃ j, r (s++[j]) < r s) : False := by
  have H : ∀ n : ℕ, ∀ s, r s=n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs
      obtain ⟨j,hj⟩ := h s
      exact ih (r (s++[j])) (by simpa [hs] using hj) (s++[j]) rfl
  exact H (r []) [] rfl

theorem network_fixed_free : ¬∃ x : Vertex → Bool, network x=x := by
  rintro ⟨x,h⟩
  let rank : List ℕ → ℕ := fun s => decode (fun k => x (s,k))
  apply no_child_descent rank
  intro s
  have he : (fun k => x (s,k)) = encode (childRanks x s) := by
    funext k
    exact (congrFun h (s,k)).symm
  obtain ⟨j,hj⟩ := decode_encode_descends (childRanks x s)
  refine ⟨j,?_⟩
  change childRanks x s j < decode (fun k => x (s,k))
  rwa [he]

theorem dangerous_one_tail : Dangerous edge :=
  ⟨network,network_respects,network_fixed_free⟩

theorem edge_depth {u v : Vertex} (h : edge u v) :
    u.1.length < v.1.length := by
  obtain ⟨j,hj,_⟩ := h
  rw [hj,List.length_append]
  simp

theorem reach_depth {u v : Vertex} (h : Relation.TransGen edge u v) :
    u.1.length < v.1.length := by
  induction h with
  | single h => exact edge_depth h
  | tail h hstep ih => exact ih.trans (edge_depth hstep)

theorem no_directed_cycle (u : Vertex) : ¬ Relation.TransGen edge u u := by
  intro h
  exact (lt_irrefl _ (reach_depth h))

-- Exact incoming threshold; no fibre except the actual parent can enter.
theorem incoming_exact (s : List ℕ) (j l : ℕ) (u : Vertex) :
    edge u (s++[j],l) ↔ u.1=s ∧ u.2≤j := by
  constructor
  · rintro ⟨i,he,hi⟩
    have hh := List.append_inj' he (by simp)
    have hji : j=i := by simpa using hh.2
    exact ⟨hh.1.symm,hji.symm ▸ hi⟩
  · rintro ⟨h1,h2⟩
    exact ⟨j,by rw [h1],h2⟩

theorem outgoing_nonempty (u : Vertex) : ∃ v, edge u v :=
  ⟨(u.1++[u.2],0),u.2,rfl,le_rfl⟩

-- Distinct vertices have distinct outgoing successor sets (not in-neighbourhoods).
theorem outgoing_injective (u v : Vertex)
    (h : ∀ w, edge u w ↔ edge v w) : u=v := by
  have hu : edge u (u.1++[u.2],0) := ⟨u.2,rfl,le_rfl⟩
  have hv : edge v (v.1++[v.2],0) := ⟨v.2,rfl,le_rfl⟩
  have h1 := (incoming_exact u.1 u.2 0 v).mp ((h _).mp hu)
  have h2 := (incoming_exact v.1 v.2 0 u).mp ((h _).mpr hv)
  exact Prod.ext h2.1 (le_antisymm h2.2 h1.2)

theorem strict_outgoing_in_fibre (s : List ℕ) {k k' : ℕ} (h : k<k') :
    ∃ v, edge (s,k) v ∧ ¬edge (s,k') v := by
  refine ⟨(s++[k],0),⟨k,rfl,le_rfl⟩,?_⟩
  intro he
  exact (not_le_of_gt h) ((incoming_exact s k 0 (s,k')).mp he).2

end OPL154
