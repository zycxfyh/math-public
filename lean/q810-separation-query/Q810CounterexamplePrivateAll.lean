import Q810CounterexamplePrivateInternal
import Q810CounterexamplePrivateInterior

namespace Q810.Counterexample
open SimpleGraph Finset

theorem edgeToggle_comm {V : Type*} [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) (x y : V) : Q810.edgeToggle G x y=Q810.edgeToggle G y x := by
  classical
  have hE:SimpleGraph.edge x y=SimpleGraph.edge y x:=by
    ext a b
    rw [SimpleGraph.edge_adj,SimpleGraph.edge_adj]
    constructor
    · rintro ⟨h,hn⟩
      exact ⟨h.elim Or.inr Or.inl,hn⟩
    · rintro ⟨h,hn⟩
      exact ⟨h.elim Or.inr Or.inl,hn⟩
  unfold Q810.edgeToggle
  by_cases h:G.Adj x y
  · rw [if_pos h,if_pos h.symm,hE]
  · have h':¬G.Adj y x:=fun hh=>h hh.symm
    rw [if_neg h,if_neg h',hE]

theorem label_cases (n : ℕ) (z : Label n) :
    (∃ u:Fin n,z=leftLabel u) ∨ (∃ u:Fin n,z=rightLabel u) ∨
      z=midB n ∨ z=midC n := by
  classical
  have hz:(labelEquiv n) ((labelEquiv n).symm z)=z:=(labelEquiv n).apply_symm_apply z
  cases he:(labelEquiv n).symm z with
  | inl a =>
    cases a with
    | inl u =>
      rw [he] at hz
      exact Or.inl ⟨u,hz.symm⟩
    | inr u =>
      rw [he] at hz
      exact Or.inr (Or.inl ⟨u,hz.symm⟩)
  | inr i =>
    have hi:i=0∨i=1:=by omega
    rcases hi with rfl|rfl
    · rw [he] at hz
      exact Or.inr (Or.inr (Or.inl hz.symm))
    · rw [he] at hz
      exact Or.inr (Or.inr (Or.inr hz.symm))

/-- Exhaustive native label classification: every noncore pair has an
actual strictly larger single-edge toggle than the four-edge core swap. -/
theorem private_all : PrivateToggleGoal := by
  intro n Y x y hne hnot
  rcases label_cases n x with ⟨u,rfl⟩|⟨u,rfl⟩|rfl|rfl
  · rcases label_cases n y with ⟨v,rfl⟩|⟨v,rfl⟩|rfl|rfl
    · exact private_left_all n Y u v (fun he=>hne (congrArg leftLabel he))
    · exact private_cross_lower Y u v
    · have hu:u≠Y.root:=by
        intro he
        subst u
        exact hnot ⟨by simp [core],by simp [core]⟩
      rw [edgeToggle_comm (graphG Y) (leftLabel u) (midB n)]
      exact private_b_left Y u hu
    · rw [edgeToggle_comm (graphG Y) (leftLabel u) (midC n)]
      exact private_c_left Y u
  · rcases label_cases n y with ⟨v,rfl⟩|⟨v,rfl⟩|rfl|rfl
    · rw [edgeToggle_comm (graphG Y) (rightLabel u) (leftLabel v)]
      exact private_cross_lower Y v u
    · exact private_right_all n Y u v (fun he=>hne (congrArg rightLabel he))
    · rw [edgeToggle_comm (graphG Y) (rightLabel u) (midB n)]
      exact private_b_right Y u
    · have hu:u≠Y.root:=by
        intro he
        subst u
        exact hnot ⟨by simp [core],by simp [core]⟩
      rw [edgeToggle_comm (graphG Y) (rightLabel u) (midC n)]
      exact private_c_right Y u hu
  · rcases label_cases n y with ⟨v,rfl⟩|⟨v,rfl⟩|rfl|rfl
    · have hv:v≠Y.root:=by
        intro he
        subst v
        exact hnot ⟨by simp [core],by simp [core]⟩
      exact private_b_left Y v hv
    · exact private_b_right Y v
    · exact (hne rfl).elim
    · exact (hnot ⟨by simp [core],by simp [core]⟩).elim
  · rcases label_cases n y with ⟨v,rfl⟩|⟨v,rfl⟩|rfl|rfl
    · exact private_c_left Y v
    · have hv:v≠Y.root:=by
        intro he
        subst v
        exact hnot ⟨by simp [core],by simp [core]⟩
      exact private_c_right Y v hv
    · exact (hnot ⟨by simp [core],by simp [core]⟩).elim
    · exact (hne rfl).elim

#print axioms edgeToggle_comm
#print axioms label_cases
#print axioms private_all
end Q810.Counterexample
