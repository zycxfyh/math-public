import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
namespace UlamFive
variable {V : Type} [DecidableEq V]
def Clique (adj : V → V → Bool) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → adj a b = true

def Independent (adj : V → V → Bool) (L : List V) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → adj a b = false

theorem group_bound (adj : V → V → Bool) (S : Finset V)
    (hs : Clique adj S) (G : List (List V))
    (hg : ∀ g ∈ G, Independent adj g)
    (hcover : ∀ a ∈ S, ∃ g ∈ G, a ∈ g) : S.card ≤ G.length := by
  induction G generalizing S with
  | nil =>
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨g,hg',_⟩ := hcover a ha
      simp at hg'
    simp [he]
  | cons g gs ih =>
    let A := S ∩ g.toFinset
    let B := S \ g.toFinset
    have hA : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      simp [A] at hx hy
      by_contra hxy
      have h1 := hs x hx.1 y hy.1 hxy
      have h2 := hg g (by simp) x hx.2 y hy.2 hxy
      simp_all
    have hB : B.card ≤ gs.length := by
      apply ih B
      · intro x hx y hy hxy
        exact hs x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hxy
      · intro g' hg'
        exact hg g' (by simp [hg'])
      · intro x hx
        obtain ⟨g',hg',hx'⟩ := hcover x (Finset.mem_sdiff.mp hx).1
        rcases List.mem_cons.mp hg' with he|he
        · subst g'
          exact False.elim ((Finset.mem_sdiff.mp hx).2 (by simpa using hx'))
        · exact ⟨g',he,hx'⟩
    have hsum : A.card + B.card = S.card := by
      dsimp [A,B]
      rw [Nat.add_comm]
      exact Finset.card_sdiff_add_card_inter S g.toFinset
    simp only [List.length_cons]
    omega
end UlamFive

