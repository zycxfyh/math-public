import OPL179ShoreCount

namespace OPL179
variable {V : Type*} (G : SimpleGraph V)

/-- Explicit six-edge formulation of K4-freeness; looplessness forces distinct vertices. -/
def NoFourClique : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj a c → G.Adj a d →
    G.Adj b c → G.Adj b d → G.Adj c d → False

/-- Every vertex outside the triangle has at least two neighbors in it. -/
def TwoAttachments (a b c : V) : Prop :=
  ∀ x, x ∉ [a,b,c] →
    (G.Adj a x ∧ G.Adj b x) ∨ (G.Adj a x ∧ G.Adj c x) ∨
      (G.Adj b x ∧ G.Adj c x)

theorem triangle_corner_coSimplicial (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (h4 : NoFourClique G) (ht : TwoAttachments G a b c) :
    CoSimplicial G a := by
  intro x y hx hy hxy
  have hxne : x ≠ a := by
    intro h
    subst x
    exact hy hxy
  have hyne : y ≠ a := by
    intro h
    subst y
    exact hx (G.adj_symm hxy)
  have fx : x ∉ [a,b,c] := by
    intro hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with h|h|h
    · exact hxne h
    · subst x; exact hx hab
    · subst x; exact hx hac
  have fy : y ∉ [a,b,c] := by
    intro hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with h|h|h
    · exact hyne h
    · subst y; exact hy hab
    · subst y; exact hy hac
  have bx_cx : G.Adj b x ∧ G.Adj c x := by
    rcases ht x fx with h|h|h
    · exact (hx h.1).elim
    · exact (hx h.1).elim
    · exact h
  have by_cy : G.Adj b y ∧ G.Adj c y := by
    rcases ht y fy with h|h|h
    · exact (hy h.1).elim
    · exact (hy h.1).elim
    · exact h
  exact h4 b c x y hbc bx_cx.1 by_cy.1 bx_cx.2 by_cy.2 hxy

theorem triangle_two_attachment_gallai (a b c : V)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (h4 : NoFourClique G) (ht : TwoAttachments G a b c) :
    ∃ v, GallaiVertex G v :=
  coSimplicial_gallai G a ⟨b,hab⟩
    (triangle_corner_coSimplicial G a b c hab hac hbc h4 ht)

end OPL179
