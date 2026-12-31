import IARCover1943LowTrianglesAudit
namespace IndependentCover1943LowTrianglesFresh
open IARCover1943
theorem literal_decomposition (B : Fin 257 → Finset (Fin 19))
    (h : Covers B) :
    ∃ a b : Fin 19, a ≠ b ∧ pairCount B a b = 12 ∧ RegularPairs B a b ∧
      (exceptionalSet B a b).card = 7 ∧ (gapSet B a b).card = 10 ∧
      (∀ x y, lowEdge B a b x y →
        ∃ z, lowTriangle B a b x y z ∧
          ∀ w, lowTriangle B a b x y w → w = z) ∧
      (∀ x y z, lowTriangle B a b x y z →
        lowEdge B a b x y ∧ lowEdge B a b x z ∧ lowEdge B a b y z) :=
  critical_low_triangle_decomposition B h

theorem literal_high_edge_gaps (B : Fin 257 → Finset (Fin 19)) (h : Covers B)
    {a b x y : Fin 19} (hp : RegularPairs B a b)
    (hx : x ∈ lowSet a b) (hy : y ∈ lowSet a b)
    (he : tripleExcess B a x y = 1) :
    x ∈ gapSet B a b ∧ y ∈ gapSet B a b :=
  matching_edge_in_gaps B h hp hx hy he
#print axioms literal_decomposition
#print axioms literal_high_edge_gaps
#print axioms low_triangle_implies_edge
#print axioms low_edge_unique_triangle
#print axioms low_triangle_swap12
#print axioms low_triangle_swap23
#print axioms matching_edge_in_gaps
#print axioms critical_low_triangle_decomposition
end IndependentCover1943LowTrianglesFresh
