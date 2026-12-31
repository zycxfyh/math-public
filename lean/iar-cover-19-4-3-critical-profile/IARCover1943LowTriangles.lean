import IARCover1943Matchings

open scoped BigOperators
namespace IARCover1943

/-- Remaining low edge after removing the two high-point matchings. -/
def lowEdge (B : Blocks) (a b x y : Point) : Prop :=
  x ∈ lowSet a b ∧ y ∈ lowSet a b ∧ x ≠ y ∧
  tripleExcess B a x y = 0 ∧ tripleExcess B b x y = 0

/-- Literal repeated low-only triple. Already proved excess symmetry
    makes this invariant under permutation of x,y,z. -/
def lowTriangle (B : Blocks) (a b x y z : Point) : Prop :=
  x ∈ lowSet a b ∧ y ∈ lowSet a b ∧ z ∈ lowSet a b ∧
  tripleExcess B x y z = 1

theorem low_triangle_implies_edge (B : Blocks) (h : Covers B)
    {a b x y z : Point} (hp : RegularPairs B a b)
    (ht : lowTriangle B a b x y z) : lowEdge B a b x y := by
  obtain ⟨hx,hy,hz,he⟩ := ht
  obtain ⟨hxa,hxb⟩ := low_mem.mp hx
  obtain ⟨hza,hzb⟩ := low_mem.mp hz
  have hxy : x ≠ y := by
    intro hxy
    have hh := excess_zero_repeat B x y z (Or.inl hxy)
    omega
  have hr := ordinary_excess_row B h hxy (ordinary_of_low B hp hxa hxb hxy)
  have ha := pair_le (tripleExcess B x y) hza
  have hb := pair_le (tripleExcess B x y) hzb
  rw [hr,he,excess_swap23 B x y a,excess_swap12 B x a y] at ha
  rw [hr,he,excess_swap23 B x y b,excess_swap12 B x b y] at hb
  exact ⟨hx,hy,hxy,by omega,by omega⟩

theorem low_edge_unique_triangle (B : Blocks) (h : Covers B)
    {a b x y : Point} (hp : RegularPairs B a b)
    (he : lowEdge B a b x y) :
    ∃ z, lowTriangle B a b x y z ∧
      ∀ w, lowTriangle B a b x y w → w = z := by
  obtain ⟨hx,hy,hxy,ha,hb⟩ := he
  obtain ⟨hxa,hxb⟩ := low_mem.mp hx
  obtain ⟨z,hz,hu⟩ := unique_positive_in_unit_row
    (tripleExcess B x y) (ordinary_excess_row B h hxy
      (ordinary_of_low B hp hxa hxb hxy))
  have hza : z ≠ a := by
    intro hza
    subst z
    rw [excess_swap23 B x y a,excess_swap12 B x a y,ha] at hz
    omega
  have hzb : z ≠ b := by
    intro hzb
    subst z
    rw [excess_swap23 B x y b,excess_swap12 B x b y,hb] at hz
    omega
  refine ⟨z,⟨hx,hy,low_mem.mpr ⟨hza,hzb⟩,hz⟩,?_⟩
  intro w hw
  by_contra hn
  have hh := hu w hn
  have hw' := hw.2.2.2
  omega

theorem low_triangle_swap12 (B : Blocks) (a b x y z : Point) :
    lowTriangle B a b x y z ↔ lowTriangle B a b y x z := by
  unfold lowTriangle
  rw [excess_swap12 B x y z]
  constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;> exact ⟨h2,h1,h3,h4⟩

theorem low_triangle_swap23 (B : Blocks) (a b x y z : Point) :
    lowTriangle B a b x y z ↔ lowTriangle B a b x z y := by
  unfold lowTriangle
  rw [excess_swap23 B x y z]
  constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;> exact ⟨h1,h3,h2,h4⟩

/-- A repeated triple with one high vertex and two low vertices has
    both low vertices in the gap set, so no extra matching edges occur
    at the seven exceptional low vertices. -/
theorem matching_edge_in_gaps (B : Blocks) (h : Covers B)
    {a b x y : Point} (hp : RegularPairs B a b)
    (hx : x ∈ lowSet a b) (hy : y ∈ lowSet a b)
    (he : tripleExcess B a x y = 1) :
    x ∈ gapSet B a b ∧ y ∈ gapSet B a b := by
  obtain ⟨hxa,hxb⟩ := low_mem.mp hx
  obtain ⟨hya,hyb⟩ := low_mem.mp hy
  have hax := pair_symm B a x
  rw [ordinary_of_low B hp hxa hxb hxa] at hax
  have hay := pair_symm B a y
  rw [ordinary_of_low B hp hya hyb hya] at hay
  have hxrow := ordinary_excess_row B h hxa.symm hax
  have hyrow := ordinary_excess_row B h hya.symm hay
  have hhx := pair_le (tripleExcess B a x) hyb
  rw [hxrow,he,← excess_swap23 B a b x] at hhx
  have hhy := pair_le (tripleExcess B a y) hxb
  have he' : tripleExcess B a y x = 1 := (matching_symm B a x y).mp he
  rw [hyrow,he',← excess_swap23 B a b y] at hhy
  exact ⟨(gap_mem B h).mpr ⟨hxa,hxb,by omega⟩,
         (gap_mem B h).mpr ⟨hya,hyb,by omega⟩⟩

/-- The simple residual graph of low vertices with the two matching
    relations removed is decomposed by repeated low-only triples:
    every residual edge has exactly one completing low vertex,
    every such triple uses residual edges (by permutation symmetry). -/
theorem critical_low_triangle_decomposition (B : Blocks) (h : Covers B) :
    ∃ a b : Point, a ≠ b ∧ pairCount B a b = 12 ∧ RegularPairs B a b ∧
      (exceptionalSet B a b).card = 7 ∧
      (gapSet B a b).card = 10 ∧
      (∀ x y, lowEdge B a b x y →
        ∃ z, lowTriangle B a b x y z ∧
          ∀ w, lowTriangle B a b x y w → w = z) ∧
      (∀ x y z, lowTriangle B a b x y z →
        lowEdge B a b x y ∧ lowEdge B a b x z ∧ lowEdge B a b y z) := by
  obtain ⟨a,b,hab,_,_,_,habc,hp⟩ := critical_profile B h
  refine ⟨a,b,hab,habc,hp,exceptional_card B h hab habc,gap_card B h hab habc,?_,?_⟩
  · intro x y he
    exact low_edge_unique_triangle B h hp he
  · intro x y z ht
    have ht' := (low_triangle_swap23 B a b x y z).mp ht
    have ht'' := (low_triangle_swap12 B a b x y z).mp ht
    have ht''' := (low_triangle_swap23 B a b y x z).mp ht''
    exact ⟨low_triangle_implies_edge B h hp ht,
      low_triangle_implies_edge B h hp ht',
      low_triangle_implies_edge B h hp ht'''⟩

end IARCover1943
