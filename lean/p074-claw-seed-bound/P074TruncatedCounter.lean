/- P074 native lower counterexample. UNCOMPILED. No orientation enumeration.
   A cubic graph with a triangle cannot have a zero-boundary modular 3-flow.
   The specific witness is the truncated tetrahedron. -/
import P074OrientedFlow
namespace P074
open Finset SimpleGraph
open scoped BigOperators

theorem three_nonzero_sum_eq :
    ∀ a b c : Three,a≠0 → b≠0 → c≠0 → a+b+c=0 → a=b ∧ b=c := by
  decide +kernel

theorem three_nonzero_ne_neg :
    ∀ a : Three,a≠0 → a≠ -a := by
  decide +kernel

theorem degree_three_triangle_no_zero_flow {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) (ha : G.degree a=3) (hb : G.degree b=3) (hc : G.degree c=3)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ¬ ∃ f : Assignment V,Skew f ∧ SupportedOn G Finset.univ f ∧
      (∀ v,divOn Finset.univ f v=0) := by
  classical
  rintro ⟨f,hf,hfs,hdiv⟩
  have hn : ∀ v w,G.Adj v w → f v w≠0 := fun v w he =>
    (hfs v w).mpr ⟨Finset.mem_univ _,Finset.mem_univ _,he⟩
  have hconst : ∀ v,G.degree v=3 → ∃ l : Three,l≠0 ∧ ∀ w,G.Adj v w → f v w=l := by
    intro v hdeg
    let N := G.neighborFinset v
    have hN : N.card=3 := by
      change (G.neighborFinset v).card=3
      rw [SimpleGraph.card_neighborFinset_eq_degree,hdeg]
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ :=
      Finset.two_lt_card.mp (show 2<N.card by omega)
    have hsub : ({x,y,z} : Finset V)⊆N := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> assumption
    have hcard : ({x,y,z} : Finset V).card=3 := by simp [hxy,hxz,hyz]
    have hN' : ({x,y,z} : Finset V)=N :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hsum : (∑ w∈N,f v w)=divOn Finset.univ f v := by
      unfold divOn
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      by_contra hh
      exact hw ((G.mem_neighborFinset v w).mpr ((hfs v w).mp hh).2.2)
    have hzero : (∑ w∈N,f v w)=0 :=
      hsum.trans (hdiv v)
    rw [←hN'] at hzero
    have heq : f v x+f v y+f v z=0 := by
      simpa [hxy,hxz,hyz,add_assoc] using hzero
    have nx := hn v x ((G.mem_neighborFinset v x).mp hx)
    have ny := hn v y ((G.mem_neighborFinset v y).mp hy)
    have nz := hn v z ((G.mem_neighborFinset v z).mp hz)
    have hxy' := three_nonzero_sum_eq _ _ _ nx ny nz heq
    refine ⟨f v x,nx,?_⟩
    intro w hw
    have hmem : w∈N := (G.mem_neighborFinset v w).mpr hw
    rw [←hN'] at hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with rfl|rfl|rfl
    · rfl
    · exact hxy'.1.symm
    · exact (hxy'.1.trans hxy'.2).symm
  obtain ⟨x,hx,hxall⟩ := hconst a ha
  obtain ⟨y,_,hyall⟩ := hconst b hb
  obtain ⟨z,_,hzall⟩ := hconst c hc
  have hyx : y = -x := by rw [←hyall a hab.symm,hf a b,hxall b hab]
  have hzy : z = -y := by rw [←hzall b hbc.symm,hf b c,hyall c hbc]
  have hxz : x = -z := by rw [←hxall c hca.symm,hf c a,hzall a hca]
  exact three_nonzero_ne_neg x hx (by calc
    x = -z := hxz
    _ = -x := by rw [hzy,hyx]; ring)

theorem cubic_triangle_no_zero_flow {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v,G.degree v=3)
    (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ¬ ∃ f : Assignment V,Skew f ∧ SupportedOn G Finset.univ f ∧
      (∀ v,divOn Finset.univ f v=0) :=
  degree_three_triangle_no_zero_flow G a b c (hdeg a) (hdeg b) (hdeg c) hab hbc hca

theorem cubic_triangle_no_zero_boundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v,G.degree v=3)
    (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ¬ ZThreeConnectedOn G Finset.univ := by
  intro h
  obtain ⟨f,hf,hfs,hdiv⟩ := h (fun _=>0) (by simp)
  exact cubic_triangle_no_zero_flow G hdeg a b c hab hbc hca
    ⟨f,hf,hfs,fun v=>hdiv v (Finset.mem_univ _)⟩

abbrev TruncatedV := {u : Fin 4 × Fin 4 // u.1≠u.2}
def truncGraph : SimpleGraph TruncatedV where
  Adj u v := u≠v ∧ (u.val.1=v.val.1 ∨ (u.val.1=v.val.2 ∧ u.val.2=v.val.1))
  symm.symm := by
    intro u v h
    rcases h with ⟨hne,he|⟨h1,h2⟩⟩
    · exact ⟨hne.symm,Or.inl he.symm⟩
    · exact ⟨hne.symm,Or.inr ⟨h2.symm,h1.symm⟩⟩
  loopless.irrefl := by intro u h; exact h.1 rfl

instance : DecidableRel truncGraph.Adj := fun u v=>by
  change Decidable (u≠v ∧ (u.val.1=v.val.1 ∨ (u.val.1=v.val.2 ∧ u.val.2=v.val.1)))
  infer_instance

def truncRow (i : Fin 4) : Finset TruncatedV :=
  Finset.univ.filter (fun u=>u.val.1=i)

theorem trunc_order : Fintype.card TruncatedV=12 := by decide +kernel
theorem trunc_degree : ∀ v : TruncatedV,truncGraph.degree v=3 := by decide +kernel
theorem trunc_row_card : ∀ i : Fin 4,(truncRow i).card=3 := by decide +kernel
/-- Two distinct neighbors cannot both be outside the same row:
   each outside-row neighbor is the unique reversed ordered pair. -/
theorem trunc_neighbor_pair_row (v x y : TruncatedV)
    (hx : truncGraph.Adj v x) (hy : truncGraph.Adj v y) (hxy : x≠y) :
    v.val.1=x.val.1 ∨ v.val.1=y.val.1 := by
  by_contra! hh
  have hxr := hx.2.resolve_left hh.1
  have hyr := hy.2.resolve_left hh.2
  exact hxy (Subtype.ext (Prod.ext (hxr.2.symm.trans hyr.2) (hxr.1.symm.trans hyr.1)))

theorem trunc_no_claw : NoClaw truncGraph := by
  intro v a b c ha hb hc hab hac hbc
  rcases trunc_neighbor_pair_row v a b ha hb hab with h1|h2
  · rcases trunc_neighbor_pair_row v b c hb hc hbc with h2|h3
    · exact Or.inl ⟨hab,Or.inl (h1.symm.trans h2)⟩
    · exact Or.inr (Or.inl ⟨hac,Or.inl (h1.symm.trans h3)⟩)
  · rcases trunc_neighbor_pair_row v a c ha hc hac with h1|h3
    · exact Or.inl ⟨hab,Or.inl (h1.symm.trans h2)⟩
    · exact Or.inr (Or.inr ⟨hbc,Or.inl (h2.symm.trans h3)⟩)

/-- A reverse edge has no common neighbor. Hence every edge of a
   triangle is wholly in the triangle's row. -/
theorem trunc_triangle_row_left (x y z : TruncatedV)
    (hxy : truncGraph.Adj x y) (hxz : truncGraph.Adj x z)
    (hyz : truncGraph.Adj y z) :
    x.val.1=y.val.1 := by
  by_contra hh
  have hrev := hxy.2.resolve_left hh
  rcases hxz.2 with hrow|hrev'
  · have hnyz : ¬y.val.1=z.val.1 := fun he=>hh (hrow.trans he.symm)
    have hyzr := hyz.2.resolve_left hnyz
    have he : x=z := Subtype.ext
      (Prod.ext (hrev.1.trans hyzr.2) (hrev.2.trans hyzr.1))
    exact hxz.1 he
  · have he : y=z := Subtype.ext
      (Prod.ext (hrev.2.symm.trans hrev'.2) (hrev.1.symm.trans hrev'.1))
    exact hyz.1 he

theorem trunc_triangle_row_aux (x y z : TruncatedV)
    (hxy : truncGraph.Adj x y) (hxz : truncGraph.Adj x z)
    (hyz : truncGraph.Adj y z) : x.val.1=y.val.1 ∧ x.val.1=z.val.1 :=
  ⟨trunc_triangle_row_left x y z hxy hxz hyz,
    trunc_triangle_row_left x z y hxz hxy hyz.symm⟩

/-- Only four triangles, proved by their actual vertices, not by enumerating
   all pairs of subsets of twelve vertices. -/
theorem trunc_triangle_row (S : Finset TruncatedV) (hs : truncGraph.IsNClique 3 S) :
    ∃ i : Fin 4,S=truncRow i := by
  have hS := hs.card_eq
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ :=
    Finset.two_lt_card.mp (show 2<S.card by omega)
  have hsub : ({x,y,z} : Finset TruncatedV)⊆S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  have hcard : ({x,y,z} : Finset TruncatedV).card=3 := by simp [hxy,hxz,hyz]
  have heq : ({x,y,z} : Finset TruncatedV)=S :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hrow := trunc_triangle_row_aux x y z
    (hs.isClique hx hy hxy) (hs.isClique hx hz hxz) (hs.isClique hy hz hyz)
  refine ⟨x.val.1,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro w hw
    rw [←heq] at hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases hw with rfl|rfl|rfl
    · rfl
    · exact hrow.1.symm
    · exact hrow.2.symm
  · simp [trunc_row_card,hS]

theorem trunc_no_two_triangles : NoTwoTriangles truncGraph := by
  intro S T hS hT hdis
  obtain ⟨i,hi⟩ := trunc_triangle_row S hS
  obtain ⟨j,hj⟩ := trunc_triangle_row T hT
  have hij : i≠j := by
    intro h
    subst j
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(truncRow i).card by rw [trunc_row_card]; decide)
    exact Finset.disjoint_left.mp hdis (hi.symm ▸ hx) (hj.symm ▸ hx)
  let x : TruncatedV := ⟨(i,j),hij⟩
  let y : TruncatedV := ⟨(j,i),hij.symm⟩
  have hxy : x≠y := fun he=>hij (congrArg (fun v : TruncatedV=>v.val.1) he)
  refine ⟨x,?_,y,?_,?_⟩
  · rw [hi]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · rw [hj]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · exact ⟨hxy,Or.inr ⟨rfl,rfl⟩⟩

def truncA : TruncatedV := ⟨(0,1),by decide⟩
def truncB : TruncatedV := ⟨(0,2),by decide⟩
def truncC : TruncatedV := ⟨(0,3),by decide⟩
theorem trunc_no_zero_flow :
    ¬ ∃ f : Assignment TruncatedV,Skew f ∧ SupportedOn truncGraph Finset.univ f ∧
      (∀ v,divOn Finset.univ f v=0) :=
  cubic_triangle_no_zero_flow truncGraph trunc_degree truncA truncB truncC
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem trunc_no_boundary : ¬ ZThreeConnectedOn truncGraph Finset.univ :=
  cubic_triangle_no_zero_boundary truncGraph trunc_degree truncA truncB truncC
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem trunc_no_original_z3 :
    ¬ ∃ A,ExactOrientation truncGraph Finset.univ A ∧ OrientedBoundaryConnected Finset.univ A := by
  rintro ⟨A,hA,hconn⟩
  exact trunc_no_boundary ((boundary_orientation_iff _ _ A hA).mpr hconn)

theorem trunc_has_all_original_hypotheses :
    Fintype.card TruncatedV=12 ∧ NoClaw truncGraph ∧ NoTwoTriangles truncGraph ∧
      (∀ v,3≤truncGraph.degree v) ∧
      ¬ ∃ A,ExactOrientation truncGraph Finset.univ A ∧ OrientedBoundaryConnected Finset.univ A :=
  ⟨trunc_order,trunc_no_claw,trunc_no_two_triangles,fun v=>(trunc_degree v).ge,trunc_no_original_z3⟩

#print axioms degree_three_triangle_no_zero_flow
#print axioms cubic_triangle_no_zero_flow
#print axioms cubic_triangle_no_zero_boundary
#print axioms trunc_no_zero_flow
#print axioms trunc_triangle_row
#print axioms trunc_no_two_triangles
#print axioms trunc_has_all_original_hypotheses
end P074
