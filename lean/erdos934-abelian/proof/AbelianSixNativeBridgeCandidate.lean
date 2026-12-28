/-
Erdos #934 -- native graph / algebra bridge.
UNCOMPILED supplementary proof candidate. Not a kernel-accepted result.
Imports the independent core candidate from the adjacent directory.
No graph enumeration, new dependency, or solver invocation.
Pinned Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
-/
import AbelianSixCoreCandidate
import Mathlib.Combinatorics.SimpleGraph.Metric

open scoped DirectSum
namespace Erdos934.AbelianSix

/-- Reflexive one-step relation, so repeated endpoint/edges are not lost. -/
def StepEq {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

def Near2 {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ w, StepEq G u w ∧ StepEq G w v

section LineMetric
variable {V : Type*} {G : SimpleGraph V}

/-- Two endpoints of a native Mathlib edge are equal or adjacent. -/
private theorem edge_step {e : G.edgeSet} {u v : V}
    (hu : u ∈ (e : Sym2 V)) (hv : v ∈ (e : Sym2 V)) : StepEq G u v := by
  by_cases h : u = v
  · exact Or.inl h
  · exact Or.inr (SimpleGraph.adj_iff_exists_edge.mpr ⟨h, e.val, e.property, hu, hv⟩)

/-- A shared endpoint implies line distance <= 1, including identical edges. -/
private theorem shared_edist {e f : G.edgeSet} {v : V}
    (he : v ∈ (e : Sym2 V)) (hf : v ∈ (f : Sym2 V)) :
    G.lineGraph.edist e f ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  by_cases h : e = f
  · exact Or.inr h
  · exact Or.inl (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h, v, he, hf⟩)

/-- A bounded native line walk supplies two actual endpoints linked by
    at most two native graph edges.  The 0,1,2,3 cases are explicit;
    no assumption that the line walk is simple is needed. -/
theorem line_walk_endpoints {e f : G.edgeSet} (p : G.lineGraph.Walk e f)
    (hp : p.length ≤ 3) :
    ∃ u v : V, u ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) ∧ Near2 G u v := by
  cases p with
  | nil =>
    let u := e.val.out.1
    have hu : u ∈ (e : Sym2 V) := Sym2.out_fst_mem e.val
    exact ⟨u, u, hu, hu, u, Or.inl rfl, Or.inl rfl⟩
  | cons h₀ p =>
    obtain ⟨_, u, heu, hmu⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h₀
    cases p with
    | nil =>
      exact ⟨u, u, heu, hmu, u, Or.inl rfl, Or.inl rfl⟩
    | cons h₁ p =>
      obtain ⟨_, v, hmv, hnv⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h₁
      cases p with
      | nil =>
        exact ⟨u, v, heu, hnv, v, edge_step hmu hmv, Or.inl rfl⟩
      | cons h₂ p =>
        obtain ⟨_, w, hnw, hfw⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h₂
        cases p with
        | nil =>
          exact ⟨u, w, heu, hfw, v, edge_step hmu hmv, edge_step hnv hnw⟩
        | cons h₃ p =>
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega

theorem line_edist_imp_endpoints {e f : G.edgeSet}
    (h : G.lineGraph.edist e f ≤ 3) :
    ∃ u v : V, u ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) ∧ Near2 G u v := by
  have htop : G.lineGraph.edist e f ≠ ⊤ := by
    intro he
    rw [he] at h
    norm_num at h
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
  rw [← hp] at h
  have hlen : p.length ≤ 3 := by exact_mod_cast h
  exact line_walk_endpoints p hlen

/-- Converse.  Up to two real graph edges are inserted between e and f;
    if an inserted edge equals its neighbor, the shared bound remains valid. -/
theorem endpoints_imp_line_edist {e f : G.edgeSet} {u v : V}
    (he : u ∈ (e : Sym2 V)) (hf : v ∈ (f : Sym2 V)) (h : Near2 G u v) :
    G.lineGraph.edist e f ≤ 3 := by
  rcases h with ⟨w, h₁, h₂⟩
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · subst w
    subst v
    exact (shared_edist he hf).trans (by norm_num)
  · subst w
    let a : G.edgeSet := ⟨s(u,v), (SimpleGraph.mem_edgeSet _).mpr h₂⟩
    have hA : G.lineGraph.edist e a ≤ 1 := shared_edist he (Sym2.mem_mk_left u v)
    have hB : G.lineGraph.edist a f ≤ 1 := shared_edist (Sym2.mem_mk_right u v) hf
    calc
      G.lineGraph.edist e f ≤ G.lineGraph.edist e a + G.lineGraph.edist a f :=
        G.lineGraph.edist_triangle
      _ ≤ (1 : ℕ∞) + 1 := add_le_add hA hB
      _ ≤ 3 := by norm_num
  · subst v
    let a : G.edgeSet := ⟨s(u,w), (SimpleGraph.mem_edgeSet _).mpr h₁⟩
    have hA : G.lineGraph.edist e a ≤ 1 := shared_edist he (Sym2.mem_mk_left u w)
    have hB : G.lineGraph.edist a f ≤ 1 := shared_edist (Sym2.mem_mk_right u w) hf
    calc
      G.lineGraph.edist e f ≤ G.lineGraph.edist e a + G.lineGraph.edist a f :=
        G.lineGraph.edist_triangle
      _ ≤ (1 : ℕ∞) + 1 := add_le_add hA hB
      _ ≤ 3 := by norm_num
  · let a : G.edgeSet := ⟨s(u,w), (SimpleGraph.mem_edgeSet _).mpr h₁⟩
    let b : G.edgeSet := ⟨s(w,v), (SimpleGraph.mem_edgeSet _).mpr h₂⟩
    have hA : G.lineGraph.edist e a ≤ 1 := shared_edist he (Sym2.mem_mk_left u w)
    have hB : G.lineGraph.edist a b ≤ 1 :=
      shared_edist (Sym2.mem_mk_right u w) (Sym2.mem_mk_left w v)
    have hC : G.lineGraph.edist b f ≤ 1 := shared_edist (Sym2.mem_mk_right w v) hf
    calc
      G.lineGraph.edist e f
          ≤ G.lineGraph.edist e a + G.lineGraph.edist a f :=
        G.lineGraph.edist_triangle
      _ ≤ G.lineGraph.edist e a +
          (G.lineGraph.edist a b + G.lineGraph.edist b f) :=
        add_le_add (le_refl _) G.lineGraph.edist_triangle
      _ ≤ (1 : ℕ∞) + (1 + 1) := add_le_add hA (add_le_add hB hC)
      _ ≤ 3 := by norm_num

theorem line_edist_iff_endpoints {e f : G.edgeSet} :
    G.lineGraph.edist e f ≤ 3 ↔
      ∃ u v : V, u ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V) ∧ Near2 G u v := by
  constructor
  · exact line_edist_imp_endpoints
  · rintro ⟨u,v,hu,hv,h⟩
    exact endpoints_imp_line_edist hu hv h

end LineMetric

section CayleyBridge
variable {G : Type*} [AddCommGroup G] {S : Set G}

theorem cayley_difference
    (h0 : 0 ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) {u v : G} :
    (SimpleGraph.addCayley S).Adj u v ↔ v-u ∈ S := by
  rw [SimpleGraph.addCayley_adj]
  rw [show -u+v = v-u by abel, show -v+u = -(v-u) by abel]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa using hneg _ h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro he
    exact h0 (by simpa [he] using h)

private theorem cayley_near2_ball2
    (h0 : 0 ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) {u v : G} :
    Near2 (SimpleGraph.addCayley S) u v ↔ Ball2 S (v-u) := by
  rw [ball2_difference]
  constructor
  · rintro ⟨w, hu, hv⟩
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((cayley_difference h0 hneg).mp hv))
    · exact Or.inr (Or.inl ((cayley_difference h0 hneg).mp hu))
    · exact Or.inr (Or.inr ⟨w, (cayley_difference h0 hneg).mp hu,
        (cayley_difference h0 hneg).mp hv⟩)
  · rintro (rfl | h | ⟨w,hu,hv⟩)
    · exact ⟨v, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨v, Or.inr ((cayley_difference h0 hneg).mpr h), Or.inl rfl⟩
    · exact ⟨w, Or.inr ((cayley_difference h0 hneg).mpr hu),
          Or.inr ((cayley_difference h0 hneg).mpr hv)⟩

/-- The necessary direction attaches the exact finite rejection test to
    the actual native line graph (extended distance, not junk-zero dist). -/
theorem native_line_bound_imp_covers
    (h0 : 0 ∉ S) (hneg : ∀ x ∈ S, -x ∈ S)
    (hD : ∀ e f : (SimpleGraph.addCayley S).edgeSet,
      (SimpleGraph.addCayley S).lineGraph.edist e f ≤ 3) :
    Covers S := by
  intro s hs t ht x
  let A := SimpleGraph.addCayley S
  have hA : A.Adj 0 s := (cayley_difference h0 hneg).mpr (by simpa using hs)
  have hB : A.Adj x (x+t) := (cayley_difference h0 hneg).mpr (by
    rw [show x+t-x=t by abel]; exact ht)
  let e : A.edgeSet := ⟨s(0,s), (SimpleGraph.mem_edgeSet _).mpr hA⟩
  let f : A.edgeSet := ⟨s(x,x+t), (SimpleGraph.mem_edgeSet _).mpr hB⟩
  obtain ⟨u,v,hu,hv,hn⟩ := line_edist_imp_endpoints (hD e f)
  change u ∈ s(0,s) at hu
  change v ∈ s(x,x+t) at hv
  rw [Sym2.mem_iff] at hu hv
  have hb := (cayley_near2_ball2 h0 hneg).mp hn
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Or.inl (by simpa using hb)
  · exact Or.inr (Or.inl (by simpa using hb))
  · exact Or.inr (Or.inr (Or.inl hb))
  · exact Or.inr (Or.inr (Or.inr hb))

/-- The sufficient direction connects actual positive maximizers.  Arbitrary
    edges are represented by their native symmetric-pair endpoints; translation
    uses only the equations in the displayed calc steps. -/
theorem covers_imp_native_line_bound
    (h0 : 0 ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) (hC : Covers S) :
    ∀ e f : (SimpleGraph.addCayley S).edgeSet,
      (SimpleGraph.addCayley S).lineGraph.edist e f ≤ 3 := by
  intro e f
  let a := e.val.out.1
  let b := e.val.out.2
  let c := f.val.out.1
  let d := f.val.out.2
  have he : s(a,b) = e.val := Sym2.mk_fst_out_snd_out e.val
  have hf : s(c,d) = f.val := Sym2.mk_fst_out_snd_out f.val
  have hab : (SimpleGraph.addCayley S).Adj a b :=
    (SimpleGraph.mem_edgeSet _).mp (by rw [he]; exact e.property)
  have hcd : (SimpleGraph.addCayley S).Adj c d :=
    (SimpleGraph.mem_edgeSet _).mp (by rw [hf]; exact f.property)
  have hs : b-a ∈ S := (cayley_difference h0 hneg).mp hab
  have ht : d-c ∈ S := (cayley_difference h0 hneg).mp hcd
  have h := hC (b-a) hs (d-c) ht (c-a)
  change Four S (b-a) (d-c) (c-a) at h
  unfold Four at h
  rw [show c-a+(d-c)=d-a by abel,
      show c-a-(b-a)=c-b by abel,
      show d-a-(b-a)=d-b by abel] at h
  have ha : a ∈ (e : Sym2 G) := Sym2.out_fst_mem e.val
  have hb : b ∈ (e : Sym2 G) := Sym2.out_snd_mem e.val
  have hc : c ∈ (f : Sym2 G) := Sym2.out_fst_mem f.val
  have hd : d ∈ (f : Sym2 G) := Sym2.out_snd_mem f.val
  rcases h with h | h | h | h
  · exact endpoints_imp_line_edist ha hc ((cayley_near2_ball2 h0 hneg).mpr h)
  · exact endpoints_imp_line_edist ha hd ((cayley_near2_ball2 h0 hneg).mpr h)
  · exact endpoints_imp_line_edist hb hc ((cayley_near2_ball2 h0 hneg).mpr h)
  · exact endpoints_imp_line_edist hb hd ((cayley_near2_ball2 h0 hneg).mpr h)

theorem native_line_bound_iff_covers
    (h0 : 0 ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) :
    (∀ e f : (SimpleGraph.addCayley S).edgeSet,
      (SimpleGraph.addCayley S).lineGraph.edist e f ≤ 3) ↔ Covers S :=
  ⟨native_line_bound_imp_covers h0 hneg, covers_imp_native_line_bound h0 hneg⟩

end CayleyBridge

section EquivTransport
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem ball2_transport (e : G ≃+ H) (S : Set G) (x : G) :
    Ball2 (e '' S) (e x) ↔ Ball2 S x := by
  constructor
  · rintro (h | ⟨u,hu,he⟩ | ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,h⟩)
    · exact Or.inl (e.injective (by simpa using h))
    · exact Or.inr (Or.inl ((e.injective he) ▸ hu))
    · exact Or.inr (Or.inr ⟨u,hu,v,hv,e.injective (by simpa using h)⟩)
  · rintro (rfl | h | ⟨u,hu,v,hv,rfl⟩)
    · exact Or.inl (map_zero e)
    · exact Or.inr (Or.inl ⟨x,h,rfl⟩)
    · exact Or.inr (Or.inr ⟨e u,⟨u,hu,rfl⟩,e v,⟨v,hv,rfl⟩,(map_add e u v).symm⟩)

theorem four_transport (e : G ≃+ H) (S : Set G) (s t x : G) :
    Four (e '' S) (e s) (e t) (e x) ↔ Four S s t x := by
  simp only [Four, ← map_add, ← map_sub, ball2_transport]

theorem covers_transport (e : G ≃+ H) (S : Set G) :
    Covers (e '' S) ↔ Covers S := by
  constructor
  · intro h s hs t ht x
    exact (four_transport e S s t x).mp
      (h (e s) ⟨s,hs,rfl⟩ (e t) ⟨t,ht,rfl⟩ (e x))
  · intro h a ha b hb y
    rcases ha with ⟨s,hs,he⟩
    rcases hb with ⟨t,ht,hf⟩
    obtain ⟨x,hx⟩ := e.surjective y
    rw [← he, ← hf, ← hx]
    exact (four_transport e S s t x).mpr (h s hs t ht x)

theorem signed_transport (e : G ≃+ H) (g : Fin 3 → G) :
    Signed (e ∘ g) = e '' Signed g := by
  ext y
  constructor
  · rintro ⟨i,hi|hi⟩
    · exact ⟨g i,⟨i,Or.inl rfl⟩,hi.symm⟩
    · exact ⟨-(g i),⟨i,Or.inr rfl⟩,by simpa using hi.symm⟩
  · rintro ⟨x,⟨i,rfl|rfl⟩,rfl⟩
    · exact ⟨i,Or.inl rfl⟩
    · exact ⟨i,Or.inr (map_neg e _)⟩

theorem signed_covers_transport (e : G ≃+ H) (g : Fin 3 → G) :
    Covers (Signed (e ∘ g)) ↔ Covers (Signed g) := by
  rw [signed_transport, covers_transport]

end EquivTransport

section ElementaryFactors

/-- Recover prime-power factors >1 from the actual structure theorem,
    rather than using its convenient primed corollary which erases the
    prime-power information.  The only discarded coordinates are ZMod 1;
    no nontrivial component is discarded or postulated. -/
noncomputable def dropZeroExponents {ι : Type} (p k : ι → ℕ) :
    (∀ i, ZMod (p i ^ k i)) ≃+
      (∀ i : {i // k i ≠ 0}, ZMod (p i.val ^ k i.val)) := by
  classical
  refine
    { toFun := fun f i => f i.val
      invFun := fun f i => if h : k i ≠ 0 then f ⟨i,h⟩ else 0
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro f
    funext i
    by_cases hi : k i ≠ 0
    · simp [hi]
    · have hz : k i = 0 := not_ne_iff.mp hi
      have hSub : Subsingleton (ZMod (p i ^ k i)) :=
        ZMod.subsingleton_iff.mpr (by simp [hz])
      exact hSub.elim _ _
  · intro f
    funext i
    simp [i.property]
  · intro f g
    rfl

theorem native_prime_power_product (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p k : ι → ℕ),
      (∀ i, (p i).Prime ∧ 0 < k i) ∧
        Nonempty (G ≃+ (∀ i, ZMod (p i ^ k i))) := by
  classical
  obtain ⟨ι, hι, p, hp, k, ⟨e⟩⟩ :=
    AddCommGroup.equiv_directSum_zmod_of_finite G
  letI : Fintype ι := hι
  refine ⟨{i : ι // k i ≠ 0}, inferInstance, fun i => p i.val,
    fun i => k i.val, ?_, ⟨?_⟩⟩
  · intro i
    exact ⟨hp i.val, Nat.pos_of_ne_zero i.property⟩
  · exact (e.trans (DirectSum.addEquivProd _)).trans (dropZeroExponents p k)

/-
Remaining native decomposition:
  1. use Fintype.equivFin, finite-product cardinality (ZMod.card), and
     List.ofFn then native List.mergeSort_perm / List.pairwise_mergeSort'
     to feed critical_catalog_complete.  The sorted list type must reindex
     the *actual* dependent Pi factors through the same permutation.
  2. For each of the finite 24 shapes use native ZMod.chineseRemainder
     (coprime certificate by decide), explicit product/permutation
     equivalences, retaining all non-coprime factors.  The exact cases:
       cyclic: 2*19;3*13;5*8;41;2*3*7;43;4*11;5*9;2*23;47;3*16;49;2*25;3*17.
       nine noncyclic: [2,4,5] -> (1,2,20);
         [2,2,11] -> (1,2,22); [2,3,8] -> (1,2,24);
         [3,3,5] -> (1,3,15); [3,4,4] -> (1,4,12);
         [2,5,5] -> (1,5,10); [7,7] -> (1,7,7);
         [2,2,2,5] -> (2,2,10); [2,2,3,4] -> (2,2,12).
       [2,2,2,2,3] -> CriticalRankFour.  Apply rank_four_cannot_cover
       after signed_covers_transport; do not assert rank <=3 without this.
  3. Low-order exact lift bounds and generator-mode representation still
     need separate proof, as does complete normalized witness domain.
-/

end ElementaryFactors

#print axioms line_edist_iff_endpoints
#print axioms native_line_bound_iff_covers
#print axioms signed_covers_transport
#print axioms native_prime_power_product

end Erdos934.AbelianSix
