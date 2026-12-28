/-
Erdos #934: restricted abelian Cayley max degree <=6 and line diameter <=3.
Full theorem candidate; UNCOMPILED pending all exact native shards and
upstream bridge qualification. No additional graph search. Scope excludes
arbitrary vertex-transitive graphs or the unrestricted original conjecture.
-/
import Erdos934Cert.AllCriticalCases
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
namespace Erdos934.AbelianSix

section NativeDegree
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The actual native graph used in the statement, no surrogate adjacency. -/
abbrev Cay (S : Finset G) : SimpleGraph G :=
  SimpleGraph.addCayley (S : Set G)

theorem cayley_degree (S : Finset G) (h0 : 0 ∉ S)
    (hneg : ∀ x ∈ S, -x ∈ S) (v : G) :
    (Cay S).degree v = S.card := by
  have hfin : (Cay S).neighborFinset v = S.image (fun x => v+x) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    change (SimpleGraph.addCayley (S : Set G)).Adj v w ↔ w ∈ S.image (fun x => v+x)
    rw [cayley_difference h0 hneg]
    change w-v ∈ S ↔ w ∈ S.image (fun x => v+x)
    constructor
    · intro hx
      exact Finset.mem_image.mpr ⟨w-v,hx,by abel⟩
    · rintro hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      have h : v+a-v=a := by abel
      simpa [h] using ha
  rw [←SimpleGraph.card_neighborFinset_eq_degree,hfin]
  exact Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)

theorem cayley_twice_edges (S : Finset G) (h0 : 0 ∉ S)
    (hneg : ∀ x ∈ S, -x ∈ S) :
    2*(Cay S).edgeFinset.card = Fintype.card G * S.card := by
  rw [←(Cay S).sum_degrees_eq_twice_card_edges]
  simp [cayley_degree S h0 hneg,nsmul_eq_mul]

/-- Empty connection set on a connected graph has one vertex.  This
    explicitly handles the vacuous-Covers case, not inferred from it. -/
theorem empty_cayley_card (S : Finset G) (hS : S.card=0) (hc : (Cay S).Connected) :
    Fintype.card G ≤ 1 := by
  have he : S = ∅ := Finset.card_eq_zero.mp hS
  have hb : (⊥ : SimpleGraph G).Connected := by simpa [Cay,he] using hc
  letI : Subsingleton G := (SimpleGraph.connected_bot_iff.mp hb).1
  exact Fintype.card_le_one_iff.mpr (fun a b => Subsingleton.elim a b)

end NativeDegree

section ModeBound
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {p r : ℕ}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem represented_six_mode_bound (g : Fin p → G) (h : Fin r → G)
    (hh : ∀ j, h j = -(h j))
    (hc : Covers (representedGenerators g h : Set G))
    (hpos : 0 < 2*p+r) (hmax : 2*p+r ≤ 6) :
    Fintype.card G ≤ 36 ∨ (p=3 ∧ r=0 ∧ Fintype.card G≤51) := by
  have hd :
      (p=0 ∧ r=1) ∨
      (p=0 ∧ r=2) ∨
      (p=0 ∧ r=3) ∨
      (p=0 ∧ r=4) ∨
      (p=0 ∧ r=5) ∨
      (p=0 ∧ r=6) ∨
      (p=1 ∧ r=0) ∨
      (p=1 ∧ r=1) ∨
      (p=1 ∧ r=2) ∨
      (p=1 ∧ r=3) ∨
      (p=1 ∧ r=4) ∨
      (p=2 ∧ r=0) ∨
      (p=2 ∧ r=1) ∨
      (p=2 ∧ r=2) ∨
      (p=3 ∧ r=0) := by omega
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 0 1 0)
    rw [lift_bit_0_1] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 0 2 0)
    rw [lift_bit_0_2] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 0 3 0)
    rw [lift_bit_0_3] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 0 4 0)
    rw [lift_bit_0_4] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 0 5 0)
    rw [lift_bit_0_5] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 0 6 0)
    rw [lift_bit_0_6] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitInt 0) (unitInt_mem 1 0 0)
    rw [lift_int_1_0] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 1 1 0)
    rw [lift_bit_1_1] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 1 2 0)
    rw [lift_bit_1_2] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 1 3 0)
    rw [lift_bit_1_3] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 1 4 0)
    rw [lift_bit_1_4] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitInt 0) (unitInt_mem 2 0 0)
    rw [lift_int_2_0] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 2 1 0)
    rw [lift_bit_2_1] at hcap
    omega
  · left
    have hcap := represented_card_le_shift g h hh hc (unitBit 0) (unitBit_mem 2 2 0)
    rw [lift_bit_2_2] at hcap
    omega
  · right
    refine ⟨rfl,rfl,?_⟩
    rw [←lift_int_3_0]
    exact represented_card_le_shift g h hh hc (unitInt 0) (unitInt_mem 3 0 0)

end ModeBound

section General
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem distinct_transport {p : ℕ} (e : G ≃+ H) (g : Fin p → G)
    (hg : DistinctPairs g) : DistinctPairs (e ∘ g) := by
  constructor
  · intro i h
    apply hg.1 i
    apply e.injective
    simpa [Function.comp_def] using h
  · intro i j hij
    refine ⟨?_,?_⟩
    · intro he
      exact (hg.2 i j hij).1 (e.injective he)
    · intro he
      apply (hg.2 i j hij).2
      apply e.injective
      simpa [Function.comp_def] using he
end General

section UpperBound
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- All actual connected symmetric zero-free Cayley graphs of max degree
    <=6 and line extended diameter <=3 are strictly below order38, or
    have order38 and are graph-isomorphic to one of the two winners.
    This theorem uses the complete 26-group normalized certificate, not
    merely the list of positive examples. -/
theorem abelian6_order_classification (S : Finset G)
    (h0 : 0∉S) (hneg : ∀ x∈S,-x∈S)
    (hconn : (Cay S).Connected)
    (hdegree : ∀ v : G, (Cay S).degree v ≤ 6)
    (hline : ∀ e f : (Cay S).edgeSet, (Cay S).lineGraph.edist e f ≤ 3) :
    Fintype.card G < 38 ∨
      (Fintype.card G = 38 ∧
        (Nonempty (Cay S ≃g graph38 repA) ∨ Nonempty (Cay S ≃g graph38 repB))) := by
  have hSmax : S.card≤6 := by simpa [cayley_degree S h0 hneg] using hdegree (0:G)
  by_cases hEmpty : S.card=0
  · exact Or.inl (by have := empty_cayley_card S hEmpty hconn; omega)
  have cov : Covers (S : Set G) := native_line_bound_imp_covers h0 hneg hline
  obtain ⟨p,r,g,h,hD,hh,hg₀,hg₁,hS⟩ := represented_symmetric_set S hneg
  have covRep : Covers (representedGenerators g h : Set G) := by rw [hS]; exact cov
  rcases represented_six_mode_bound g h hh covRep (by omega) (by omega) with small | ⟨rfl,rfl,h51⟩
  · exact Or.inl (by omega)
  · by_cases hlo : 38≤Fintype.card G
    · have hgen : representedGenerators g h = signedFin g := by
        ext x; simp [representedGenerators,signedFin]
      have hSset : (S : Set G) = Signed g := by rw [←hS,hgen,signedFin_coe]
      have hC : Covers (Signed g) := hSset ▸ cov
      have hg : DistinctPairs g := ⟨hg₀,hg₁⟩
      rcases critical_group_covering_cases G hlo h51 g hC with he | he
      · obtain ⟨e⟩ := he
        have hc' : Covers (SignedK (e ∘ g)) := (signed_covers_transport e g).mpr hC
        have hd' := distinct_transport e g hg
        obtain ⟨hn,hi⟩ := ProofData.cyclic3_critical _ hlo h51 (e ∘ g) hd' hc'
        have iso : Cay S ≃g SimpleGraph.addCayley (SignedK (e ∘ g)) := by
          have iso' := native_cayley_iso e (S : Set G)
          rw [hSset,←signed_transport] at iso'
          change SimpleGraph.addCayley (S : Set G) ≃g SimpleGraph.addCayley (SignedK (e ∘ g))
          rw [hSset]
          exact iso'
        refine Or.inr ⟨hn,?_⟩
        rcases hi with ha | hb
        · obtain ⟨f⟩ := ha
          exact Or.inl ⟨iso.trans f⟩
        · obtain ⟨f⟩ := hb
          exact Or.inr ⟨iso.trans f⟩
      · obtain ⟨u,v,w,hm,he'⟩ := he
        obtain ⟨e⟩ := he'
        have hc' : Covers (SignedK (e ∘ g)) := (signed_covers_transport e g).mpr hC
        exact False.elim (ProofData.noncyclic3_impossible u v w hm (e ∘ g)
          (distinct_transport e g hg) hc')
    · exact Or.inl (by omega)

theorem abelian6_edge_upper (S : Finset G) (h0 : 0∉S)
    (hneg : ∀ x∈S,-x∈S) (hconn : (Cay S).Connected)
    (hdegree : ∀ v : G, (Cay S).degree v ≤ 6)
    (hline : ∀ e f : (Cay S).edgeSet, (Cay S).lineGraph.edist e f ≤ 3) :
    (Cay S).edgeFinset.card ≤ 114 := by
  have hv : Fintype.card G≤38 := by
    rcases abelian6_order_classification S h0 hneg hconn hdegree hline with h|⟨h,_⟩ <;> omega
  have hd : S.card≤6 := by simpa [cayley_degree S h0 hneg] using hdegree (0:G)
  have he := cayley_twice_edges S h0 hneg
  have hm := Nat.mul_le_mul hv hd
  omega

end UpperBound

section Exemplars

/-- Membership of +1 gives connectivity in the actual cyclic Cayley graph
    by natural-number iteration, not graph-BFS or model evaluation. -/
theorem graph38_connected (t : TripleCode) (h0 : 0 ∉ gen38 t) (h1 : 1 ∈ gen38 t) :
    (graph38 t).Connected := by
  have step (x : Cyclic38) : (graph38 t).Adj x (x+1) := by
    apply (cayley_difference h0 (gen38_neg_closed t)).mpr
    rw [show x+1-x=1 by abel]
    exact h1
  have iter (k : ℕ) : (graph38 t).Reachable 0 (k : Cyclic38) := by
    induction k with
    | zero => simp
    | succ k ih => simpa [Nat.cast_succ] using ih.trans (step (k:Cyclic38)).reachable
  have reach : ∀ x : Cyclic38, (graph38 t).Reachable 0 x := by
    intro x
    simpa using iter x.val
  exact SimpleGraph.Connected.mk (fun x y => (reach x).symm.trans (reach y))

theorem repA_connected : (graph38 repA).Connected := graph38_connected repA (by decide) (by decide)
theorem repB_connected : (graph38 repB).Connected := graph38_connected repB (by decide) (by decide)

theorem repA_degree (v : Cyclic38) : (graph38 repA).degree v = 6 := by
  simpa [repA_gen_card] using cayley_degree (gen38 repA) (by decide) (gen38_neg_closed repA) v
theorem repB_degree (v : Cyclic38) : (graph38 repB).degree v = 6 := by
  simpa [repB_gen_card] using cayley_degree (gen38 repB) (by decide) (gen38_neg_closed repB) v

theorem repA_edges : (graph38 repA).edgeFinset.card = 114 := by
  have h := cayley_twice_edges (gen38 repA) (by decide) (gen38_neg_closed repA)
  change 2*(graph38 repA).edgeFinset.card = Fintype.card Cyclic38 * (gen38 repA).card at h
  rw [repA_gen_card, ZMod.card] at h
  omega
theorem repB_edges : (graph38 repB).edgeFinset.card = 114 := by
  have h := cayley_twice_edges (gen38 repB) (by decide) (gen38_neg_closed repB)
  change 2*(graph38 repB).edgeFinset.card = Fintype.card Cyclic38 * (gen38 repB).card at h
  rw [repB_gen_card, ZMod.card] at h
  omega

end Exemplars

/-- Sharp edge count and both directions of classification of ALL extremizers.
    Together with repA/repB connected, degree and line bound, this states
    existence of two attaining classes and the upper bound; non-isomorphism
    is the independent odd-cycle/colouring theorem. -/
theorem abelian6_maximizers_iff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h0 : 0∉S) (hneg : ∀ x∈S,-x∈S) (hconn : (Cay S).Connected)
    (hdegree : ∀ v : G, (Cay S).degree v≤6)
    (hline : ∀ e f : (Cay S).edgeSet, (Cay S).lineGraph.edist e f≤3) :
    (Cay S).edgeFinset.card = 114 ↔
      (Nonempty (Cay S ≃g graph38 repA) ∨ Nonempty (Cay S ≃g graph38 repB)) := by
  constructor
  · intro he
    rcases abelian6_order_classification S h0 hneg hconn hdegree hline with h|⟨_,hi⟩
    · have hd : S.card≤6 := by simpa [cayley_degree S h0 hneg] using hdegree (0:G)
      have hb := cayley_twice_edges S h0 hneg
      have hm := Nat.mul_le_mul (show Fintype.card G≤37 by omega) hd
      omega
    · exact hi
  · intro hi
    rcases hi with ha | hb
    · obtain ⟨e⟩ := ha
      exact e.card_edgeFinset_eq.trans repA_edges
    · obtain ⟨e⟩ := hb
      exact e.card_edgeFinset_eq.trans repB_edges

#print axioms abelian6_order_classification
#print axioms abelian6_edge_upper
#print axioms abelian6_maximizers_iff
#print axioms repA_edges
#print axioms repB_edges
#print axioms two_representatives_noniso

end Erdos934.AbelianSix
