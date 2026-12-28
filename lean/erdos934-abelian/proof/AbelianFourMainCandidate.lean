/-
Degree-four exact extremum, same native dependency chain and stored
p=2 critical rejection shards. UNCOMPILED formal proof candidate.
-/
import AbelianFourWinnerCandidate

namespace Erdos934.AbelianSix

section SignedTransport
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {p : ℕ}

theorem signedK_transport (e : G ≃+ H) (g : Fin p → G) :
    SignedK (e ∘ g) = e '' SignedK g := by
  ext y
  constructor
  · rintro ⟨i,hi|hi⟩
    · exact ⟨g i,⟨i,Or.inl rfl⟩,hi.symm⟩
    · exact ⟨-(g i),⟨i,Or.inr rfl⟩,by simpa using hi.symm⟩
  · rintro ⟨x,⟨i,rfl|rfl⟩,rfl⟩
    · exact ⟨i,Or.inl rfl⟩
    · exact ⟨i,Or.inr (map_neg e _)⟩

theorem covers_signedK_transport (e : G ≃+ H) (g : Fin p → G) :
    Covers (SignedK (e ∘ g)) ↔ Covers (SignedK g) := by
  rw [signedK_transport,covers_transport]

end SignedTransport

section ModeBound
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {p r : ℕ}

theorem represented_four_mode_bound (g : Fin p → G) (h : Fin r → G)
    (hh : ∀ j, h j = -(h j)) (hc : Covers (representedGenerators g h : Set G))
    (hpos : 0 < 2*p+r) (hmax : 2*p+r ≤ 4) :
    Fintype.card G ≤ 16 ∨ (p=2 ∧ r=0 ∧ Fintype.card G≤23) := by
  have hd : (p=0 ∧ r=1) ∨
      (p=0 ∧ r=2) ∨
      (p=0 ∧ r=3) ∨
      (p=0 ∧ r=4) ∨
      (p=1 ∧ r=0) ∨
      (p=1 ∧ r=1) ∨
      (p=1 ∧ r=2) ∨
      (p=2 ∧ r=0) := by omega
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
  · right
    refine ⟨rfl,rfl,?_⟩
    rw [←lift_int_2_0]
    exact represented_card_le_shift g h hh hc (unitInt 0) (unitInt_mem 2 0 0)

end ModeBound

/-- The p=2 certificate at critical order 21 contains exactly the 9
    already established positive winners. This is simple concrete list
    membership transport, not another graph search. -/
theorem d4_winner_codes (a b : Fin 21)
    (h : (a,b) ∈ ProofData.D4_C21.W) : (a.val,b.val) ∈ winning21 := by
  simp only [ProofData.D4_C21.W,List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals decide

theorem cyclic21_cover_class (g : Fin 2 → Cyclic21) (hg : DistinctPairs g)
    (hc : Covers (SignedK g)) :
    Nonempty (SimpleGraph.addCayley (SignedK g) ≃g graph21 rep21A) ∨
      Nonempty (SimpleGraph.addCayley (SignedK g) ≃g graph21 rep21B) := by
  obtain ⟨a,b,hm,_,hs⟩ := ProofData.D4_C21.normalize_cover g hg hc
  let t : PairCode := (a.val,b.val)
  have hmem : t∈winning21 := d4_winner_codes a b hm
  have heq : ProofData.D4_C21.decode ∘ tuple2 a b = pair21 t := by
    funext i; fin_cases i <;> simp [ProofData.D4_C21.decode,cyclicDecode,tuple2,pair21,t]
  have hGraph : SimpleGraph.addCayley (SignedK g) = graph21 t := by
    rw [←hs,heq]
    change SimpleGraph.addCayley (SignedK (pair21 t)) =
      SimpleGraph.addCayley (signedFinK (pair21 t) : Set Cyclic21)
    rw [signedFinK_coe]
  rw [hGraph]
  rcases listed_winner21_iso t hmem with ha | hb
  · obtain ⟨e⟩ := ha
    exact Or.inl ⟨e.symm⟩
  · obtain ⟨e⟩ := hb
    exact Or.inr ⟨e.symm⟩

section UpperBound
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem abelian4_order_classification (S : Finset G)
    (h0 : 0∉S) (hneg : ∀ x∈S,-x∈S)
    (hconn : (Cay S).Connected)
    (hdegree : ∀ v : G, (Cay S).degree v≤4)
    (hline : ∀ e f : (Cay S).edgeSet, (Cay S).lineGraph.edist e f≤3) :
    Fintype.card G<21 ∨
      (Fintype.card G=21 ∧
        (Nonempty (Cay S ≃g graph21 rep21A) ∨ Nonempty (Cay S ≃g graph21 rep21B))) := by
  have hSmax : S.card≤4 := by simpa [cayley_degree S h0 hneg] using hdegree (0:G)
  by_cases hEmpty : S.card=0
  · exact Or.inl (by have := empty_cayley_card S hEmpty hconn; omega)
  have cov : Covers (S : Set G) := native_line_bound_imp_covers h0 hneg hline
  obtain ⟨p,r,g,h,hD,hh,hg₀,hg₁,hS⟩ := represented_symmetric_set S hneg
  have covRep : Covers (representedGenerators g h : Set G) := by rw [hS]; exact cov
  rcases represented_four_mode_bound g h hh covRep (by omega) (by omega) with small | ⟨rfl,rfl,h23⟩
  · exact Or.inl (by omega)
  · by_cases hlo : 21≤Fintype.card G
    · have hgen : representedGenerators g h = signedFinK g := by
        ext x; simp [representedGenerators,signedFinK]
      have hSset : (S : Set G) = SignedK g := by rw [←hS,hgen,signedFinK_coe]
      have hC : Covers (SignedK g) := hSset ▸ cov
      have hg : DistinctPairs g := ⟨hg₀,hg₁⟩
      obtain ⟨e⟩ := small_critical_cyclic G hlo h23
      have hc' : Covers (SignedK (e ∘ g)) := (covers_signedK_transport e g).mpr hC
      have hn : Fintype.card G=21 := ProofData.cyclic2_critical _ hlo h23 (e ∘ g)
        (distinct_transport e g hg) hc'
      have e21 : G ≃+ Cyclic21 :=
        Eq.mp (congrArg (fun n : ℕ => G ≃+ ZMod n) hn) e
      have hc21 := (covers_signedK_transport e21 g).mpr hC
      have iso : Cay S ≃g SimpleGraph.addCayley (SignedK (e21 ∘ g)) := by
        have iso' := native_cayley_iso e21 (S : Set G)
        rw [hSset,←signedK_transport] at iso'
        change SimpleGraph.addCayley (S : Set G) ≃g SimpleGraph.addCayley (SignedK (e21 ∘ g))
        rw [hSset]
        exact iso'
      refine Or.inr ⟨hn,?_⟩
      rcases cyclic21_cover_class (e21 ∘ g) (distinct_transport e21 g hg) hc21 with ha | hb
      · obtain ⟨f⟩ := ha
        exact Or.inl ⟨iso.trans f⟩
      · obtain ⟨f⟩ := hb
        exact Or.inr ⟨iso.trans f⟩
    · exact Or.inl (by omega)

theorem abelian4_edge_upper (S : Finset G)
    (h0 : 0∉S) (hneg : ∀ x∈S,-x∈S)
    (hconn : (Cay S).Connected) (hdegree : ∀ v : G, (Cay S).degree v≤4)
    (hline : ∀ e f : (Cay S).edgeSet, (Cay S).lineGraph.edist e f≤3) :
    (Cay S).edgeFinset.card≤42 := by
  have hv : Fintype.card G≤21 := by
    rcases abelian4_order_classification S h0 hneg hconn hdegree hline with h|⟨h,_⟩ <;> omega
  have hd : S.card≤4 := by simpa [cayley_degree S h0 hneg] using hdegree (0:G)
  have he := cayley_twice_edges S h0 hneg
  have hm := Nat.mul_le_mul hv hd
  omega

theorem abelian4_maximizers_iff (S : Finset G)
    (h0 : 0∉S) (hneg : ∀ x∈S,-x∈S)
    (hconn : (Cay S).Connected) (hdegree : ∀ v : G, (Cay S).degree v≤4)
    (hline : ∀ e f : (Cay S).edgeSet, (Cay S).lineGraph.edist e f≤3) :
    (Cay S).edgeFinset.card=42 ↔
      (Nonempty (Cay S ≃g graph21 rep21A) ∨ Nonempty (Cay S ≃g graph21 rep21B)) := by
  constructor
  · intro he
    rcases abelian4_order_classification S h0 hneg hconn hdegree hline with h|⟨_,hi⟩
    · have hd : S.card≤4 := by simpa [cayley_degree S h0 hneg] using hdegree (0:G)
      have hb := cayley_twice_edges S h0 hneg
      have hm := Nat.mul_le_mul (show Fintype.card G≤20 by omega) hd
      omega
    · exact hi
  · intro hi
    rcases hi with ha | hb
    · obtain ⟨e⟩ := ha
      exact e.card_edgeFinset_eq.trans rep21A_edges
    · obtain ⟨e⟩ := hb
      exact e.card_edgeFinset_eq.trans rep21B_edges
end UpperBound

#print axioms abelian4_order_classification
#print axioms abelian4_edge_upper
#print axioms abelian4_maximizers_iff
#print axioms rep21A_edges
#print axioms rep21B_edges
#print axioms degree4_representatives_noniso
end Erdos934.AbelianSix
