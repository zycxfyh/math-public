import LovaszBipartiteBasisFinal

namespace LovaszMin.BipartiteBasis
open Classical Relation
open scoped BigOperators
noncomputable section
universe u v

theorem cubic_tree_card {A I : Type*} [Fintype A] [Fintype I] (T : SimpleGraph A)
    (ht : T.IsTree) (rs : I→A)
    (hd : 2≤(Finset.univ.image rs).card)
    (hdeg : ∀ a,T.degree a=if Unmarked rs a then 3 else 1) :
    Fintype.card (A⊕T.edgeSet)=4*(Finset.univ.image rs).card-5 := by
  let X := Finset.univ.image rs
  have hX (a : A) : Unmarked rs a ↔ a∉X := by
    simp [X,Unmarked,Finset.mem_image]
  have hf : ∀ a,T.degree a=(if a∈X then 1 else 3) := by
    intro a
    rw [hdeg,hX]
    by_cases ha:a∈X <;> simp [ha]
  have hsum : (∑ a,T.degree a) = X.card+3*(Fintype.card A-X.card) := by
    simp_rw [hf]
    rw [Finset.sum_ite]
    have h1 : (Finset.univ.filter (fun a=>a∈X))=X := by ext a; simp
    have h2 : (Finset.univ.filter (fun a=>a∉X))=Finset.univ\X := by ext a; simp
    rw [h1,h2]
    simp [Finset.card_sdiff,Nat.mul_comm]
  have he := ht.card_edgeFinset
  have hhand := T.sum_degrees_eq_twice_card_edges
  rw [hsum] at hhand
  have hs : X.card≤Fintype.card A := Finset.card_le_univ _
  rw [Fintype.card_sum,T.card_edgeSet]
  change 2≤X.card at hd
  change Fintype.card A+T.edgeFinset.card=4*X.card-5
  omega

/-- Equality in the sharp basis order bound is exactly subdivision of
a full cubic tree having the distinct deletion marks as its leaves. -/
theorem maximum_iff_cubic_greg {V : Type u} {I : Type v} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (roots : I→V) (i0 : I)
    (hd : 2≤(Finset.univ.image roots).card) :
    (NativeBipartite G ∧ Basis (mark G roots) ∧
      Fintype.card V=4*(Finset.univ.image roots).card-5) ↔
      ∃ (A : Type u) (fa : Fintype A) (T : SimpleGraph A) (rs : I→A)
        (e : onceSub T ≃g G), T.IsTree ∧ (∀ i,e (.inl (rs i))=roots i) ∧
        ∀ a,T.degree a=if Unmarked rs a then 3 else 1 := by
  constructor
  · rintro ⟨hb,hB,hmax⟩
    exact maximal_basis_greg_degrees G roots i0 hb hB hd hmax
  · rintro ⟨A,fa,T,rs,e,ht,hr,hdeg⟩
    let := fa
    have hhi : ∀ a,Unmarked rs a→3≤T.degree a := by intro a h; simp [hdeg,h]
    obtain ⟨hb,hB⟩ := (bipartite_basis_iff_greg G roots i0).mpr ⟨A,fa,T,rs,e,ht,hr,hhi⟩
    have hcards : (Finset.univ.image rs).card=(Finset.univ.image roots).card := by
      let f (a : A) := e (.inl a)
      have heq : (Finset.univ.image rs).image f=Finset.univ.image roots := by
        rw [Finset.image_image]
        have hh : f∘rs=roots := funext hr
        rw [hh]
      have hinj : Function.Injective f := e.injective.comp Sum.inl_injective
      rw [←heq,Finset.card_image_of_injective _ hinj]
    exact ⟨hb,hB,(Fintype.card_congr e.toEquiv).symm.trans (by
      rw [cubic_tree_card T ht rs (by rwa [hcards]) hdeg,hcards])⟩

theorem Step.bipartite_back {I : Type*} {A B : MarkedGraph I} (h : Step A B)
    (hb : NativeBipartite B.G) : NativeBipartite A.G := by
  obtain ⟨c,hc⟩ := hb
  cases h with
  | edge a b he e hr =>
    exact ⟨c∘e,fun x y h=>hc _ _ (e.map_adj_iff.mpr h).1⟩
  | pair e hr =>
    exact ⟨fun x=>c (e (.inl x)),fun x y h=>hc _ _ (e.map_adj_iff.mpr h)⟩
  | subdivision a b he e hr =>
    refine ⟨fun x=>c (e (.inl x)),?_⟩
    intro x y h
    by_cases hxy : (x=a ∧ y=b) ∨ (x=b ∧ y=a)
    · have h1 := hc _ _ (e.map_adj_iff.mpr (show (subdivide A.G a b).Adj (.inl a) (.inr false) from rfl))
      have h2 := hc _ _ (e.map_adj_iff.mpr (show (subdivide A.G a b).Adj (.inr false) (.inr true) from by simp [subdivide]))
      have h3 := hc _ _ (e.map_adj_iff.mpr (show (subdivide A.G a b).Adj (.inr true) (.inl b) from rfl))
      have h4 : c (e (.inl a))≠c (e (.inl b)) := by
        cases ha:c (e (.inl a)) <;> cases hf:c (e (.inr false)) <;>
          cases ht:c (e (.inr true)) <;> cases hb:c (e (.inl b)) <;> simp_all
      rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h4
      · exact h4.symm
    · exact hc _ _ (e.map_adj_iff.mpr ⟨h,hxy⟩)

theorem chain_bipartite_back {I : Type*} {A B : MarkedGraph I} (h : TransGen Step A B)
    (hb : NativeBipartite B.G) : NativeBipartite A.G := by
  induction h with
  | single h=>exact h.bipartite_back hb
  | tail _ h ih=>exact ih (h.bipartite_back hb)

theorem basis_restricted_bipartite {I : Type*} (B : MarkedGraph I) (hb : NativeBipartite B.G) :
    Basis B ↔ Admissible B ∧ ¬∃ A,NativeBipartite A.G ∧ Admissible A ∧ TransGen Step A B := by
  unfold Basis
  constructor
  · rintro ⟨ha,hn⟩
    exact ⟨ha,fun ⟨A,_,hA,h⟩=>hn ⟨A,hA,h⟩⟩
  · rintro ⟨ha,hn⟩
    exact ⟨ha,fun ⟨A,hA,h⟩=>hn ⟨A,chain_bipartite_back h hb,hA,h⟩⟩

#print axioms maximum_iff_cubic_greg
#print axioms basis_restricted_bipartite
end
end LovaszMin.BipartiteBasis
