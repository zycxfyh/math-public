import LovaszExactFiveResource
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
  FourGenericContractionDegree FourGenericContractionMatching FourGenericLowReduction FourGenericHierarchy
  FourGenericRootReduction
noncomputable section

variable {n : Nat} {g : Graph n} {q : Fin 4 → Fin n} {u a b : Fin n}

theorem native_encode_counts {V : Type*} [Fintype V] {N : Nat} (e : V ≃ Fin N)
    (K : SimpleGraph V) (z : Fin 4 → V) :
    ((NativeResource K z).map e.toEmbedding = Resource (encode e K) (e∘z)) ∧
    ((Finset.univ.filter (fun v => 3≤K.degree v)).map e.toEmbedding = High (encode e K)) := by
  have deg (v : V) : degree (encode e K) (e v) = K.degree v := by
    simpa [nativeDegree_eq_mathlib] using degree_transport e K v
  constructor
  · ext w
    simp only [Finset.mem_map,mem_native_resource,Resource,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨v,(h|⟨h,i,hi⟩),rfl⟩
      · exact Or.inl ((deg v).trans h)
      · exact Or.inr ⟨(deg v).trans h,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg e hi⟩⟩
    · intro hw
      let v := e.symm w
      have he:e v=w := e.apply_symm_apply w
      refine ⟨v,?_,he⟩
      rw [←he,deg] at hw
      rcases hw with h|⟨h,hr⟩
      · exact Or.inl h
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hr
        exact Or.inr ⟨h,i,e.injective hi⟩
  · ext w
    simp only [Finset.mem_map,High,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨v,h,rfl⟩
      change 3≤degree (encode e K) (e v)
      rwa [deg]
    · intro h
      let v := e.symm w
      have he:e v=w := e.apply_symm_apply w
      exact ⟨v,by rw [←deg,he];exact h,he⟩

theorem native_encode_tests {V : Type*} [Fintype V] {N : Nat} (e : V ≃ Fin N)
    (K : SimpleGraph V) (z : Fin 4 → V)
    (ha : ∀ i, NativePerfect K {z i})
    (hm : ∀ x y,K.Adj x y → ∃ i,¬NativePerfect (nativeRemove K x y) {z i}) :
    AdmissibleT (encode e K) (marksQ (e∘z)) ∧ MinimalT (encode e K) (marksQ (e∘z)) := by
  have hd : ∀ (i : Fin 4) (v : V), v ∈ ({z i}:Finset V) ↔ marksQ (e∘z) i = some (e v) := by
    intro i v
    simp [marksQ,eq_comm]
  constructor
  · exact fun i => (pairing_transport e K {z i} _ (hd i)).mp (ha i)
  · intro x y he
    obtain ⟨i,hi⟩ := hm (e.symm x) (e.symm y) ((encode_adj e K x y).mp he)
    exact ⟨i,fun hp=> hi ((pairing_transport e (nativeRemove K (e.symm x) (e.symm y))
      {z i} _ (hd i)).mpr (by simpa [encode_remove] using hp))⟩

theorem lower_native {N k : Nat}
    (hb : ∀ (g : Graph N) (ds : Fin 4→Option (Fin N)), AdmissibleT g ds → MinimalT g ds → (High g).card≤k)
    {V : Type*} [Fintype V] (K : SimpleGraph V) (z : Fin 4 → V)
    (hn : Fintype.card V = N) (ha : ∀ i, NativePerfect K {z i})
    (hm : ∀ x y,K.Adj x y → ∃ i,¬NativePerfect (nativeRemove K x y) {z i}) :
    (Finset.univ.filter (fun v=>3≤K.degree v)).card≤k :=
  native_bound_of_labeled hb K (fun i=> {z i}) hn (by intro i;simp)
    (fun i=>(nativePerfect_iff_subgraphMatching K {z i}).mp (ha i))
    (by intro x y he; obtain ⟨i,hi⟩:=hm x y he
        exact ⟨i,fun hp=>hi ((nativePerfect_iff_subgraphMatching _ _).mpr hp)⟩)

/-- Sharp equality at an odd order forces an actual loss-one mid
contraction to a sharp graph of order two less. No nonbipartite or
distinct-root assumption is used. -/
theorem sharp_mid {k : Nat}
    (hb : ∀ (g : Graph (n-2)) (ds : Fin 4→Option (Fin (n-2))),
      AdmissibleT g ds → MinimalT g ds → (High g).card≤k)
    (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (hh : (High g).card=k+1) (hn : k+5<n) :
    ∃ u a b : Fin n, ∃ P : CleanMid g q u a b, (fusedHigh P).card=k := by
  have hc : (RootSet q).card≤4 := Finset.card_image_le.trans (by simp)
  have hex : ∃ u : Fin n, (∀ i,u≠q i) ∧ degree g u<3 := by
    by_contra! H
    have h := nonroot_high_lower g q H
    omega
  obtain ⟨u,hu,hlo⟩ := hex
  obtain ⟨m,hM⟩ := ha 0
  have hret : marksQ q 0 ≠ some u := fun h=>hu 0 (Option.some.inj h).symm
  have hea := (hM.2 u hret).2.2
  have hpos := degree_pos_edge hea
  have hnotleaf : degree g u≠1 := by
    intro hleaf
    obtain ⟨v,hv⟩ := degree_one_has_leaf hleaf
    obtain ⟨hvU,hvl⟩ := unmarked_leaf_is_isolated ha hm hu hv
    let K := cutGraph g u v
    let z := fun i : Fin 4=>rootCut hu hvU i
    have hmin := isolated_pair_minimal hm hu hvU hv
    have hne := adj_ne ((hv v).mpr rfl)
    have hcard : Fintype.card (CutV u v)=n-2 := by
      have h := Fintype.card_congr (insertPairEquiv hne)
      simp at h
      omega
    have hdv := degree_of_leaf hvl
    have hhigh := retained_high_lower (g:=g) (u:=u) (v:=v) (K:=K)
      (by omega) (by omega) (isolated_pair_preserves_degree hv hvl)
    have hup := lower_native hb K z hcard
      (fun i=>isolated_pair_admissible ha hu hvU hv i) hmin
    omega
  obtain ⟨a,hmid⟩ := mid_from_degree_two (by omega : degree g u=2) hea
  let P := cleanMid ha hm hu hmid
  have hhigh := fused_high_loss_le_one P
  have hup := lower_native hb (fusedGraph g P.au P.ab) (projectedRoot P) (fused_card P)
    (fun i=>fused_matching_forward P i (ha i)) (fused_minimal P hm)
  exact ⟨u,a,m u,P,by change (fusedHigh P).card≤k at hup;omega⟩

theorem sharp_descent {k : Nat}
    (hb : ∀ (g : Graph (n-2)) (ds : Fin 4→Option (Fin (n-2))),
      AdmissibleT g ds → MinimalT g ds → (High g).card≤k)
    (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (hh : (High g).card=k+1) (hn : k+5<n) :
    ∃ u a b : Fin n, ∃ P : CleanMid g q u a b, ∃ e : CutV u b ≃ Fin (n-2),
      let K := encode e (fusedGraph g P.au P.ab)
      let z := e∘projectedRoot P
      AdmissibleT K (marksQ z) ∧ MinimalT K (marksQ z) ∧
      (High K).card=k ∧ (Resource K z).card=(Resource g q).card+1 := by
  obtain ⟨u,a,b,P,h⟩ := sharp_mid hb ha hm hh hn
  let e : CutV u b ≃ Fin (n-2) := (Fintype.equivFin _).trans (finCongr (fused_card P))
  have H := native_encode_tests e (fusedGraph g P.au P.ab) (projectedRoot P)
    (fun i=>fused_matching_forward P i (ha i)) (fused_minimal P hm)
  have C := native_encode_counts e (fusedGraph g P.au P.ab) (projectedRoot P)
  have C1 := congrArg Finset.card C.1
  have C2 := congrArg Finset.card C.2
  rw [Finset.card_map] at C1 C2
  change (fusedHigh P).card = _ at C2
  have R := resource_growth_exact ha hm P (by omega)
  exact ⟨u,a,b,P,e,H.1,H.2,by omega,by omega⟩

#print axioms native_encode_counts
#print axioms native_encode_tests
#print axioms sharp_mid
#print axioms sharp_descent
end
end LovaszMin.ExactFiveGrowth
