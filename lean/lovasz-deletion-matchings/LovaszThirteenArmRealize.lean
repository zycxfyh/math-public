/- UNCOMPILED candidate. Realize ALL three canonical signatures by
explicit native pairing formulas and forced-edge minimality. No finite
domain search: each original edge belongs to a matching forced by one
of the four root tests. -/
import LovaszThirteenArmSignatures
import LovaszBasisInverse

namespace LovaszMin.ThirteenArmRealize
open Classical ThirteenArms ThirteenArmSignatures ThirteenArmNormalize
open BipartiteBasis ThirteenArmCore
noncomputable section

def coreMate (m : ThirteenArmSignatures.Pairing) (i : Fin 4) : Option (Fin 4) → Option (Fin 4)
  | none => some (m.val i)
  | some j => if j=m.val i then none else some (m.val j)

theorem core_admissible (m : ThirteenArmSignatures.Pairing) (i : Fin 4) :
    NativePerfect (canonicalCore m) {some i} := by
  apply LovaszMin.BasisCatalog.native_perfect_of_mate (canonicalCore m) (some i) (coreMate m i)
  · rintro (_|j) hj
    · simpa [coreMate] using m.property.2 i
    · by_cases he:j=m.val i
      · simp [coreMate,he]
      · have hn : m.val j≠i := by
          intro h
          exact he ((m.property.1 j).symm.trans (congrArg m.val h))
        simp [coreMate,he,hn]
  · rintro (_|j) hj
    · simp [coreMate]
    · by_cases he:j=m.val i
      · simp [coreMate,he]
      · have hn : m.val j≠m.val i := fun h=>hj (congrArg some (m.property.1.injective h))
        simp [coreMate,he,hn,m.property.1 j]
  · rintro (_|j) hj
    · trivial
    · by_cases he:j=m.val i <;> simp [coreMate,he,canonicalCore]

theorem center_forced (m : ThirteenArmSignatures.Pairing) (i : Fin 4) {P : Option (Fin 4)→Option (Fin 4)→Prop}
    (hP : NativePairing (canonicalCore m) {some i} P) : P none (some (m.val i)) := by
  obtain ⟨v,hv,_⟩ := hP.2.2 (some (m.val i)) (by simp [m.property.2 i])
  cases v with
  | none=>exact hP.1 _ _ hv
  | some j=>
    have he := (hP.2.1 _ _ hv).2.2
    change j=m.val (m.val i) at he
    rw [m.property.1] at he
    exact False.elim ((hP.2.1 _ _ hv).2.1 (by simp [he]))

theorem outer_forced (m : ThirteenArmSignatures.Pairing) (i j : Fin 4) (hji : j≠i) (hjm : j≠m.val i)
    {P : Option (Fin 4)→Option (Fin 4)→Prop}
    (hP : NativePairing (canonicalCore m) {some i} P) : P (some j) (some (m.val j)) := by
  obtain ⟨v,hv,_⟩ := hP.2.2 (some j) (by simpa using hji)
  cases v with
  | none=>
    have he := pairing_unique hP (hP.1 _ _ hv) (center_forced m i hP)
    exact False.elim (hjm (Option.some.inj he))
  | some k=>
    have he := (hP.2.1 _ _ hv).2.2
    change k=m.val j at he
    rwa [he] at hv

theorem canonical_admissible (m : ThirteenArmSignatures.Pairing) (i : Fin 4) : NativePerfect (canonical m) {leaf i} :=
  arm_perfect_forward _ _ _ (core_admissible m i)

theorem canonical_leaf_forced (m : ThirteenArmSignatures.Pairing) (i j : Fin 4) (hj : j≠i)
    {P : ArmV (Option (Fin 4))→ArmV (Option (Fin 4))→Prop}
    (hP : NativePairing (canonical m) {leaf i} P) : P (leaf j) (mid j) := by
  obtain ⟨v,hv,_⟩ := hP.2.2 (leaf j) (by simp [leaf,hj])
  have he := (arm_leaf_adj _ _ j v).mp (hP.2.1 _ _ hv).2.2
  rwa [he] at hv

theorem canonical_mid_forced (m : ThirteenArmSignatures.Pairing) (i : Fin 4)
    {P : ArmV (Option (Fin 4))→ArmV (Option (Fin 4))→Prop}
    (hP : NativePairing (canonical m) {leaf i} P) : P (mid i) (Sum.inl (some i)) := by
  obtain ⟨v,hv,_⟩ := hP.2.2 (mid i) (by simp [leaf,mid])
  rcases (arm_mid_adj _ _ i v).mp (hP.2.1 _ _ hv).2.2 with he|he
  · exact False.elim ((hP.2.1 _ _ hv).2.1 (by simp [he]))
  · rwa [he] at hv

/-- Every actual original edge is needed by some original singleton
test, proved directly using only its geometric edge kind. -/
theorem canonical_edge_forced (m : ThirteenArmSignatures.Pairing) (u v : ArmV (Option (Fin 4)))
    (he : (canonical m).Adj u v) :
    ∃ i,∀ (P : ArmV (Option (Fin 4))→ArmV (Option (Fin 4))→Prop),
       NativePairing (canonical m) {leaf i} P→P u v := by
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      cases u with
      | none =>
        cases v with
        | none=>exact False.elim he
        | some j=>
          refine ⟨m.val j,fun P hP=>?_⟩
          have h := center_forced m (m.val j) (arm_pairing_reverse _ _ _ hP)
          simpa [m.property.1 j] using h
      | some j =>
        cases v with
        | none =>
          refine ⟨m.val j,fun P hP=>?_⟩
          have h := center_forced m (m.val j) (arm_pairing_reverse _ _ _ hP)
          have hh := hP.1 _ _ h
          simpa [m.property.1 j] using hh
        | some k =>
          have hk : k=m.val j := he
          obtain ⟨i,hij,hik⟩ := third_index j k
          have hjm : j≠m.val i := by
            intro hh
            exact hik ((m.property.1 i).symm.trans (congrArg m.val hh).symm |>.trans hk.symm)
          refine ⟨i,fun P hP=>?_⟩
          have h := outer_forced m i j hij.symm hjm (arm_pairing_reverse _ _ _ hP)
          simpa [hk] using h
    | inr v =>
      obtain ⟨i,b⟩ := v
      change b=false ∧ u=some i at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨i,fun P hP=>hP.1 _ _ (canonical_mid_forced m i hP)⟩
  | inr u =>
    obtain ⟨i,b⟩ := u
    cases v with
    | inl v =>
      change b=false ∧ v=some i at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨i,fun P hP=>canonical_mid_forced m i hP⟩
    | inr v =>
      obtain ⟨j,c⟩ := v
      change i=j ∧ b≠c at he
      obtain ⟨rfl,hbc⟩ := he
      obtain ⟨k,hki,_⟩ := third_index i i
      cases b <;> cases c
      · exact False.elim (hbc rfl)
      · exact ⟨k,fun P hP=>hP.1 _ _ (canonical_leaf_forced m k i hki.symm hP)⟩
      · exact ⟨k,fun P hP=>canonical_leaf_forced m k i hki.symm hP⟩
      · exact False.elim (hbc rfl)

theorem canonical_minimal (m : ThirteenArmSignatures.Pairing) (a b : ArmV (Option (Fin 4)))
    (he : (canonical m).Adj a b) :
    ∃ i,¬NativePerfect (nativeRemove (canonical m) a b) {leaf i} := by
  obtain ⟨i,hi⟩ := canonical_edge_forced m a b he
  refine ⟨i,?_⟩
  rintro ⟨P,hP⟩
  have horig : NativePairing (canonical m) {leaf i} P :=
    ⟨hP.1,fun x y hp=>⟨(hP.2.1 x y hp).1,(hP.2.1 x y hp).2.1,(hP.2.1 x y hp).2.2.1⟩,hP.2.2⟩
  exact (hP.2.1 _ _ (hi P horig)).2.2.2 (Or.inl ⟨rfl,rfl⟩)

theorem canonical_nonbipartite (m : ThirteenArmSignatures.Pairing) : ¬NativeBipartite (canonical m) := by
  rintro ⟨c,hc⟩
  let a : ArmV (Option (Fin 4)) := .inl none
  let b : ArmV (Option (Fin 4)) := .inl (some 0)
  let d : ArmV (Option (Fin 4)) := .inl (some (m.val 0))
  have h1 := hc a b (by trivial)
  have h2 := hc a d (by trivial)
  have h3 := hc b d rfl
  cases ha:c a <;> cases hb:c b <;> cases hd:c d <;> simp_all

theorem core_center_degree (m : ThirteenArmSignatures.Pairing) : nativeDegree (canonicalCore m) none=4 := by
  have he : Finset.univ.filter ((canonicalCore m).Adj none) = (Finset.univ : Finset (Option (Fin 4))).erase none := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    cases v <;> simp [canonicalCore]
  unfold nativeDegree
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  simp

theorem core_outer_degree (m : ThirteenArmSignatures.Pairing) (j : Fin 4) : nativeDegree (canonicalCore m) (some j)=2 := by
  have he : Finset.univ.filter ((canonicalCore m).Adj (some j))={none,some (m.val j)} := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    cases v <;> simp [canonicalCore]
  unfold nativeDegree
  rw [he]
  simp

theorem canonical_high_exact (m : ThirteenArmSignatures.Pairing) :
    (Finset.univ.filter (fun v=>3≤nativeDegree (canonical m) v)).card=5 := by
  have hdeg (v : Option (Fin 4)) : 3≤nativeDegree (canonical m) (.inl v) := by
    change 3≤nativeDegree (armGraph (canonicalCore m) some) (.inl v)
    rw [old_degree]
    cases v with
    | none=>rw [core_center_degree]; omega
    | some i =>
      rw [core_outer_degree]
      have he : (Finset.univ.filter (fun j : Fin 4=>some j=some i))={i} := by ext j; simp
      have hc : attachmentCount some (some i)=1 := by
        unfold attachmentCount
        apply Finset.card_eq_one.mpr
        refine ⟨i,?_⟩
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Option.some.injEq,Finset.mem_singleton]
      rw [hc]
  have he : Finset.univ.filter (fun v=>3≤nativeDegree (canonical m) v)=
      (Finset.univ : Finset (Option (Fin 4))).image Sum.inl := by
    ext v
    cases v with
    | inl x => simp [hdeg]
    | inr x =>
      obtain ⟨i,b⟩ := x
      cases b
      · change _ ∈ _ ↔ _
        have hd := mid_degree (canonicalCore m) some i
        change nativeDegree (canonical m) (mid i)=2 at hd
        simp [mid] at hd
        simp [hd]
      · have hd := leaf_degree (canonicalCore m) some i
        change nativeDegree (canonical m) (leaf i)=1 at hd
        simp [leaf] at hd
        simp [hd]
  rw [he,Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ]
  simp

/-- Every one of the three signatures is genuinely realized, on 13
native vertices, with four distinct marked leaf arms. -/
theorem every_signature_realized (m : ThirteenArmSignatures.Pairing) :
    Fintype.card (ArmV (Option (Fin 4)))=13 ∧
    (∀ i,NativePerfect (canonical m) {leaf i}) ∧
    (∀ a b,(canonical m).Adj a b→∃ i,¬NativePerfect (nativeRemove (canonical m) a b) {leaf i}) ∧
    ¬NativeBipartite (canonical m) ∧
    (Finset.univ.filter (fun v=>3≤nativeDegree (canonical m) v)).card=5 ∧
    Function.Injective (@leaf (Option (Fin 4))) ∧
    (∀ i, Leaf (canonical m) (leaf i) (mid i)) ∧ (∀ i,nativeDegree (canonical m) (mid i)=2) := by
  exact ⟨by simp [Fintype.card_sum,Fintype.card_prod],canonical_admissible m,
    canonical_minimal m,canonical_nonbipartite m,canonical_high_exact m,
    (fun i j he=>congrArg Prod.fst (Sum.inr.inj he)),arm_leaf_adj _ _,
    mid_degree _ _⟩

end
end LovaszMin.ThirteenArmRealize