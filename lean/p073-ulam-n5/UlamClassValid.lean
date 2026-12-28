import UlamClassResult
namespace UlamFive
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem row_pair_checked : ∀ j : Fin 27,
    (row j).all (fun a => (row j).all (fun b => a == b || adjacent a b)) = true := by decide
theorem row_nocyl_checked : ∀ (j : Fin 27) (x y z : Fin 5),
    (row j).any (fun a => !(decide (pos a x < pos a y ∧ pos a y < pos a z))) = true := by decide
theorem distinct_row_count : (catalogue.map List.toFinset).toFinset.card = 27 := by decide
theorem row_contains_zero : ∀ j : Fin 27, (0 : Vertex) ∈ row j := by decide

abbrev share4 (a b : Vertex) : Prop :=
    ∃ x y z w : Fin 5,
      (pos a x < pos a y ∧ pos a y < pos a z ∧ pos a z < pos a w) ∧
      (pos b x < pos b y ∧ pos b y < pos b z ∧ pos b z < pos b w)
def ball0 : Finset Vertex := Finset.univ.filter (fun a => share4 a 0)
theorem ball0_card : ball0.card = 17 := by decide

theorem near1_relabel (p q r : Equiv.Perm (Fin 5)) :
    UlamNear1 q r → UlamNear1 (Relabel p q) (Relabel p r) := by
  rintro ⟨x,y,z,w,hq,hr⟩
  refine ⟨p x,p y,p z,p w,?_,?_⟩
  · simpa [Before4,Relabel] using hq
  · simpa [Before4,Relabel] using hr

theorem radius_bound (F : Finset (Equiv.Perm (Fin 5))) (h : InRadiusOne F) : F.card ≤ 17 := by
  obtain ⟨p,hp⟩ := h
  let E := (Relabel p).trans allPerms.symm
  let C := F.map E.toEmbedding
  have hsub : C ⊆ ball0 := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ha
    have hnear := near1_relabel p q p ((near1_lcs q p).mpr (hp q hq))
    have heq : Relabel p p = allPerms 0 := by
      rw [zero_perm]
      ext x
      simp [Relabel]
    have heq' : Relabel p q = allPerms (E q) := by simp [E]
    rw [heq,heq'] at hnear
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,hnear⟩
  have hcard := Finset.card_le_card hsub
  rw [ball0_card] at hcard
  simpa [C] using hcard

theorem native_row_valid (j : Fin 27) :
    (nativeRow j).card = 18 ∧ Anticode (nativeRow j) ∧
      ¬ InCylinder (nativeRow j) ∧ ¬ InRadiusOne (nativeRow j) := by
  have hc : (nativeRow j).card = 18 := by simpa [nativeRow] using row_card j
  refine ⟨hc,?_,?_,?_⟩
  · intro p hp q hq hpq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hq
    have hab : a ≠ b := fun he => hpq (congrArg allPerms he)
    have h := List.all_eq_true.mp (row_pair_checked j) a (List.mem_toFinset.mp ha)
    have h' := List.all_eq_true.mp h b (List.mem_toFinset.mp hb)
    have hadj : adjacent a b = true := by simpa [hab] using h'
    exact (near2_lcs _ _).mp ((near_indices a b).mpr ((adj_exact a b).mp hadj).2)
  · rintro ⟨x,y,z,h⟩
    obtain ⟨a,ha,hn⟩ := List.any_eq_true.mp (row_nocyl_checked j x y z)
    have hgood := h (allPerms a) (Finset.mem_map.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩)
    simp only [Bool.not_eq_true',decide_eq_false_iff_not] at hn
    exact hn hgood
  · intro h
    have hb := radius_bound (nativeRow j) h
    omega
end UlamFive

