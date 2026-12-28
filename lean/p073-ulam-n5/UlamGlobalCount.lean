import UlamOrbitDistinct
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace UlamFive
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

abbrev Perm5 := Equiv.Perm (Fin 5)
def IsExt (F : Finset Perm5) : Prop :=
  F.card = 18 ∧ Anticode F ∧ ¬ InCylinder F ∧ ¬ InRadiusOne F

theorem indexed_rows_inj : ∀ j k : Fin 27, (row j).toFinset = (row k).toFinset → j = k := by decide
theorem native_rows_inj : Function.Injective nativeRow := by
  intro j k h
  exact indexed_rows_inj j k (Finset.map_injective allPerms.toEmbedding h)
theorem native_row_identity (j : Fin 27) : (Equiv.refl (Fin 5)) ∈ nativeRow j := by
  rw [← zero_perm]
  exact Finset.mem_map.mpr ⟨0,List.mem_toFinset.mpr (row_contains_zero j),rfl⟩

theorem identity_catalogue (F : Finset Perm5) (h : IsExt F)
    (h0 : Equiv.refl (Fin 5) ∈ F) : ∃ j : Fin 27, F = nativeRow j := by
  obtain ⟨hcard,hF,hnc,_⟩ := h
  let C := F.map allPerms.symm.toEmbedding
  have hCcard : C.card = 18 := by simpa [C] using hcard
  have hC0 : (0 : Vertex) ∈ C := by
    apply Finset.mem_map.mpr
    refine ⟨Equiv.refl (Fin 5),h0,?_⟩
    change allPerms.symm (Equiv.refl (Fin 5)) = 0
    rw [← zero_perm,allPerms.symm_apply_apply]
  have hC : Clique adjacent C := by
    intro a ha b hb hab
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hb
    have hpq : p ≠ q := fun e => hab (congrArg allPerms.symm e)
    apply (adj_exact _ _).mpr
    refine ⟨hab,(near_indices _ _).mp ?_⟩
    simpa using (near2_lcs p q).mpr (hF p hp q hq hpq)
  have hCn : ∀ i : Fin 10, ¬ ∀ v ∈ C, v ∈ cylinders[i.val]?.getD [] := by
    intro i hi
    apply hnc
    let t := cylinderTriples[i.val]?.getD (0,0,0)
    refine ⟨t.1,t.2.1,t.2.2,?_⟩
    intro q hq
    have hm : allPerms.symm q ∈ C := Finset.mem_map.mpr ⟨q,hq,rfl⟩
    have ht : Before3 (allPerms (allPerms.symm q)) t.1 t.2.1 t.2.2 :=
      cyl_member_order i (allPerms.symm q) (hi _ hm)
    simpa using ht
  obtain ⟨j,hj⟩ := indexed_classify C hCcard hC hC0 hCn
  refine ⟨j,?_⟩
  have hm := congrArg (fun S : Finset Vertex => S.map allPerms.toEmbedding) hj
  have he : allPerms.symm.toEmbedding.trans allPerms.toEmbedding = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro q
    exact allPerms.apply_symm_apply q
  change (F.map allPerms.symm.toEmbedding).map allPerms.toEmbedding = nativeRow j at hm
  rw [Finset.map_map,he,Finset.map_refl] at hm
  exact hm

theorem ext_relabel (F : Finset Perm5) (r : Perm5) (h : IsExt F) :
    IsExt (F.map (Relabel r).toEmbedding) := by
  obtain ⟨hc,hF,hnc,hnb⟩ := h
  have hcard : (F.map (Relabel r).toEmbedding).card = 18 := by simp [hc]
  refine ⟨hcard,?_,?_,?_⟩
  · intro p hp q hq hpq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hq
    have hab : a ≠ b := fun e => hpq (congrArg (Relabel r) e)
    exact (near2_lcs _ _).mp (near_relabel r a b ((near2_lcs a b).mpr (hF a ha b hb hab)))
  · rintro ⟨x,y,z,h⟩
    apply hnc
    refine ⟨r.symm x,r.symm y,r.symm z,?_⟩
    intro p hp
    exact h (Relabel r p) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro h
    have hb := radius_bound _ h
    omega

def allExtrema : Finset (Finset Perm5) := by
  classical
  exact Finset.univ.filter IsExt

def containing (p : Perm5) : Finset (Finset Perm5) :=
  allExtrema.filter (fun F => p ∈ F)

theorem mem_extrema (F : Finset Perm5) : F ∈ allExtrema ↔ IsExt F := by
  classical
  simp [allExtrema]

theorem mem_containing (p : Perm5) (F : Finset Perm5) :
    F ∈ containing p ↔ IsExt F ∧ p ∈ F := by simp [containing,mem_extrema]

theorem containing_id_card : (containing (Equiv.refl (Fin 5))).card = 27 := by
  classical
  have he : containing (Equiv.refl (Fin 5)) = Finset.univ.image nativeRow := by
    ext F
    constructor
    · intro h
      obtain ⟨hv,h0⟩ := (mem_containing _ _).mp h
      obtain ⟨j,hj⟩ := identity_catalogue F hv h0
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj.symm⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact (mem_containing _ _).mpr ⟨native_row_valid j,native_row_identity j⟩
  rw [he,Finset.card_image_of_injective _ native_rows_inj]
  simp

def familyEmbedding (r : Perm5) : Finset Perm5 ↪ Finset Perm5 :=
  ⟨Finset.map (Relabel r).toEmbedding,Finset.map_injective _⟩

theorem map_inverse (F : Finset Perm5) (r : Perm5) :
    (F.map (Relabel r).toEmbedding).map (Relabel r.symm).toEmbedding = F := by
  rw [relabel_comp]
  have h : r.trans r.symm = Equiv.refl _ := by simp
  rw [h]
  have he : (Relabel (Equiv.refl (Fin 5))).toEmbedding = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro p
    apply Equiv.ext
    intro x
    rfl
  rw [he,Finset.map_refl]

theorem containing_eq (p : Perm5) :
    (containing p).map (familyEmbedding p) = containing (Equiv.refl (Fin 5)) := by
  apply Finset.ext
  intro F
  constructor
  · intro h
    obtain ⟨G,hG,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨hv,hp⟩ := (mem_containing p G).mp hG
    apply (mem_containing _ _).mpr
    refine ⟨ext_relabel G p hv,?_⟩
    apply Finset.mem_map.mpr
    refine ⟨p,hp,?_⟩
    change Relabel p p = Equiv.refl (Fin 5)
    apply Equiv.ext
    intro x
    simp [Relabel]
  · intro h
    obtain ⟨hv,h0⟩ := (mem_containing _ _).mp h
    let G := F.map (Relabel p.symm).toEmbedding
    apply Finset.mem_map.mpr
    refine ⟨G,(mem_containing p G).mpr ⟨ext_relabel F p.symm hv,?_⟩,?_⟩
    · apply Finset.mem_map.mpr
      refine ⟨Equiv.refl (Fin 5),h0,?_⟩
      change Relabel p.symm (Equiv.refl (Fin 5)) = p
      apply Equiv.ext
      intro x
      simp [Relabel]
    · change (F.map (Relabel p.symm).toEmbedding).map (Relabel p).toEmbedding = F
      simpa using map_inverse F p.symm

theorem containing_card (p : Perm5) : (containing p).card = 27 := by
  have h := congrArg Finset.card (containing_eq p)
  simpa [containing_id_card] using h

def incA : Finset (Σ _ : Finset Perm5, Perm5) := allExtrema.sigma fun F => F
def incB : Finset (Σ _ : Perm5, Finset Perm5) := Finset.univ.sigma containing
def swapInc : (Σ _ : Finset Perm5, Perm5) ≃ (Σ _ : Perm5, Finset Perm5) where
  toFun := fun x => ⟨x.2,x.1⟩
  invFun := fun x => ⟨x.2,x.1⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; cases x; rfl

theorem incidence_eq : incA.map swapInc.toEmbedding = incB := by
  apply Finset.ext
  intro x
  obtain ⟨p,F⟩ := x
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp h
    have hye : x = ⟨F,p⟩ := by
      apply swapInc.injective
      exact he
    subst x
    have hh := Finset.mem_sigma.mp hx
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr hh⟩
  · intro h
    have hh := Finset.mem_filter.mp (Finset.mem_sigma.mp h).2
    exact Finset.mem_map.mpr ⟨⟨F,p⟩,Finset.mem_sigma.mpr hh,rfl⟩

theorem original_global_extremizer_count : allExtrema.card = 180 := by
  have h := congrArg Finset.card incidence_eq
  simp only [Finset.card_map,incA,incB,Finset.card_sigma] at h
  have hA : (∑ F ∈ allExtrema,F.card) = allExtrema.card * 18 := by
    calc
      _ = ∑ _F ∈ allExtrema, (18 : Nat) := Finset.sum_congr rfl (fun F hF => ((mem_extrema F).mp hF).1)
      _ = _ := by simp
  have hB : (∑ p : Perm5, (containing p).card) = 120*27 := by
    simp [containing_card,Fintype.card_perm]
    decide
  rw [hA,hB] at h
  omega
end
end UlamFive


