import UlamSixOrbitDistinct
import UlamSixRooted
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
namespace UlamSix
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

def IsExt (F : Finset Perm6) : Prop :=
  F.card = 24 ∧ Anticode F ∧ ¬ InCylinder F ∧ ¬ InRadiusOne F

theorem native_rows_inj : Function.Injective nativeRow := by
  intro j k h
  exact rows_inj j k (Finset.map_injective allPerms.toEmbedding h)
theorem identity_catalogue (F : Finset Perm6) (h : IsExt F)
    (h0 : Equiv.refl (Fin 6) ∈ F) : ∃ j : Fin 16, F = nativeRow j := by
  obtain ⟨hc,hF,hnc,hnb⟩ := h
  obtain ⟨j,hj⟩ := original_catalogue_at F (le_of_eq hc.symm) hF hnc hnb (Equiv.refl (Fin 6)) h0
  have he : (Relabel (Equiv.refl (Fin 6))).toEmbedding = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro p
    apply Equiv.ext
    intro x
    rfl
  rw [he,Finset.map_refl] at hj
  exact ⟨j,hj⟩

theorem ext_relabel (F : Finset Perm6) (r : Perm6) (h : IsExt F) :
    IsExt (F.map (Relabel r).toEmbedding) := by
  obtain ⟨hc,hF,hnc,hnb⟩ := h
  have hcard : (F.map (Relabel r).toEmbedding).card = 24 := by simp [hc]
  refine ⟨hcard,?_,?_,?_⟩
  · intro p hp q hq hpq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hq
    have hab : a ≠ b := fun e => hpq (congrArg (Relabel r) e)
    exact (near4_lcs _ _).mp (near4_relabel r a b ((near4_lcs a b).mpr (hF a ha b hb hab)))
  · rintro ⟨x,y,z,w,h⟩
    apply hnc
    refine ⟨r.symm x,r.symm y,r.symm z,r.symm w,?_⟩
    intro p hp
    exact h (Relabel r p) (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
  · rintro ⟨c,hc⟩
    apply hnb
    refine ⟨Relabel r.symm c,?_⟩
    intro p hp
    have h := (near5_lcs _ _).mpr (hc (Relabel r p) (Finset.mem_map.mpr ⟨p,hp,rfl⟩))
    have h' := near5_relabel r.symm _ _ h
    have he : Relabel r.symm (Relabel r p) = p := by
      apply Equiv.ext
      intro x
      simp [Relabel]
    rw [he] at h'
    exact (near5_lcs _ _).mp h' 

def allExtrema : Finset (Finset Perm6) := by
  classical
  exact Finset.univ.filter IsExt

def containing (p : Perm6) : Finset (Finset Perm6) :=
  allExtrema.filter (fun F => p ∈ F)

theorem mem_extrema (F : Finset Perm6) : F ∈ allExtrema ↔ IsExt F := by
  classical
  simp [allExtrema]

theorem mem_containing (p : Perm6) (F : Finset Perm6) :
    F ∈ containing p ↔ IsExt F ∧ p ∈ F := by simp [containing,mem_extrema]

theorem containing_id_card : (containing (Equiv.refl (Fin 6))).card = 16 := by
  classical
  have he : containing (Equiv.refl (Fin 6)) = Finset.univ.image nativeRow := by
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

def familyEmbedding (r : Perm6) : Finset Perm6 ↪ Finset Perm6 :=
  ⟨Finset.map (Relabel r).toEmbedding,Finset.map_injective _⟩

theorem map_inverse (F : Finset Perm6) (r : Perm6) :
    (F.map (Relabel r).toEmbedding).map (Relabel r.symm).toEmbedding = F := by
  rw [relabel_comp]
  have h : r.trans r.symm = Equiv.refl _ := by simp
  rw [h]
  have he : (Relabel (Equiv.refl (Fin 6))).toEmbedding = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro p
    apply Equiv.ext
    intro x
    rfl
  rw [he,Finset.map_refl]

theorem containing_eq (p : Perm6) :
    (containing p).map (familyEmbedding p) = containing (Equiv.refl (Fin 6)) := by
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
    change Relabel p p = Equiv.refl (Fin 6)
    apply Equiv.ext
    intro x
    simp [Relabel]
  · intro h
    obtain ⟨hv,h0⟩ := (mem_containing _ _).mp h
    let G := F.map (Relabel p.symm).toEmbedding
    apply Finset.mem_map.mpr
    refine ⟨G,(mem_containing p G).mpr ⟨ext_relabel F p.symm hv,?_⟩,?_⟩
    · apply Finset.mem_map.mpr
      refine ⟨Equiv.refl (Fin 6),h0,?_⟩
      change Relabel p.symm (Equiv.refl (Fin 6)) = p
      apply Equiv.ext
      intro x
      simp [Relabel]
    · change (F.map (Relabel p.symm).toEmbedding).map (Relabel p).toEmbedding = F
      simpa using map_inverse F p.symm

theorem containing_card (p : Perm6) : (containing p).card = 16 := by
  have h := congrArg Finset.card (containing_eq p)
  simpa [containing_id_card] using h

def incA : Finset (Σ _ : Finset Perm6, Perm6) := allExtrema.sigma fun F => F
def incB : Finset (Σ _ : Perm6, Finset Perm6) := Finset.univ.sigma containing
def swapInc : (Σ _ : Finset Perm6, Perm6) ≃ (Σ _ : Perm6, Finset Perm6) where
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

theorem original_global_extremizer_count : allExtrema.card = 480 := by
  have h := congrArg Finset.card incidence_eq
  simp only [Finset.card_map,incA,incB,Finset.card_sigma] at h
  have hA : (∑ F ∈ allExtrema,F.card) = allExtrema.card * 24 := by
    calc
      _ = ∑ _F ∈ allExtrema, (24 : Nat) := Finset.sum_congr rfl (fun F hF => ((mem_extrema F).mp hF).1)
      _ = _ := by simp
  have hB : (∑ p : Perm6, (containing p).card) = 720*16 := by
    simp [containing_card,Fintype.card_perm]
    decide
  rw [hA,hB] at h
  omega
end
end UlamSix


