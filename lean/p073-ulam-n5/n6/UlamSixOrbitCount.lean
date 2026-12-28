import UlamSixGlobalCount
namespace UlamSix
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section

def orbitSet (k : Fin 4) : Finset (Finset Perm6) := by
  classical
  exact allExtrema.filter (RelabelEq (representative k))
def orbitContaining (k : Fin 4) (p : Perm6) : Finset (Finset Perm6) :=
  (orbitSet k).filter (fun F => p ∈ F)
theorem mem_orbitContaining (k : Fin 4) (p : Perm6) (F : Finset Perm6) :
    F ∈ orbitContaining k p ↔ (IsExt F ∧ RelabelEq (representative k) F) ∧ p ∈ F := by
  classical
  simp [orbitContaining,orbitSet,mem_extrema]

theorem row_orbit_iff (k : Fin 4) (j : Fin 16) :
    RelabelEq (representative k) (nativeRow j) ↔ orbitOf j = k := by
  constructor
  · intro h
    exact representatives_inequivalent (orbitOf j) k (relabel_trans
      ⟨allPerms (relabelIndex j),row_orbit j⟩ (relabel_symm h))
  · intro h
    rw [← h]
    exact ⟨allPerms (relabelIndex j),row_orbit j⟩

def normCount (k : Fin 4) : Nat := (#[4,4,4,4] : Array Nat)[k.val]?.getD 0
theorem norm_count_checked : ∀ k : Fin 4, ((Finset.univ : Finset (Fin 16)).filter
    (fun j => orbitOf j = k)).card = normCount k := by decide

theorem orbit_identity_card (k : Fin 4) :
    (orbitContaining k (Equiv.refl (Fin 6))).card = normCount k := by
  classical
  have he : orbitContaining k (Equiv.refl (Fin 6)) =
      ((Finset.univ : Finset (Fin 16)).filter (fun j => orbitOf j = k)).image nativeRow := by
    ext F
    constructor
    · intro h
      obtain ⟨⟨hv,ho⟩,h0⟩ := (mem_orbitContaining _ _ _).mp h
      obtain ⟨j,hj⟩ := identity_catalogue F hv h0
      rw [hj] at ho
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(row_orbit_iff k j).mp ho⟩,hj.symm⟩
    · intro h
      obtain ⟨j,hj,hF⟩ := Finset.mem_image.mp h
      subst F
      exact (mem_orbitContaining _ _ _).mpr ⟨⟨native_row_valid j,
        (row_orbit_iff k j).mpr (Finset.mem_filter.mp hj).2⟩,native_row_identity j⟩
  rw [he,Finset.card_image_of_injective _ native_rows_inj,norm_count_checked]

theorem orbit_containing_eq (k : Fin 4) (p : Perm6) :
    (orbitContaining k p).map (familyEmbedding p) = orbitContaining k (Equiv.refl (Fin 6)) := by
  apply Finset.ext
  intro F
  constructor
  · intro h
    obtain ⟨G,hG,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨⟨hv,ho⟩,hp⟩ := (mem_orbitContaining _ _ _).mp hG
    apply (mem_orbitContaining _ _ _).mpr
    refine ⟨⟨ext_relabel G p hv,relabel_trans ho ⟨p,rfl⟩⟩,?_⟩
    apply Finset.mem_map.mpr
    refine ⟨p,hp,?_⟩
    change Relabel p p = Equiv.refl (Fin 6)
    apply Equiv.ext
    intro x
    simp [Relabel]
  · intro h
    obtain ⟨⟨hv,ho⟩,h0⟩ := (mem_orbitContaining _ _ _).mp h
    let G := F.map (Relabel p.symm).toEmbedding
    apply Finset.mem_map.mpr
    refine ⟨G,(mem_orbitContaining _ _ _).mpr
      ⟨⟨ext_relabel F p.symm hv,relabel_trans ho ⟨p.symm,rfl⟩⟩,?_⟩,?_⟩
    · apply Finset.mem_map.mpr
      refine ⟨Equiv.refl (Fin 6),h0,?_⟩
      change Relabel p.symm (Equiv.refl (Fin 6)) = p
      apply Equiv.ext
      intro x
      simp [Relabel]
    · change (F.map (Relabel p.symm).toEmbedding).map (Relabel p).toEmbedding = F
      simpa using map_inverse F p.symm

theorem orbit_containing_card (k : Fin 4) (p : Perm6) : (orbitContaining k p).card = normCount k := by
  have h := congrArg Finset.card (orbit_containing_eq k p)
  simpa [orbit_identity_card] using h

def orbitIncA (k : Fin 4) : Finset (Σ _ : Finset Perm6, Perm6) := (orbitSet k).sigma fun F => F
def orbitIncB (k : Fin 4) : Finset (Σ _ : Perm6, Finset Perm6) := Finset.univ.sigma (orbitContaining k)

theorem orbit_incidence_eq (k : Fin 4) : (orbitIncA k).map swapInc.toEmbedding = orbitIncB k := by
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

def orbitSize (k : Fin 4) : Nat := (#[120,120,120,120] : Array Nat)[k.val]?.getD 0
theorem original_orbit_sizes (k : Fin 4) : (orbitSet k).card = orbitSize k := by
  classical
  have h := congrArg Finset.card (orbit_incidence_eq k)
  simp only [Finset.card_map,orbitIncA,orbitIncB,Finset.card_sigma] at h
  have hA : (∑ F ∈ orbitSet k,F.card) = (orbitSet k).card * 24 := by
    calc
      _ = ∑ _F ∈ orbitSet k, (24 : Nat) := Finset.sum_congr rfl
        (fun F hF => ((mem_extrema F).mp (Finset.mem_filter.mp hF).1).1)
      _ = _ := by simp
  have hB : (∑ p : Perm6, (orbitContaining k p).card) = 720 * normCount k := by
    simp [orbit_containing_card,Fintype.card_perm]
    left; decide
  rw [hA,hB] at h
  fin_cases k <;> simp [normCount,orbitSize] at h ⊢ <;> omega
end
end UlamSix


