import UlamSixResult
namespace UlamSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowRootOK (j : Fin 16) : Bool := (catAt j).all fun a => rootVertices.contains a
def rowPairOK (j : Fin 16) : Bool :=
  (catAt j).all fun a => (catAt j).all fun b => a == b || adjacent a b
def rowNoCylOK (j : Fin 16) : Bool :=
  quads.all fun t => (catAt j).any fun a => !before4Check a t
def rowNoBallOK (j : Fin 16) : Bool :=
  radiusCenters.all fun c => (catAt j).any fun a => !check5 (perm6 a) (perm6 c)
def catOK (j : Fin 16) : Bool :=
  rowRootOK j && rowPairOK j && rowNoCylOK j && rowNoBallOK j

theorem row_contains_zero : ∀ j : Fin 16, (0 : Global) ∈ catAt j := by decide
theorem distinct_row_count : (catalogue.map List.toFinset).toFinset.card =16 := by decide
theorem rows_inj : ∀ j k : Fin 16, (catAt j).toFinset = (catAt k).toFinset → j=k := by decide

theorem native_row_identity (j : Fin 16) : (Equiv.refl Sym) ∈ nativeRow j := by
  rw [← zero_perm]
  exact Finset.mem_map.mpr ⟨0,List.mem_toFinset.mpr (row_contains_zero j),rfl⟩

theorem native_row_valid_of (j : Fin 16) (h : catOK j = true) :
    (nativeRow j).card =24 ∧ Anticode (nativeRow j) ∧
      ¬ InCylinder (nativeRow j) ∧ ¬ InRadiusOne (nativeRow j) := by
  simp only [catOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hroot,hpair⟩,hnc⟩,hnb⟩ := h
  refine ⟨nativeRow_card j,?_,?_,?_⟩
  · intro p hp q hq hpq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hq
    have hal := List.mem_toFinset.mp ha
    have hbl := List.mem_toFinset.mp hb
    have hra : a ∈ rootVertices := by simpa using List.all_eq_true.mp hroot a hal
    have hrb : b ∈ rootVertices := by simpa using List.all_eq_true.mp hroot b hbl
    have hab : a ≠ b := fun he => hpq (congrArg allPerms he)
    have h1 := List.all_eq_true.mp hpair a hal
    have h2 := List.all_eq_true.mp h1 b hbl
    have hadj : adjacent a b = true := by simpa [hab] using h2
    exact (near4_lcs _ _).mp ((adjacent_exact a b hra hrb).mp hadj).2
  · rintro ⟨a,b,c,d,hall⟩
    have h0 : Before4 (Equiv.refl Sym) a b c d := hall _ (native_row_identity j)
    have hx : a<b ∧ b<c ∧ c<d := by simpa [Before4] using h0
    have ht := (quad_complete a b c d).mpr hx
    have hh := List.all_eq_true.mp hnc (a,b,c,d) ht
    obtain ⟨v,hv,hbad⟩ := List.any_eq_true.mp hh
    have hgood := hall (allPerms v) (Finset.mem_map.mpr ⟨v,List.mem_toFinset.mpr hv,rfl⟩)
    have hg : before4Check v (a,b,c,d) = true := by
      change decide (pos6 v a < pos6 v b ∧ pos6 v b < pos6 v c ∧ pos6 v c < pos6 v d) = true
      exact decide_eq_true_eq.mpr hgood
    simp [hg] at hbad
  · rintro ⟨center,hall⟩
    obtain ⟨i,rfl⟩ := allPerms.surjective center
    have h0 : Near5 (allPerms 0) (allPerms i) := by
      apply (near5_lcs _ _).mpr
      rw [zero_perm]
      exact hall _ (native_row_identity j)
    have hi : i ∈ radiusCenters := (radius_exact i).mpr h0
    have hh := List.all_eq_true.mp hnb i hi
    obtain ⟨a,ha,hbad⟩ := List.any_eq_true.mp hh
    have hp := hall (allPerms a) (Finset.mem_map.mpr ⟨a,List.mem_toFinset.mpr ha,rfl⟩)
    have hgood : check5 (perm6 a) (perm6 i) = true :=
      (check5_exact _ _).mpr ((near5_lcs _ _).mpr hp)
    simp [hgood] at hbad
end UlamSix


