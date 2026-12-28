import TorsionFreeTrace
import Mathlib.RingTheory.Depth.Basic
namespace WeaverTrace
open RingTheory.Sequence
universe u v
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [IsLocalRing R] [Ring.DimensionLEOne R]
variable (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]

theorem maximalIdeal_le_radical_span_nonzero {a : R} (ha : a ≠ 0) :
    IsLocalRing.maximalIdeal R ≤ (Ideal.span {a}).radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro J ⟨hJ,hp⟩
  have hne : J ≠ ⊥ := by
    intro h
    have hmem := hJ (Ideal.subset_span (Set.mem_singleton_self a))
    rw [h] at hmem
    exact ha (by simpa using hmem)
  have hm := hp.isMaximal hne
  exact le_of_eq (IsLocalRing.eq_maximalIdeal hm).symm

theorem torsionFree_of_regular_in_maximal (a : R)
    (ha : a ∈ IsLocalRing.maximalIdeal R) (hreg : IsSMulRegular M a) :
    Module.IsTorsionFree R M := by
  constructor
  intro r hr x y hxy
  have hr0 : r ≠ 0 := isRegular_iff_ne_zero.mp hr
  obtain ⟨n,hn⟩ := (maximalIdeal_le_radical_span_nonzero R hr0) ha
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hn
  apply (hreg.pow n)
  change a ^ n • x = a ^ n • y
  change r • x = r • y at hxy
  rw [hb, mul_comm r b, mul_smul, mul_smul, hxy]

theorem regular_list_length_le_one (rs : List R)
    (hreg : IsRegular M rs)
    (hm : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) :
    rs.length ≤ 1 := by
  cases rs with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b tail =>
      exfalso
      obtain ⟨ha,hb⟩ := (isRegular_cons_iff M a (b::tail)).mp hreg
      have ha0 : a ≠ 0 := by
        intro h
        obtain ⟨x,hx⟩ := exists_ne (0 : M)
        exact hx (ha (by simp [h]))
      have hbr := ((isRegular_cons_iff (QuotSMulTop a M) b tail).mp hb).1
      haveI : Nontrivial (QuotSMulTop a M) := hb.nontrivial
      have hbmem : b ∈ IsLocalRing.maximalIdeal R := hm b (by simp)
      obtain ⟨n,hn⟩ := (maximalIdeal_le_radical_span_nonzero R ha0) hbmem
      have hAnn : Ideal.span {a} ≤ Module.annihilator R (QuotSMulTop a M) :=
        (Ideal.span_singleton_le_iff_mem _).mpr (QuotSMulTop.mem_annihilator M a)
      obtain ⟨z,hz⟩ := exists_ne (0 : QuotSMulTop a M)
      have hz0 : b^n • z = 0 := Module.mem_annihilator.mp (hAnn hn) z
      exact hz ((hbr.pow n) (by simpa using hz0))

theorem depth_one_iff_torsionFree [Small.{v} R] (hmax : IsLocalRing.maximalIdeal R ≠ ⊥) :
    IsLocalRing.depth (ModuleCat.of R M) = 1 ↔ Module.IsTorsionFree R M := by
  rw [IsLocalRing.depth_eq_sSup_length_isRegular]
  constructor
  · intro hdepth
    by_contra htf
    have hzero : sSup {(List.length rs : ℕ∞) | (rs : List R)
        (_ : IsRegular M rs) (_ : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R)} ≤ 0 := by
      apply sSup_le
      rintro n ⟨rs,hreg,hm,rfl⟩
      cases rs with
      | nil => simp
      | cons a tail =>
        exact False.elim (htf (torsionFree_of_regular_in_maximal R M a (hm a (by simp))
          ((isRegular_cons_iff M a tail).mp hreg).1))
    rw [hdepth] at hzero
    exact (by decide : ¬ (1 : ℕ∞) ≤ 0) hzero
  · intro htf
    let : Module.IsTorsionFree R M := htf
    apply le_antisymm
    · apply sSup_le
      rintro n ⟨rs,hreg,hm,rfl⟩
      exact_mod_cast regular_list_length_le_one R M rs hreg hm
    · obtain ⟨a,ha,ha0⟩ : ∃ a : R, a ∈ IsLocalRing.maximalIdeal R ∧ a ≠ 0 := by
        by_contra! h
        exact hmax (le_antisymm (fun a ha => by simp [h a ha]) bot_le)
      haveI : Nontrivial (QuotSMulTop a M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M ha
      have hreg : IsRegular M [a] :=
        (isRegular_cons_iff M a []).mpr ⟨IsSMulRegular.of_ne_zero ha0, IsRegular.nil R _⟩
      exact le_sSup ⟨[a],hreg,by simpa using ha,by simp⟩
#print axioms depth_one_iff_torsionFree
end WeaverTrace



