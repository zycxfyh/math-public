import HLOrbitMetricTopology
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Clopen
import Mathlib.Topology.Piecewise

open Filter Set Topology
namespace HLHalf.Cover
open HLHalf.Round HLHalf.TupleLimit HLHalf.Sheets HLHalf.MetricTopology

abbrev Punctured (n : ℕ) := {x : Vec n // x ≠ 0}
abbrev PuncturedOrthant (n : ℕ) := {y : Vec n // (∀ i, 0 ≤ y i) ∧ y ≠ 0}

-- Chosen single route: two local sheets with a Bool label, no quotient topology.
theorem nonzero_image {g : Vec n → Vec n} {a b : ℝ} (ha : 0 < a)
    (bounds : ∀ x y, a*signedL1 x y ≤ l1 (g x) (g y) ∧
       l1 (g x) (g y) ≤ b*signedL1 x y) (origin : g 0 = 0)
    {x : Vec n} (hx : x ≠ 0) : g x ≠ 0 := by
  intro h
  have he : g x = g 0 := h.trans origin.symm
  rcases (map_eq_iff_orbit g a b ha bounds x 0).mp he with h'|h'
  · exact hx h'
  · exact hx (by simpa using h')

def puncturedMap (g : Vec n → Vec n) (a b : ℝ) (ha : 0 < a)
    (bounds : ∀ x y, a*signedL1 x y ≤ l1 (g x) (g y) ∧
       l1 (g x) (g y) ≤ b*signedL1 x y) (origin : g 0 = 0)
    (nonneg : ∀ x i, 0 ≤ g x i) : Punctured n → PuncturedOrthant n :=
  fun x => ⟨g x,nonneg x,nonzero_image ha bounds origin x.2⟩

theorem punctured_cover (g : Vec n → Vec n) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (bounds : ∀ x y, a*signedL1 x y ≤ l1 (g x) (g y) ∧
       l1 (g x) (g y) ≤ b*signedL1 x y)
    (origin : g 0 = 0) (nonneg : ∀ x i, 0 ≤ g x i)
    (onto : ∀ y : Vec n, (∀ i, 0 ≤ y i) → ∃ z, g z = y) :
    IsCoveringMap (puncturedMap g a b ha bounds origin nonneg) := by
  classical
  let f := puncturedMap g a b ha bounds origin nonneg
  have cg := continuous_orbit_map g b hb (fun x y => (bounds x y).2)
  have cf : Continuous f := (cg.comp continuous_subtype_val).subtype_mk _
  change IsCoveringMap f
  intro y
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I:=Bool)
  obtain ⟨x,hx⟩ := onto y y.2.1
  have hx0 : x ≠ 0 := by
    intro h
    exact y.2.2 (hx.symm.trans (by simpa [h] using origin))
  let r := l1 x (-x) / 4
  have hrp : 0 < r := div_pos (nonzero_separation x hx0) (by norm_num)
  have hr : 4*r ≤ l1 x (-x) := by dsimp [r]; linarith
  let U : Set (PuncturedOrthant n) := {v | l1 (g x) v < a*r}
  have hyU : y ∈ U := by
    change l1 (g x) y < a*r
    rw [hx,(l1_eq_zero_iff _ _).mpr rfl]
    exact mul_pos ha hrp
  have coY : Continuous (Subtype.val : PuncturedOrthant n → Vec n) := continuous_subtype_val
  have hU : IsOpen U := (isOpen_l1_ball (g x) (a*r)).preimage coY
  let W := f ⁻¹' U
  let coordU : U → Vec n := fun v => v.1.1
  let coordW : W → Vec n := fun w => w.1.1
  have cU : Continuous coordU := continuous_subtype_val.comp continuous_subtype_val
  have cW : Continuous coordW := continuous_subtype_val.comp continuous_subtype_val
  -- Choose exactly one representative of every target in the positive sheet.
  have hpick : ∀ v : U, ∃ z : Vec n, g z = coordU v ∧ l1 x z < r := by
    intro v
    exact (nearby_unique_sheet g a b ha bounds onto x (coordU v) r hr
      v.1.2.1 v.2).exists
  choose pick hp using hpick
  have hp0 (v : U) : pick v ≠ 0 := by
    intro h
    exact v.1.2.2 ((hp v).1.symm.trans (by simpa [h] using origin))
  have pickc : Continuous pick := by
    apply continuous_of_l1_control coordU pick (1/a) (by positivity) cU
    intro v u
    have hl := (same_sheet_bounds g a b bounds x (pick v) (pick u) r hr
      (hp v).2 (hp u).2).1
    rw [(hp v).1,(hp u).1] at hl
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ ha).mpr (by simpa [mul_comm] using hl)
  let out : W → U := fun w => ⟨f w.1,w.2⟩
  have outc : Continuous out := ((cf.comp continuous_subtype_val)).subtype_mk _
  -- Each point in W belongs to exactly one of the two sheets.
  have wpair (w : W) : l1 x (coordW w) < r ∨ l1 x (-coordW w) < r := by
    have hl := (bounds x (coordW w)).1
    have hw : l1 (g x) (g (coordW w)) < a*r := w.2
    have hs : signedL1 x (coordW w) < r := by
      by_contra! hn
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hn ha.le).trans hl)) hw
    exact min_lt_iff.mp hs
  have wdis (w : W) :
      ¬ (l1 x (coordW w) < r ∧ l1 x (-coordW w) < r) :=
    sheets_disjoint x (coordW w) r hr hrp
  let pos : Set W := {w | l1 x (coordW w) < r}
  have posOpen : IsOpen pos := (isOpen_l1_ball x r).preimage cW
  have negOpen : IsOpen {w : W | l1 x (-coordW w) < r} :=
    (isOpen_l1_ball x r).preimage cW.neg
  have negEq : posᶜ = {w : W | l1 x (-coordW w) < r} := by
    ext w
    change (¬ l1 x (coordW w) < r) ↔ l1 x (-coordW w) < r
    constructor
    · exact fun h => (wpair w).resolve_left h
    · exact fun h k => wdis w ⟨k,h⟩
  have posClopen : IsClopen pos := ⟨isOpen_compl_iff.mp (negEq.symm ▸ negOpen),posOpen⟩
  let lab : W → Bool := pos.boolIndicator
  have labc : Continuous lab := continuous_boolIndicator_iff_isClopen pos |>.mpr posClopen
  let select : U × Bool → Vec n := fun v => if v.2 = true then pick v.1 else -pick v.1
  have select0 (v : U × Bool) : select v ≠ 0 := by
    cases v with
    | mk u b => cases b <;> simp [select,hp0]
  have selectEq (v : U × Bool) : g (select v) = coordU v.1 := by
    cases v with
    | mk u bit => cases bit <;> simp [select,(hp u).1,map_neg g a b ha bounds]
  let back : U × Bool → W := fun v =>
    ⟨⟨select v,select0 v⟩,by
      change l1 (g x) (g (select v)) < a*r
      rw [selectEq]
      exact v.1.2⟩
  have cselect : Continuous select := by
    have hcl : IsClopen {v : U × Bool | v.2 = true} := by
      simpa only [Set.preimage,Set.mem_singleton_iff] using
        (isClopen_discrete ({true} : Set Bool)).preimage
          (continuous_snd : Continuous (Prod.snd : U × Bool → Bool))
    apply Continuous.if (fun v hv => by rw [hcl.frontier_eq] at hv; exact hv.elim)
      (pickc.comp continuous_fst) (pickc.comp continuous_fst).neg
  have cback : Continuous back := (cselect.subtype_mk _).subtype_mk _
  have selected_unique (w : W) :
      (l1 x (coordW w) < r → pick (out w) = coordW w) ∧
      (l1 x (-coordW w) < r → pick (out w) = -coordW w) := by
    have hh := nearby_unique_sheet g a b ha bounds onto x (coordU (out w)) r hr
      (out w).1.2.1 (out w).2
    obtain ⟨z,hz,hunique⟩ := hh
    have hpz := hunique _ (hp (out w))
    constructor
    · intro hw
      exact hpz.trans (hunique _ ⟨rfl,hw⟩).symm
    · intro hw
      exact hpz.trans (hunique _ ⟨map_neg g a b ha bounds _,hw⟩).symm
  -- The two maps are inverse; projection to U is precisely f.
  refine ⟨inferInstance,U,hyU,hU,hU.preimage cf,?_,?_⟩
  · exact
      { toFun := fun w => (out w,lab w)
        invFun := back
        left_inv := by
          intro w
          apply Subtype.ext
          apply Subtype.ext
          change select (out w,lab w) = coordW w
          by_cases hw : l1 x (coordW w) < r
          · have hpos : w ∈ pos := hw
            simp [select,lab,Set.boolIndicator,hpos,(selected_unique w).1 hw]
          · have hn := (wpair w).resolve_left hw
            have hnpos : w ∉ pos := hw
            simp [select,lab,Set.boolIndicator,hnpos,(selected_unique w).2 hn]
        right_inv := by
          intro v
          apply Prod.ext
          · apply Subtype.ext
            apply Subtype.ext
            exact selectEq v
          · cases v with
            | mk u b =>
              cases b
              · have hn : ¬ l1 x (-pick u) < r :=
                    fun h => sheets_disjoint x (pick u) r hr hrp ⟨(hp u).2,h⟩
                simp [lab,Set.boolIndicator,pos,back,select,coordW,hn]
              · simp [lab,Set.boolIndicator,pos,back,select,coordW,(hp u).2]
        continuous_toFun := outc.prodMk labc
        continuous_invFun := cback }
  · intro w
    rfl

#print axioms punctured_cover
end HLHalf.Cover

