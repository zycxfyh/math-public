/- Independent conditional combinatorial template, no fixed seed or external data. -/
import IARChung50Degree

namespace IARChung50.Template
open IARChung50

abbrev V := Fin 51
abbrev B := Fin 3
abbrev Sat := Fin 2
def old (v : V) : Prop := v.val < 50
def z : V := 50
def sat (s : Sat) : V := ⟨48+s.val, by omega⟩
def flip (s : Sat) : Sat := ⟨1-s.val, by omega⟩
def missing (i : B) : Col := ⟨i.val, by omega⟩
def block (i : B) : Finset V :=
  Finset.univ.filter (fun v => v.val < 48 ∧ v.val / 16 = i.val)
instance (v : V) : Decidable (old v) := by unfold old; infer_instance
theorem old_sat : ∀ s : Sat, old (sat s) := by decide +kernel
theorem block_old : ∀ i : B, ∀ v ∈ block i, old v := by decide +kernel
theorem block_card : ∀ i : B, (block i).card = 16 := by decide +kernel
theorem sat_out : ∀ s : Sat, ∀ i : B, sat s ∉ block i := by decide +kernel
theorem z_out : ∀ i : B, z ∉ block i := by decide +kernel
theorem z_ne_sat : ∀ s : Sat, z ≠ sat s := by decide +kernel
theorem z_ne_old : ∀ v : V, old v → z ≠ v := by decide +kernel
theorem flip_ne : ∀ s : Sat, sat s ≠ sat (flip s) := by decide +kernel
theorem block_nonsat : ∀ i : B, ∀ v ∈ block i, ∀ s : Sat, v ≠ sat s := by decide +kernel
theorem four_or_missing : ∀ c : Col, c ≠ 3 → ∃ i : B, missing i = c := by decide +kernel

-- The reference is a 50-vertex colouring extended with an unused sentinel.
-- Only pairs of old vertices are compared in OneEdit or in the hypotheses.
def liftReference (r : Fin 50 → Fin 50 → Col) (a b : V) : Col :=
  if ha : old a then
    if hb : old b then r ⟨a.val,ha⟩ ⟨b.val,hb⟩ else 0
  else 0

def OneEdit (ref C : V → V → Col) : Prop :=
  ∀ a b u w : V, old a → old b → old u → old w → a ≠ b → u ≠ w →
    C a b ≠ ref a b → C u w ≠ ref u w →
    (a = u ∧ b = w) ∨ (a = w ∧ b = u)
def Uniform (C : V → V → Col) (s : Sat) : Prop :=
  ∀ i : B, ∀ v ∈ block i, C (sat s) v = missing i

theorem uniform_omits {C : V → V → Col} (good : NoMono C) (s : Sat)
    (unif : Uniform C s) (i : B) : Omit C (block i) (missing i) := by
  intro u hu w hw ne e
  have hsu := unif i u hu
  have hsw := unif i w hw
  exact good (sat s) u w (Ne.symm (block_nonsat i u hu s))
    (Ne.symm (block_nonsat i w hw s)) ne ⟨hsu.trans hsw.symm,hsu.trans e.symm⟩

theorem forced_fourth {C : V → V → Col} (sym : Symm C) (good : NoMono C)
    (s : Sat) (unif : Uniform C s) (p : V) (hp : p ≠ sat s)
    (outside : ∀ i : B, p ∉ block i) : C p (sat s) = 3 := by
  by_contra hn
  obtain ⟨i,hi⟩ := four_or_missing (C p (sat s)) hn
  obtain ⟨w,hw,he⟩ := forced_missing sym good (block_card i) (outside i) (uniform_omits good s unif i)
  have hpw : p ≠ w := fun eq => outside i (eq.symm ▸ hw)
  have hsw := unif i w hw
  exact good p (sat s) w hp hpw (Ne.symm (block_nonsat i w hw s))
    ⟨hi.symm.trans he.symm,hi.symm.trans hsw.symm⟩

theorem only_bad_edge {ref C : V → V → Col} (one : OneEdit ref C)
    {a b : V} (ha : old a) (hb : old b) (hab : a ≠ b) (bad : C a b ≠ ref a b) :
    ∀ u w : V, old u → old w → u ≠ w →
      ¬ ((a = u ∧ b = w) ∨ (a = w ∧ b = u)) → C u w = ref u w := by
  intro u w hu hw ne sep
  by_contra h
  exact sep (one a b u w ha hb hu hw hab ne bad h)

def Arms (ref : V → V → Col) : Prop :=
  ∀ s : Sat, ∀ i : B, ∀ v ∈ block i, ref (sat s) v = missing i

def SatellitePair (ref : V → V → Col) : Prop :=
  ∀ s : Sat, ref (sat s) (sat (flip s)) = 3

def BridgeCondition (ref : V → V → Col) : Prop :=
  ∀ i : B, ∀ v ∈ block i, ∃ u : V,
    old u ∧ u ∉ block i ∧ (∀ s : Sat, u ≠ sat s) ∧
    ∀ c : Col, ∃ q ∈ block i, ref u q = c ∧
      (if q = v then missing i else ref v q) = c

theorem no_one_edge_extension (ref C : V → V → Col)
    (arms : Arms ref) (pair : SatellitePair ref) (bridge : BridgeCondition ref)
    (sym : Symm C) (good : NoMono C) (one : OneEdit ref C) : False := by
  by_cases changed : ∃ s : Sat, ∃ i : B, ∃ v ∈ block i, C (sat s) v ≠ missing i
  · obtain ⟨s,j,v,hv,bad⟩ := changed
    have bad' : C (sat s) v ≠ ref (sat s) v := by
      rw [arms s j v hv]
      exact bad
    have only := only_bad_edge one (old_sat s) (block_old j v hv)
      (Ne.symm (block_nonsat j v hv s)) bad'
    have other : Uniform C (flip s) := by
      intro i w hw
      have hn : ¬ ((sat s = sat (flip s) ∧ v = w) ∨ (sat s = w ∧ v = sat (flip s))) := by
        rintro (⟨h,_⟩|⟨h,_⟩)
        · exact flip_ne s h
        · exact block_nonsat i w hw s h.symm
      rw [only _ _ (old_sat (flip s)) (block_old i w hw)
        (Ne.symm (block_nonsat i w hw (flip s))) hn]
      exact arms (flip s) i w hw
    have hy : C z (sat (flip s)) = 3 :=
      forced_fourth sym good (flip s) other z (z_ne_sat (flip s)) z_out
    have hxy : C (sat s) (sat (flip s)) = 3 := by
      have sep : ¬ ((sat s = sat s ∧ v = sat (flip s)) ∨
          (sat s = sat (flip s) ∧ v = sat s)) := by
        rintro (⟨_,h⟩|⟨h,_⟩)
        · exact block_nonsat j v hv (flip s) h
        · exact flip_ne s h
      rw [only _ _ (old_sat s) (old_sat (flip s)) (flip_ne s) sep]
      exact pair s
    have hxne : C z (sat s) ≠ 3 := by
      intro e
      exact good z (sat s) (sat (flip s)) (z_ne_sat s) (z_ne_sat (flip s))
        (flip_ne s) ⟨e.trans hy.symm,e.trans hxy.symm⟩
    obtain ⟨i,hi⟩ := four_or_missing (C z (sat s)) hxne
    have homit : Omit C (block i) (missing i) := uniform_omits good (flip s) other i
    have unique : ∀ w ∈ block i, C z w = missing i → w = v := by
      intro w hw he
      by_contra ne
      have sep : ¬ ((sat s = sat s ∧ v = w) ∨ (sat s = w ∧ v = sat s)) := by
        rintro (⟨_,h⟩|⟨h,_⟩)
        · exact ne h.symm
        · exact block_nonsat i w hw s h.symm
      have hsw : C (sat s) w = missing i := by
        rw [only _ _ (old_sat s) (block_old i w hw)
          (Ne.symm (block_nonsat i w hw s)) sep]
        exact arms s i w hw
      exact good z (sat s) w (z_ne_sat s) (z_ne_old w (block_old i w hw))
        (Ne.symm (block_nonsat i w hw s)) ⟨hi.symm.trans he.symm,hi.symm.trans hsw.symm⟩
    obtain ⟨w,hw,hzw⟩ := forced_missing sym good (block_card i) (z_out i) homit
    have eq := unique w hw hzw
    have hvi : v ∈ block i := eq ▸ hw
    have hzv : C z v = missing i := eq ▸ hzw
    have clone := clone_block sym good (block_card i) hvi (z_out i) homit
      (fun a ha ne he => ne (unique a ha he))
    have blockEdge : ∀ a b : V, old a → old b → a ≠ b →
        a ≠ sat s → b ≠ sat s → C a b = ref a b := by
      intro a b ha hb hab hAs hBs
      apply only a b ha hb hab
      rintro (⟨h,_⟩|⟨h,_⟩)
      · exact hAs h.symm
      · exact hBs h.symm
    obtain ⟨u,hu,hout,hnonsat,hwit⟩ := bridge i v hvi
    let c := C z u
    obtain ⟨q,hq,huq,hvq⟩ := hwit c
    have hqv : C z q = c := by
      by_cases eq : q = v
      · have h' : (if q = v then missing i else ref v q) = c := hvq
        rw [if_pos eq] at h'
        rw [eq,hzv]
        exact h'
      · have hcl := clone q hq eq
        rw [blockEdge v q (block_old i v hvi) (block_old i q hq)
          (Ne.symm eq) (block_nonsat i v hvi s) (block_nonsat i q hq s)] at hcl
        rw [if_neg eq] at hvq
        exact hcl.trans hvq
    have huq' : C u q = c := by
      rw [blockEdge u q hu (block_old i q hq) (fun h => hout (show u ∈ block i from h.symm ▸ hq))
        (hnonsat s) (block_nonsat i q hq s)]
      exact huq
    exact good z u q (z_ne_old u hu) (z_ne_old q (block_old i q hq))
      (fun h => hout (show u ∈ block i from h.symm ▸ hq)) ⟨hqv.symm,huq'.symm⟩
  · have all : ∀ s : Sat, Uniform C s := by
      intro s i v hv
      by_contra h
      exact changed ⟨s,i,v,hv,h⟩
    have h0 : C z (sat 0) = 3 := forced_fourth sym good 0 (all 0) z (z_ne_sat 0) z_out
    have h1 : C z (sat 1) = 3 := forced_fourth sym good 1 (all 1) z (z_ne_sat 1) z_out
    have ne : sat 0 ≠ sat 1 := by decide
    have hp : C (sat 0) (sat 1) = 3 :=
      forced_fourth sym good 1 (all 1) (sat 0) ne (sat_out 0)
    exact good z (sat 0) (sat 1) (z_ne_sat 0) (z_ne_sat 1) ne
      ⟨h0.trans h1.symm,h0.trans hp.symm⟩

-- Literal Fin50 reference consumer, not an arbitrary Fin51 seed claim.
theorem no_one_edit_of_reference (r : Fin 50 → Fin 50 → Col)
    (C : V → V → Col) (arms : Arms (liftReference r))
    (pair : SatellitePair (liftReference r)) (bridge : BridgeCondition (liftReference r))
    (sym : Symm C) (good : NoMono C) (one : OneEdit (liftReference r) C) : False :=
  no_one_edge_extension (liftReference r) C arms pair bridge sym good one

-- All-zero reference fails the bridge hypothesis, independently of any seed.
theorem constant_reference_no_bridge : ¬ BridgeCondition (fun _ _ => 0) := by
  intro h
  have hv : (0 : V) ∈ block 0 := by decide
  obtain ⟨u,_,_,_,all⟩ := h 0 0 hv
  obtain ⟨q,_,he,_⟩ := all (1 : Col)
  exact (by decide : (0 : Col) ≠ 1) he

#print axioms no_one_edge_extension
#print axioms no_one_edit_of_reference
#print axioms constant_reference_no_bridge
end IARChung50.Template
