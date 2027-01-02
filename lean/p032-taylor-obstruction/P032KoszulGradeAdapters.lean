/-
  P032 review-delta candidate, UNCOMPILED. These are the exact missing
  grading and augmentation adapters between the native Taylor resolution,
  its base-changed DGA, and the doubly graded free H-module resolution.
-/
module
public import P032TensorDGA
public import P032FibreDGTotal

@[expose] public section
noncomputable section
namespace P032Taylor.FibreKoszul
open Origin TensorProduct
open scoped BigOperators

open scoped ZeroObject

/-- Actual original R-algebra augmentation, not just a ring map. -/
def rationalAugAlg : A →ₐ[R] Target where
  __ := TaylorAlg.rationalAug
  commutes' r := rfl

theorem rationalAugAlg_positive {n : ℕ} {p : A}
    (hn : n ≠ 0) (hp : TaylorAlg.degree n p) : rationalAugAlg p=0 := by
  change Origin.quotient p.coords.zero=0
  rw [hp.1 hn,map_zero]

/-- Each actual homogeneous Taylor module is a native R-submodule. -/
def taylorGrade (n : ℕ) : Submodule R A where
  carrier := {p | TaylorAlg.degree n p}
  zero_mem' := by simp [TaylorAlg.degree]
  add_mem' := by
    intro p q hp hq
    change TaylorAlg.degree n p at hp
    change TaylorAlg.degree n q at hq
    obtain ⟨p0,p1,p2,p3⟩ := hp
    obtain ⟨q0,q1,q2,q3⟩ := hq
    refine ⟨?_,?_,?_,?_⟩
    all_goals intro h <;> simp [p0,p1,p2,p3,q0,q1,q2,q3,h]
  smul_mem' := by
    intro r p hp
    change TaylorAlg.degree n p at hp
    obtain ⟨p0,p1,p2,p3⟩ := hp
    refine ⟨?_,?_,?_,?_⟩
    all_goals intro h <;> simp [p0,p1,p2,p3,h]

theorem insert_degree (n : ℕ) (v : DerivedNative.term n) :
    TaylorAlg.degree n (insertDegree n v) := by
  match n with
  | 0 => exact ⟨fun h => False.elim (h rfl),fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | 1 => exact ⟨fun _ => rfl,fun h => False.elim (h rfl),fun _ => rfl,fun _ => rfl⟩
  | 2 => exact ⟨fun _ => rfl,fun _ => rfl,fun h => False.elim (h rfl),fun _ => rfl⟩
  | 3 => exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun h => False.elim (h rfl)⟩
  | n+4 => exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def insertGrade (n : ℕ) : DerivedNative.term n →ₗ[R] taylorGrade n where
  toFun v := ⟨insertDegree n v,insert_degree n v⟩
  map_add' u v := Subtype.ext (map_add _ _ _)
  map_smul' r v := Subtype.ext (map_smul _ _ _)

/-- The degreewise-free native projective resolution is precisely the
    homogeneous component of the total Taylor DGA, in *every* degree. -/
def termGradeEquiv (n : ℕ) : DerivedNative.term n ≃ₗ[R] taylorGrade n :=
  LinearEquiv.ofBijective (insertGrade n) (by
    constructor
    · intro v w h
      have eq := congrArg Subtype.val h
      change insertDegree n v=insertDegree n w at eq
      match n with
      | 0 => exact congrArg (fun p : A => p.coords.zero) eq
      | 1 => exact congrArg (fun p : A => p.coords.one) eq
      | 2 => exact congrArg (fun p : A => p.coords.two) eq
      | 3 => exact congrArg (fun p : A => p.coords.three) eq
      | n+4 =>
        haveI : Subsingleton (DerivedNative.term (n+4)) :=
          ModuleCat.subsingleton_of_isZero (by
            change CategoryTheory.Limits.IsZero (0 : ModuleCat.{0} R)
            exact CategoryTheory.Limits.isZero_zero _)
        exact Subsingleton.elim v w
    · intro p
      have hp : TaylorAlg.degree n p.val := p.property
      match n with
      | 0 =>
        refine ⟨p.val.coords.zero,Subtype.ext ?_⟩
        apply TaylorAlg.ext_coords
        · rfl
        · exact (hp.2.1 (by decide)).symm
        · exact (hp.2.2.1 (by decide)).symm
        · exact (hp.2.2.2 (by decide)).symm
      | 1 =>
        refine ⟨p.val.coords.one,Subtype.ext ?_⟩
        apply TaylorAlg.ext_coords
        · exact (hp.1 (by decide)).symm
        · rfl
        · exact (hp.2.2.1 (by decide)).symm
        · exact (hp.2.2.2 (by decide)).symm
      | 2 =>
        refine ⟨p.val.coords.two,Subtype.ext ?_⟩
        apply TaylorAlg.ext_coords
        · exact (hp.1 (by decide)).symm
        · exact (hp.2.1 (by decide)).symm
        · rfl
        · exact (hp.2.2.2 (by decide)).symm
      | 3 =>
        refine ⟨p.val.coords.three,Subtype.ext ?_⟩
        apply TaylorAlg.ext_coords
        · exact (hp.1 (by decide)).symm
        · exact (hp.2.1 (by decide)).symm
        · exact (hp.2.2.1 (by decide)).symm
        · rfl
      | n+4 =>
        refine ⟨0,Subtype.ext ?_⟩
        change insertDegree (n+4) 0=p.val
        rw [map_zero,TaylorAlg.degree_above_three (by omega) hp])

@[simp] theorem termGradeEquiv_value (n : ℕ) (v : DerivedNative.term n) :
    (termGradeEquiv n v).val=insertDegree n v := rfl

theorem reduce_degree (n : ℕ) (p : A) (hp : TaylorAlg.degree n p) :
    TaylorAlg.degree (x:=(0:K)) (y:=0) n (totalReduce π p.coords) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro hn
    change π p.coords.zero=0
    rw [hp.1 hn,map_zero]
  · intro hn
    change reduce π p.coords.one=0
    rw [hp.2.1 hn]
    ext <;> simp [reduce]
  · intro hn
    change reduce π p.coords.two=0
    rw [hp.2.2.1 hn]
    ext <;> simp [reduce]
  · intro hn
    change π p.coords.three=0
    rw [hp.2.2.2 hn,map_zero]

theorem residue_homogeneous (n : ℕ) (p : A) (hp : TaylorAlg.degree n p) :
    homPart n (toWeight (totalReduce π p.coords)) := by
  rw [homPart_taylorDegree,from_to_weight]
  exact reduce_degree n p hp

theorem homPart_smul {k : Type} [Field k] (d : ℕ) (a : k) (h : H k)
    (hh : homPart d h) : homPart d (a•h) := by
  refine ⟨?_,?_,?_⟩
  · intro hn; simp [hh.1 hn]
  · intro i hn; simp [hh.2.1 i hn]
  · intro hn; simp [hh.2.2 hn]

/-- The actual algebra fibre equivalence preserves the original
    homological degree (not merely a fresh weight grading). -/
theorem fibre_insert_homogeneous (n : ℕ) (a : K) (v : DerivedNative.term n) :
    homPart n (fibreAlgEquiv (a ⊗ₜ[R] insertDegree n v)) := by
  change homPart n (fibreAlgHom (a ⊗ₜ[R] insertDegree n v))
  rw [fibreAlgHom_eq_linear,bcLinear_tmul]
  exact homPart_smul n a _ (residue_homogeneous n _ (insert_degree n v))

/-- Native K-algebra augmentation and its actual scalar/positive degrees. -/
def residueAugAlg {k : Type} [Field k] : H k →ₐ[k] k where
  __ := H.aug
  commutes' a := rfl

theorem residueAug_bidegree {k : Type} [Field k] {w d : ℕ} {h : H k}
    (hw : H.homogeneous w h) (hd : homPart d h) (hn : w≠0 ∨ d≠0) :
    residueAugAlg h=0 := by
  change h.scalar=0
  exact hn.elim hw.1 hd.1

section ResolutionGrades
variable (k : Type) [Field k]

/-- The mask retains exactly one simultaneous weight/internal degree.
    This is an actual coefficient tensor in Cn, not an external label. -/
def maskedC (n weight w off d : ℕ) (f : Cn k n) : Cn k n := by
  refine ⟨fun l => if w=weight ∧ off+wordDegree l=d then f.val l else 0,?_,?_⟩
  · intro l hn
    simp [f.property.1 l hn]
  · intro l r
    change (if w=weight ∧ off+wordDegree (l++0::1::r)=d then f.val (l++0::1::r) else 0) =
      (if w=weight ∧ off+wordDegree (l++1::0::r)=d then f.val (l++1::0::r) else 0)
    rw [wordDegree_swap,f.property.2 l r]

@[simp] theorem maskedC_apply (n weight w off d : ℕ) (f : Cn k n) (l : List (Fin 6)) :
    (maskedC k n weight w off d f).val l =
      if w=weight ∧ off+wordDegree l=d then f.val l else 0 := rfl

def fCoeff0 (n : ℕ) (l : List (Fin 6)) : F k n →ₗ[k] k where
  toFun v := v.1.val l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fCoeff1 (n : ℕ) (i : Fin 6) (l : List (Fin 6)) : F k n →ₗ[k] k where
  toFun v := (v.2.1 i).val l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fCoeff2 (n : ℕ) (l : List (Fin 6)) : F k n →ₗ[k] k where
  toFun v := v.2.2.val l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fCoeff_ext {n : ℕ} {v u : F k n}
    (h0 : ∀ l, fCoeff0 k n l v=fCoeff0 k n l u)
    (h1 : ∀ i l, fCoeff1 k n i l v=fCoeff1 k n i l u)
    (h2 : ∀ l, fCoeff2 k n l v=fCoeff2 k n l u) : v=u := by
  apply Prod.ext
  · apply Subtype.ext; funext l; exact h0 l
  · apply Prod.ext
    · funext i; apply Subtype.ext; funext l; exact h1 i l
    · apply Subtype.ext; funext l; exact h2 l

def fBiproj (n w d : ℕ) : F k n →ₗ[k] F k n where
  toFun v := (maskedC k n n w 0 d v.1,
    fun i => maskedC k n (n+1) w (letterDegree i) d (v.2.1 i),
    maskedC k n (n+2) w 2 d v.2.2)
  map_add' v u := by
    apply fCoeff_ext k
    · intro l
      change (if w=n ∧ 0+wordDegree l=d then v.1.val l+u.1.val l else 0)=
        (if w=n ∧ 0+wordDegree l=d then v.1.val l else 0)+
        (if w=n ∧ 0+wordDegree l=d then u.1.val l else 0)
      split <;> simp_all
    · intro i l
      change (if w=n+1 ∧ letterDegree i+wordDegree l=d then
          (v.2.1 i).val l+(u.2.1 i).val l else 0)=
        (if w=n+1 ∧ letterDegree i+wordDegree l=d then (v.2.1 i).val l else 0)+
        (if w=n+1 ∧ letterDegree i+wordDegree l=d then (u.2.1 i).val l else 0)
      split <;> simp_all
    · intro l
      change (if w=n+2 ∧ 2+wordDegree l=d then v.2.2.val l+u.2.2.val l else 0)=
        (if w=n+2 ∧ 2+wordDegree l=d then v.2.2.val l else 0)+
        (if w=n+2 ∧ 2+wordDegree l=d then u.2.2.val l else 0)
      split <;> simp_all
  map_smul' r v := by
    apply fCoeff_ext k
    · intro l
      change (if w=n ∧ 0+wordDegree l=d then r*v.1.val l else 0)=
        r*(if w=n ∧ 0+wordDegree l=d then v.1.val l else 0)
      split <;> simp_all
    · intro i l
      change (if w=n+1 ∧ letterDegree i+wordDegree l=d then r*(v.2.1 i).val l else 0)=
        r*(if w=n+1 ∧ letterDegree i+wordDegree l=d then (v.2.1 i).val l else 0)
      split <;> simp_all
    · intro l
      change (if w=n+2 ∧ 2+wordDegree l=d then r*v.2.2.val l else 0)=
        r*(if w=n+2 ∧ 2+wordDegree l=d then v.2.2.val l else 0)
      split <;> simp_all

@[simp] theorem coeff0_proj (n w d : ℕ) (l : List (Fin 6)) (v : F k n) :
    fCoeff0 k n l (fBiproj k n w d v)=
      if w=n ∧ wordDegree l=d then fCoeff0 k n l v else 0 := by
  change (if w=n ∧ 0+wordDegree l=d then _ else _)=_
  simp [fCoeff0]

@[simp] theorem coeff1_proj (n w d : ℕ) (i : Fin 6) (l : List (Fin 6)) (v : F k n) :
    fCoeff1 k n i l (fBiproj k n w d v)=
      if w=n+1 ∧ letterDegree i+wordDegree l=d then fCoeff1 k n i l v else 0 := rfl

@[simp] theorem coeff2_proj (n w d : ℕ) (l : List (Fin 6)) (v : F k n) :
    fCoeff2 k n l (fBiproj k n w d v)=
      if w=n+2 ∧ 2+wordDegree l=d then fCoeff2 k n l v else 0 := rfl

theorem fBiproj_mem (n w d : ℕ) (v : F k n) :
    weightPart k n w (fBiproj k n w d v) ∧
      internalF k n d (fBiproj k n w d v) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro hw; apply Subtype.ext; funext l; simp [fBiproj,hw]
  · intro hw; funext i; apply Subtype.ext; funext l; simp [fBiproj,hw]
  · intro hw; apply Subtype.ext; funext l; simp [fBiproj,hw]
  · intro l hd; simp [fBiproj,hd]
  · intro i l hd; simp [fBiproj,hd]
  · intro l hd; simp [fBiproj,hd]

theorem fBiproj_fixed (n w d : ℕ) (v : F k n) :
    fBiproj k n w d v=v ↔ weightPart k n w v ∧ internalF k n d v := by
  constructor
  · intro e
    rw [← e]
    exact fBiproj_mem k n w d v
  · rintro ⟨hw,hd⟩
    apply fCoeff_ext k
    · intro l
      rw [coeff0_proj]
      by_cases hW : w=n
      · by_cases hD : wordDegree l=d <;> simp [hW,hD,fCoeff0,hd.1 l]
      · simp [hW,fCoeff0,hw.1 hW]
    · intro i l
      rw [coeff1_proj]
      by_cases hW : w=n+1
      · by_cases hD : letterDegree i+wordDegree l=d <;>
          simp [hW,hD,fCoeff1,hd.2.1 i l]
      · simp [hW,fCoeff1,hw.2.1 hW]
    · intro l
      rw [coeff2_proj]
      by_cases hW : w=n+2
      · by_cases hD : 2+wordDegree l=d <;> simp [hW,hD,fCoeff2,hd.2.2 l]
      · simp [hW,fCoeff2,hw.2.2 hW]

private theorem mask_orthogonal (w d W D weight degree : ℕ) (r : k) :
    (if w=weight ∧ degree=d then
      (if W=weight ∧ degree=D then r else 0) else 0)=
      if w=W ∧ d=D then (if w=weight ∧ degree=d then r else 0) else 0 := by
  by_cases h : w=W ∧ d=D
  · rw [if_pos h]
    obtain ⟨rfl,rfl⟩ := h
    split <;> simp_all
  · rw [if_neg h]
    by_cases h1 : w=weight ∧ degree=d
    · by_cases h2 : W=weight ∧ degree=D
      · exact False.elim (h ⟨h1.1.trans h2.1.symm,h1.2.symm.trans h2.2⟩)
      · rw [if_pos h1,if_neg h2]
    · simp [h1]

theorem fBiproj_orthogonal (n w d W D : ℕ) (v : F k n) :
    fBiproj k n w d (fBiproj k n W D v)=
      if w=W ∧ d=D then fBiproj k n w d v else 0 := by
  have h : ∀ (f : F k n →ₗ[k] k),
      f (if w=W ∧ d=D then fBiproj k n w d v else 0)=
        if w=W ∧ d=D then f (fBiproj k n w d v) else 0 := by
    intro f; split <;> simp_all
  apply fCoeff_ext k
  · intro l
    rw [h]
    simp only [coeff0_proj]
    exact mask_orthogonal k w d W D n (wordDegree l) _
  · intro i l
    rw [h]
    simp only [coeff1_proj]
    exact mask_orthogonal k w d W D (n+1) (letterDegree i+wordDegree l) _
  · intro l
    rw [h]
    simp only [coeff2_proj]
    exact mask_orthogonal k w d W D (n+2) (2+wordDegree l) _

private theorem sum_mask (n weight off : ℕ) (hw : weight<n+3) (ho : off≤3)
    (f : Cn k n) (l : List (Fin 6)) :
    (∑ w : Fin (n+3), ∑ d : Fin (3*n+4),
      if w.val=weight ∧ off+wordDegree l=d.val then f.val l else 0)=f.val l := by
  classical
  by_cases hl : l.length=n
  · have hb := wordDegree_bound l
    let a : Fin (n+3) := ⟨weight,hw⟩
    let b : Fin (3*n+4) := ⟨off+wordDegree l,by omega⟩
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · simp [a,b]
      · intro d _ hd
        have hn : off+wordDegree l≠d.val := fun e => hd (Fin.ext e.symm)
        simp [hn]
    · intro w _ hne
      have hn : w.val≠weight := fun e => hne (Fin.ext e)
      simp [hn]
  · simp [f.property.1 l hl]

/-- Finite, simultaneous direct-sum decomposition for each actual F_n.
    Every potential bidegree outside the displayed finite support is zero. -/
theorem fBiproj_sum (n : ℕ) (v : F k n) :
    (∑ w : Fin (n+3), ∑ d : Fin (3*n+4), fBiproj k n w.val d.val v)=v := by
  classical
  apply fCoeff_ext k
  · intro l
    simp only [map_sum,coeff0_proj]
    simpa [fCoeff0] using sum_mask k n n 0 (by omega) (by decide) v.1 l
  · intro i l
    simp only [map_sum,coeff1_proj]
    have hi : letterDegree i≤3 := by fin_cases i <;> decide
    simpa [fCoeff1] using sum_mask k n (n+1) (letterDegree i) (by omega) hi (v.2.1 i) l
  · intro l
    simp only [map_sum,coeff2_proj]
    simpa [fCoeff2] using sum_mask k n (n+2) 2 (by omega) (by decide) v.2.2 l

/-- The actual resolution augmentation is bidegree (0,0). -/
theorem resolutionAug_bidegree {w d : ℕ} {v : F k 0}
    (hw : weightPart k 0 w v) (hd : internalF k 0 d v) (hn : w≠0 ∨ d≠0) :
    augmentation k v=0 := by
  change v.1.val []=0
  rcases hn with h|h
  · simp [hw.1 h]
  · exact hd.1 [] (Ne.symm h)

end ResolutionGrades
end P032Taylor.FibreKoszul
