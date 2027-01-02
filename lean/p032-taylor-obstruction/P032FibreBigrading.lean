/-
  P032 candidate, UNCOMPILED. Compatibility of the two gradings required
  by BCLP Section 2. The internal degree of a word is the sum of its
  actual Taylor homological letter-degrees, not its length.
-/
module
public import P032FibreLinearResolution
public import P032TaylorDGA
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section
noncomputable section
namespace P032Taylor.FibreKoszul
open P032Taylor.Strands
open scoped BigOperators

variable (k : Type) [Field k]

def letterDegree (i : Fin 6) : ℕ := (![1,1,1,2,2,3] : Fin 6 → ℕ) i

def wordDegree (w : List (Fin 6)) : ℕ := (w.map letterDegree).sum

@[simp] theorem wordDegree_nil : wordDegree []=0 := rfl
@[simp] theorem wordDegree_cons (i : Fin 6) (w : List (Fin 6)) :
    wordDegree (i::w)=letterDegree i+wordDegree w := rfl
theorem wordDegree_append (l r : List (Fin 6)) :
    wordDegree (l++r)=wordDegree l+wordDegree r := by
  simp [wordDegree,List.sum_append]

@[simp] theorem letterDegree_0 : letterDegree 0=1 := rfl
@[simp] theorem letterDegree_1 : letterDegree 1=1 := rfl

theorem wordDegree_swap (l r : List (Fin 6)) :
    wordDegree (l++0::1::r)=wordDegree (l++1::0::r) := by
  simp [wordDegree_append]

theorem wordDegree_bound (w : List (Fin 6)) : wordDegree w≤3*w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hi : letterDegree i≤3 := by fin_cases i <;> decide
    simp only [wordDegree_cons,List.length_cons]
    omega

/-- True internal homogeneous subspace of the coefficient tensor space. -/
def internal (n d : ℕ) : Submodule k (Cn k n) where
  carrier := {f | ∀ w, wordDegree w≠d → f.val w=0}
  zero_mem' := by
    change ∀ w : List (Fin 6), wordDegree w ≠ d → (0 : Cn k n).val w=0
    intro w hw
    rfl
  add_mem' := by intro f g hf hg w h; exact by simp [hf w h,hg w h]
  smul_mem' := by intro r f hf w h; exact by simp [hf w h]

def slice (n d : ℕ) (f : Cn k n) : Cn k n := by
  refine ⟨fun w => if wordDegree w=d then f.val w else 0,?_,?_⟩
  · intro w hw
    simp [f.property.1 w hw]
  · intro l r
    change (if wordDegree (l++0::1::r)=d then f.val (l++0::1::r) else 0) =
      (if wordDegree (l++1::0::r)=d then f.val (l++1::0::r) else 0)
    rw [wordDegree_swap]
    simp [f.property.2 l r]

theorem slice_mem (n d : ℕ) (f : Cn k n) : slice k n d f ∈ internal k n d := by
  intro w h
  simp [slice,h]

theorem slice_apply (n d : ℕ) (f : Cn k n) (w : List (Fin 6)) :
    (slice k n d f).val w=if wordDegree w=d then f.val w else 0 := rfl

def sliceLinear (n d : ℕ) : Cn k n →ₗ[k] internal k n d where
  toFun f := ⟨slice k n d f,slice_mem k n d f⟩
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext w
    by_cases h : wordDegree w=d <;> simp [slice_apply,h]
  map_smul' t f := by
    apply Subtype.ext
    apply Subtype.ext
    funext w
    by_cases h : wordDegree w=d <;> simp [slice_apply,h]

/-- Unique finite direct decomposition by internal degree. -/
def splitInternal (n : ℕ) : Cn k n ≃ₗ[k]
    (∀ d : Fin (3*n+1), internal k n d.val) where
  toFun f d := sliceLinear k n d.val f
  invFun g := ∑ d, (g d).val
  left_inv f := by
    apply Subtype.ext
    funext w
    change (∑ d : Fin (3*n+1), (slice k n d.val f : Cn k n)).val w=f.val w
    let ev : Cn k n →ₗ[k] k := { toFun := fun f => f.val w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change ev (∑ d : Fin (3*n+1), slice k n d.val f) = f.val w
    rw [map_sum]
    change (∑ d : Fin (3*n+1), (slice k n d.val f).val w)=f.val w
    simp only [slice_apply]
    by_cases hlen : w.length=n
    · let d : Fin (3*n+1) := ⟨wordDegree w,by have hw:=wordDegree_bound w; omega⟩
      rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d)]
      · simp [d]
      · intro j _ hj
        have hn : wordDegree w≠j.val := by
          intro e
          exact hj (Fin.ext e.symm)
        simp [hn]
    · simp [f.property.1 w hlen]
  right_inv g := by
    funext d
    apply Subtype.ext
    apply Subtype.ext
    funext w
    change (slice k n d.val (∑ j : Fin (3*n+1), (g j).val)).val w=(g d).val.val w
    rw [slice_apply]
    by_cases hd : wordDegree w=d.val
    · rw [if_pos hd]
      let ev : Cn k n →ₗ[k] k := { toFun := fun f => f.val w, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      change ev (∑ j : Fin (3*n+1), (g j).val) = (g d).val.val w
      rw [map_sum]
      change (∑ j : Fin (3*n+1), (g j).val.val w)=(g d).val.val w
      rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d)]
      intro j _ hj
      exact (g j).property w (fun e => hj (Fin.ext (e.symm.trans hd)))
    · rw [if_neg hd,(g d).property w hd]
  map_add' f g := by funext d; exact map_add _ _ _
  map_smul' a f := by funext d; exact map_smul _ _ _

abbrev GI (n : ℕ) :=
  Σ d : Fin (3*n+1), Module.Basis.ofVectorSpaceIndex k (internal k n d.val)

def gradedBasis (n : ℕ) : Module.Basis (GI k n) k (Cn k n) :=
  (Pi.basis (fun d : Fin (3*n+1) =>
    Module.Basis.ofVectorSpace k (internal k n d.val))).map (splitInternal k n).symm

theorem gradedBasis_internal (n : ℕ) (j : GI k n) :
    gradedBasis k n j ∈ internal k n j.1.val := by
  classical
  change (∑ d : Fin (3*n+1), (Pi.basis (fun d : Fin (3*n+1) =>
    Module.Basis.ofVectorSpace k (internal k n d.val)) j d).val) ∈ internal k n j.1.val
  rw [Pi.basis_apply]
  rw [Finset.sum_eq_single_of_mem j.1 (Finset.mem_univ _)]
  · simpa using (Module.Basis.ofVectorSpace k (internal k n j.1.val) j.2).property
  · intro j' _ hj'
    simp [Pi.single_eq_of_ne hj']

/-- True homological grading on the residue algebra, inherited from the
    homological degrees of the Taylor algebra. -/
def homPart {k : Type} [Field k] (d : ℕ) (h : H k) : Prop :=
  (d≠0 → h.scalar=0) ∧
  (∀ i, d≠letterDegree i → h.letters i=0) ∧
  (d≠2 → h.top=0)

def hProj (d : ℕ) (h : H k) : H k :=
  ⟨if d=0 then h.scalar else 0,
   fun i => if d=letterDegree i then h.letters i else 0,
   if d=2 then h.top else 0⟩

def wProj (w : ℕ) (h : H k) : H k :=
  ⟨if w=0 then h.scalar else 0,
   fun i => if w=1 then h.letters i else 0,
   if w=2 then h.top else 0⟩

theorem grade_projections_commute (d w : ℕ) (h : H k) :
    hProj k d (wProj k w h)=wProj k w (hProj k d h) := by
  ext i <;> simp only [hProj,wProj] <;> split <;> split <;> simp_all

theorem homPart_taylorDegree (d : ℕ) (h : H k) :
    homPart d h ↔ TaylorAlg.degree (x:= (0:k)) (y:=0) d (fromWeight h) := by
  constructor
  · rintro ⟨h0,h1,h2⟩
    refine ⟨h0,?_,?_,?_⟩
    · intro hn
      apply Prod.ext
      · exact h1 0 (by simpa [letterDegree] using hn)
      · apply Prod.ext
        · exact h1 1 (by simpa [letterDegree] using hn)
        · exact h1 2 (by simpa [letterDegree] using hn)
    · intro hn
      apply Prod.ext
      · exact h2 hn
      · apply Prod.ext
        · exact h1 3 (by simpa [letterDegree] using hn)
        · exact h1 4 (by simpa [letterDegree] using hn)
    · intro hn
      exact h1 5 (by simpa [letterDegree] using hn)
  · rintro ⟨h0,h1,h2,h3⟩
    refine ⟨h0,?_,fun hn => congrArg Prod.fst (h2 hn)⟩
    intro i hn
    fin_cases i
    · exact congrArg Prod.fst (h1 (by simpa [letterDegree] using hn))
    · exact congrArg (fun v : Three k => v.2.1) (h1 (by simpa [letterDegree] using hn))
    · exact congrArg (fun v : Three k => v.2.2) (h1 (by simpa [letterDegree] using hn))
    · exact congrArg (fun v : Three k => v.2.1) (h2 (by simpa [letterDegree] using hn))
    · exact congrArg (fun v : Three k => v.2.2) (h2 (by simpa [letterDegree] using hn))
    · exact h3 (by simpa [letterDegree] using hn)

theorem fromWeight_mul (a b : H k) :
    fromWeight (a*b)=totalProduct 0 0 (fromWeight a) (fromWeight b) := by
  rw [← to_from_weight a,← to_from_weight b,← weight_product,from_to_weight]
  simp only [from_to_weight]

theorem homPart_mul {m n : ℕ} {a b : H k} (ha : homPart m a) (hb : homPart n b) :
    homPart (m+n) (a*b) := by
  rw [homPart_taylorDegree] at ha hb ⊢
  have hh := TaylorAlg.degree_product ha hb
  rw [fromWeight_mul]
  exact hh

/-- Internal degree of each coefficient in the free resolution includes the
    homological degree of its H-factor, as required for a graded module. -/
def internalF (n d : ℕ) (v : F k n) : Prop :=
  (∀ w, wordDegree w≠d → v.1.val w=0) ∧
  (∀ i w, letterDegree i+wordDegree w≠d → (v.2.1 i).val w=0) ∧
  (∀ w, 2+wordDegree w≠d → v.2.2.val w=0)

theorem boundary_internal (n d : ℕ) (v : F k (n+1))
    (hv : internalF k (n+1) d v) : internalF k n d (boundary k n v) := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro i w h
    exact hv.1 (i::w) (by simpa using h)
  · intro w h
    change (v.2.1 0).val (1::w)-(v.2.1 1).val (0::w)=0
    rw [hv.2.1 0 (1::w) (by simp at h ⊢; omega),
        hv.2.1 1 (0::w) (by simp at h ⊢; omega),sub_zero]

/-- H action respects the internal degree when its two inputs are homogeneous. -/
theorem internal_action {n d e : ℕ} {h : H k} {v : F k n}
    (hh : homPart d h) (hv : internalF k n e v) : internalF k n (d+e) (h•v) := by
  obtain ⟨h0,h1,h2⟩ := hh
  obtain ⟨v0,v1,v2⟩ := hv
  refine ⟨?_,?_,?_⟩
  · intro w hw
    change h.scalar*v.1.val w=0
    by_cases hd : d=0
    · simp [v0 w (by omega)]
    · simp [h0 hd]
  · intro i w hw
    change h.scalar*(v.2.1 i).val w+h.letters i*v.1.val w=0
    have hA : h.scalar*(v.2.1 i).val w=0 := by
      by_cases hd : d=0
      · simp [v1 i w (by omega)]
      · simp [h0 hd]
    have hB : h.letters i*v.1.val w=0 := by
      by_cases hd : d=letterDegree i
      · simp [v0 w (by omega)]
      · simp [h1 i hd]
    rw [hA,hB,add_zero]
  · intro w hw
    change h.scalar*v.2.2.val w+h.top*v.1.val w+
      h.letters 0*(v.2.1 1).val w-h.letters 1*(v.2.1 0).val w=0
    have hA : h.scalar*v.2.2.val w=0 := by
      by_cases hd : d=0
      · simp [v2 w (by omega)]
      · simp [h0 hd]
    have hB : h.top*v.1.val w=0 := by
      by_cases hd : d=2
      · simp [v0 w (by omega)]
      · simp [h2 hd]
    have hC : h.letters 0*(v.2.1 1).val w=0 := by
      by_cases hd : d=letterDegree 0
      · have hh : letterDegree 1+wordDegree w≠e := by simp at hd ⊢; omega
        simp [v1 1 w hh]
      · simp [h1 0 hd]
    have hD : h.letters 1*(v.2.1 0).val w=0 := by
      by_cases hd : d=letterDegree 1
      · have hh : letterDegree 0+wordDegree w≠e := by simp at hd ⊢; omega
        simp [v1 0 w hh]
      · simp [h1 1 hd]
    rw [hA,hB,hC,hD]
    simp

/-- Module action respects the weight grading (the three coordinate shifts
    are n, n+1, and n+2). -/
theorem weight_action {n m w : ℕ} {h : H k} {v : F k n}
    (hh : H.homogeneous m h) (hv : weightPart k n w v) :
    weightPart k n (m+w) (h•v) := by
  obtain ⟨h0,h1,h2⟩ := hh
  obtain ⟨v0,v1,v2⟩ := hv
  refine ⟨?_,?_,?_⟩
  · intro hw
    by_cases hm : m=0
    · simp [Rep.smul_first,v0 (by omega)]
    · simp [Rep.smul_first,h0 hm]
  · intro hw
    funext i
    simp only [Rep.smul_middle,Pi.zero_apply]
    have a : h.scalar • v.2.1 i=0 := by
      by_cases hm : m=0
      · simp [v1 (by omega)]
      · simp [h0 hm]
    have b : h.letters i • v.1=0 := by
      by_cases hm : m=1
      · simp [v0 (by omega)]
      · simp [h1 hm]
    rw [a,b,add_zero]
  · intro hw
    simp only [Rep.smul_last]
    have a : h.scalar • v.2.2=0 := by
      by_cases hm : m=0
      · simp [v2 (by omega)]
      · simp [h0 hm]
    have b : h.top • v.1=0 := by
      by_cases hm : m=2
      · simp [v0 (by omega)]
      · simp [h2 hm]
    have c : h.letters 0 • v.2.1 1=0 := by
      by_cases hm : m=1
      · simp [v1 (by omega)]
      · simp [h1 hm]
    have e : h.letters 1 • v.2.1 0=0 := by
      by_cases hm : m=1
      · simp [v1 (by omega)]
      · simp [h1 hm]
    rw [a,b,c,e]
    simp

def gradedFreeBasis (n : ℕ) : Module.Basis (GI k n) (H k) (F k n) :=
  (Pi.basisFun (H k) _).map (Rep.coordEquiv (gradedBasis k n)).symm

theorem gradedFreeBasis_gen (n : ℕ) (j : GI k n) :
    gradedFreeBasis k n j=Rep.gen (gradedBasis k n j) := by
  classical
  let e := Rep.coordEquiv (gradedBasis k n)
  apply e.injective
  change e (e.symm ((Pi.basisFun (H k) _) j))=e (Rep.gen (gradedBasis k n j))
  rw [e.apply_symm_apply,Pi.basisFun_apply]
  funext i
  rw [Rep.gen_coords,Module.Basis.equivFun_self]
  by_cases h : i=j
  · subst i; ext l <;> simp [H.wt0]
  · ext l <;> simp [h,H.wt0,Ne.symm h]

theorem gradedFreeBasis_homogeneous (n : ℕ) (j : GI k n) :
    weightPart k n n (gradedFreeBasis k n j) ∧
      internalF k n j.1.val (gradedFreeBasis k n j) := by
  rw [gradedFreeBasis_gen]
  refine ⟨⟨fun hn => False.elim (hn rfl),fun _ => rfl,fun _ => rfl⟩,?_,?_,?_⟩
  · exact gradedBasis_internal k n j
  · intros; rfl
  · intros; rfl

/-- Genuine graded linear resolution: all homological degrees, exactness,
    and a basis homogeneous in both gradings. -/
theorem bigraded_linear_resolution :
    Function.Surjective (augmentation k) ∧
    Function.Exact (boundary k 0) (augmentation k) ∧
    (∀ n, Function.Exact (boundary k (n+1)) (boundary k n)) ∧
    (∀ n w v, weightPart k (n+1) w v → weightPart k n w (boundary k n v)) ∧
    (∀ n d v, internalF k (n+1) d v → internalF k n d (boundary k n v)) ∧
    (∀ n j, weightPart k n n (gradedFreeBasis k n j) ∧
      internalF k n j.1.val (gradedFreeBasis k n j)) :=
  ⟨augmentation_surjective k,augmentation_exact k,boundary_exact k,
    boundary_preserves_weight k,boundary_internal k,gradedFreeBasis_homogeneous k⟩

end P032Taylor.FibreKoszul
