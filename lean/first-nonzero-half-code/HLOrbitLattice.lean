import HLOrbitFiber
import HLOrbitRound
import Mathlib.Algebra.BigOperators.Fin

/- Candidate, not checked. No limit or nonexistence claim. -/
open scoped BigOperators
namespace HLHalf.Lattice
open HLHalf.Fiber HLHalf.Round

def fromList (xs : List α) (h : xs.length = n) : Fin n → α :=
  fun i => xs[i.val]'(by rw [h]; exact i.isLt)

theorem ofFn_fromList (xs : List α) (h : xs.length = n) :
    List.ofFn (fromList xs h) = xs := by
  subst n
  exact List.ofFn_getElem

theorem fromList_ofFn (x : Fin n → α) :
    fromList (List.ofFn x) List.length_ofFn = x := by
  funext i
  simp [fromList]

theorem ofFn_injective : Function.Injective (fun x : Fin n → α => List.ofFn x) := by
  intro x y h
  funext i
  have e := congrArg (fun l : List α => l[i.val]?) h
  simpa [List.getElem?_ofFn,i.isLt] using e

def intReal (x : Fin n → Int) : Vec n := fun i => (x i : ℝ)
def natReal (x : Fin n → Nat) : Vec n := fun i => (x i : ℝ)

theorem ab_cast_sub (a b : Int) :
    (HLHalf.ab (a-b) : ℝ) = |(a:ℝ)-(b:ℝ)| := by
  by_cases h : b ≤ a
  · have hi : 0 ≤ a-b := by omega
    have hr : (b:ℝ) ≤ (a:ℝ) := by exact_mod_cast h
    rw [HLHalf.ab, max_eq_left (show -(a-b) ≤ a-b by omega),
      Int.cast_sub, abs_of_nonneg (sub_nonneg.mpr hr)]
  · have hi : a-b ≤ 0 := by omega
    have hr : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast (show a ≤ b by omega)
    rw [HLHalf.ab, max_eq_right (show a-b ≤ -(a-b) by omega),
      Int.cast_neg, Int.cast_sub, abs_of_nonpos (sub_nonpos.mpr hr)]

theorem intL1_ofFn (x y : Fin n → Int) :
    (intL1 (List.ofFn x) (List.ofFn y) : ℝ) = l1 (intReal x) (intReal y) := by
  induction n with
  | zero => simp [intL1,l1]
  | succ n ih =>
    rw [List.ofFn_succ (f:=x), List.ofFn_succ (f:=y)]
    change ((HLHalf.ab (x 0-y 0) +
      intL1 (List.ofFn fun i : Fin n => x i.succ)
            (List.ofFn fun i : Fin n => y i.succ) : Int) : ℝ) =
      l1 (intReal x) (intReal y)
    rw [Int.cast_add,ab_cast_sub,ih]
    unfold l1
    rw [Fin.sum_univ_succ]
    rfl

theorem intReal_neg (x : Fin n → Int) :
    intReal (-x) = -intReal x := by
  funext i
  exact Int.cast_neg (x i)

theorem signDist_ofFn (x y : Fin n → Int) :
    (signDist (List.ofFn x) (List.ofFn y) : ℝ) =
      signedL1 (intReal x) (intReal y) := by
  have hm : (List.ofFn y).map Neg.neg = List.ofFn (-y) := by
    rw [List.map_ofFn]
    rfl
  unfold signDist signedL1
  rw [hm]
  by_cases h : intL1 (List.ofFn x) (List.ofFn y) ≤
      intL1 (List.ofFn x) (List.ofFn (-y))
  · have hr : (intL1 (List.ofFn x) (List.ofFn y) : ℝ) ≤
        (intL1 (List.ofFn x) (List.ofFn (-y)) : ℝ) := by exact_mod_cast h
    rw [intL1_ofFn,intL1_ofFn,intReal_neg] at hr
    rw [min_eq_left h,min_eq_left hr,intL1_ofFn]
  · have h' := le_of_not_ge h
    have hr : (intL1 (List.ofFn x) (List.ofFn (-y)) : ℝ) ≤
        (intL1 (List.ofFn x) (List.ofFn y) : ℝ) := by exact_mod_cast h'
    rw [intL1_ofFn,intL1_ofFn,intReal_neg] at hr
    rw [min_eq_right h',min_eq_right hr,intL1_ofFn,intReal_neg]

theorem natL1_ofFn (x y : Fin n → Nat) :
    (natL1 (List.ofFn x) (List.ofFn y) : ℝ) = l1 (natReal x) (natReal y) := by
  unfold natL1
  rw [List.map_ofFn,List.map_ofFn,intL1_ofFn]
  congr 1 <;> funext i <;> simp [intReal,natReal,Function.comp_def]

theorem zeroRows_real (x y : Fin n → Int) :
    (HLHalf.quotDist (zeroRows (List.ofFn x)) (zeroRows (List.ofFn y)) : ℝ) =
      2 * signedL1 (intReal x) (intReal y) := by
  rw [zeroRows_quotDist,Int.cast_mul,signDist_ofFn]
  norm_num

theorem zeroCodes_real (x y : Fin n → Nat) :
    (HLHalf.natOutDist (zeroCodes (List.ofFn x)) (zeroCodes (List.ofFn y)) : ℝ) =
      l1 (natReal x) (natReal y) := by
  rw [zeroCodes_dist,natL1_ofFn]

def vectorCode (c : Coding n) (x : Fin n → Int) : Fin n → Nat :=
  fromList (restrict c (List.ofFn x)) (restrict_length c _ List.length_ofFn)

theorem vectorCode_list (c : Coding n) (x : Fin n → Int) :
    List.ofFn (vectorCode c x) = restrict c (List.ofFn x) :=
  ofFn_fromList _ _

theorem vectorCode_onto (c : Coding n) : Function.Surjective (vectorCode c) := by
  intro y
  obtain ⟨xs,hx,he⟩ := restrict_onto c (List.ofFn y) List.length_ofFn
  refine ⟨fromList xs hx,ofFn_injective ?_⟩
  change List.ofFn (vectorCode c (fromList xs hx)) = List.ofFn y
  rw [vectorCode_list,ofFn_fromList,he]

theorem vectorCode_orbit (c : Coding n) (x y : Fin n → Int) :
    vectorCode c x = vectorCode c y ↔ x = y ∨ x = -y := by
  have hm : (List.ofFn y).map Neg.neg = List.ofFn (-y) := by rw [List.map_ofFn];rfl
  constructor
  · intro h
    have he := congrArg List.ofFn h
    rw [vectorCode_list,vectorCode_list] at he
    rcases (restrict_orbit c _ _ List.length_ofFn List.length_ofFn).mp he with e|e
    · exact Or.inl (ofFn_injective e)
    · rw [hm] at e
      exact Or.inr (ofFn_injective e)
  · intro h
    apply ofFn_injective
    change List.ofFn (vectorCode c x) = List.ofFn (vectorCode c y)
    rw [vectorCode_list,vectorCode_list]
    apply (restrict_orbit c _ _ List.length_ofFn List.length_ofFn).mpr
    rw [hm]
    rcases h with e|e
    · exact Or.inl (congrArg List.ofFn e)
    · exact Or.inr (congrArg List.ofFn e)

theorem vectorCode_forward (c : Coding n) (C : Int)
    (h : ∀ xs ys, xs.length=n → ys.length=n →
      HLHalf.natOutDist (c.f xs) (c.f ys) ≤ C * HLHalf.quotDist xs ys)
    (x y : Fin n → Int) :
    l1 (natReal (vectorCode c x)) (natReal (vectorCode c y)) ≤
      (C:ℝ) * (2 * signedL1 (intReal x) (intReal y)) := by
  have hi := restrict_forward c C h (List.ofFn x) (List.ofFn y)
    List.length_ofFn List.length_ofFn
  rw [← vectorCode_list c x, ← vectorCode_list c y] at hi
  have hr : (natL1 (List.ofFn (vectorCode c x)) (List.ofFn (vectorCode c y)) : ℝ) ≤
      (C:ℝ) * (2 * (signDist (List.ofFn x) (List.ofFn y) : ℝ)) := by exact_mod_cast hi
  rwa [natL1_ofFn, signDist_ofFn] at hr

theorem vectorCode_reverse (c : Coding n) (C : Int)
    (h : ∀ xs ys, xs.length=n → ys.length=n →
      HLHalf.quotDist xs ys ≤ C * HLHalf.natOutDist (c.f xs) (c.f ys))
    (x y : Fin n → Int) :
    2 * signedL1 (intReal x) (intReal y) ≤
      (C:ℝ) * l1 (natReal (vectorCode c x)) (natReal (vectorCode c y)) := by
  have hi := restrict_reverse c C h (List.ofFn x) (List.ofFn y)
    List.length_ofFn List.length_ofFn
  rw [← vectorCode_list c x, ← vectorCode_list c y] at hi
  have hr : 2 * (signDist (List.ofFn x) (List.ofFn y) : ℝ) ≤
      (C:ℝ) * (natL1 (List.ofFn (vectorCode c x)) (List.ofFn (vectorCode c y)) : ℝ) := by
    exact_mod_cast hi
  rwa [signDist_ofFn,natL1_ofFn] at hr
#print axioms vectorCode_onto
#print axioms vectorCode_orbit
#print axioms zeroRows_real
#print axioms zeroCodes_real
#print axioms vectorCode_forward
#print axioms vectorCode_reverse
end HLHalf.Lattice

