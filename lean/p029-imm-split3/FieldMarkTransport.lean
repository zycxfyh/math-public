/- Coefficient transport acts on both sides and on every radical label.
    Within either field the equivalence relation still fixes each label. -/
import SplitThreeThreeTwoClassification
set_option autoImplicit false
namespace P029.FieldTransport
open P029.SplitRing P029.NativeCriterion P029.FixedRingIso P029.ThreeTwoClassification
variable {k l : Type*} [Field k] [Field l] {u : ℕ}
variable (e : k ≃+* l)

def vec {n : ℕ} (x : Fin n → k) : Fin n → l := fun i => e (x i)

@[simp] theorem vec_back {n : ℕ} (x : Fin n → k) : vec e.symm (vec e x) = x := by
  ext i; simp [vec]
@[simp] theorem vec_go {n : ℕ} (x : Fin n → l) : vec e (vec e.symm x) = x := by
  ext i; simp [vec]
@[simp] theorem vec_zero {n : ℕ} : vec e (0 : Fin n → k) = 0 := by
  ext i; simp [vec]

def mark (m : Mark k u) : Mark l u where
  toFun h := (m (vec e.symm h)).map e
  map_add' a b := by
    have hh : vec e.symm (a+b) = vec e.symm a + vec e.symm b := by ext; simp [vec]
    rw [hh,map_add]
    ext; simp
  map_smul' r a := by
    have hh : vec e.symm (r • a) = e.symm r • vec e.symm a := by
      ext; simp [vec,Pi.smul_apply,smul_eq_mul]
    rw [hh,map_smul]
    ext; simp [Matrix.smul_apply,smul_eq_mul]

theorem evalMark (m : Mark k u) (h : H k) (x : U k u) :
    (mark e m (vec e h)).mulVec (vec e x) = vec e ((m h).mulVec x) := by
  change ((m (vec e.symm (vec e h))).map e).mulVec (vec e x) = _
  rw [vec_back]
  exact funext fun i => (RingHom.map_mulVec e.toRingHom (m h) x i).symm

theorem mark_back (m : Mark k u) : mark e.symm (mark e m) = m := by
  ext h i j
  simp [mark]

def lift (m : GoodMarks k u) : GoodMarks l u := by
  refine ⟨mark e m.val,?_,?_,?_⟩
  · intro a b hab
    have v : vec e.symm a = vec e.symm b := by
      apply m.property.1
      ext i j
      exact e.injective (congrFun (congrFun hab i) j)
    simpa only [vec_go] using congrArg (vec e) v
  · intro w hw
    have hn : vec e.symm w ≠ 0 := by
      intro hw'
      exact hw (by simpa only [vec_go,vec_zero] using congrArg (vec e) hw')
    obtain ⟨A,⟨h,rfl⟩,⟨x,hx⟩,hall⟩ := m.property.2.1 _ hn
    refine ⟨_,⟨vec e h,rfl⟩,⟨vec e x,?_⟩,?_⟩
    · rw [evalMark,hx,vec_go]
    · intro y
      obtain ⟨a,ha⟩ := hall (vec e.symm y)
      refine ⟨e a,?_⟩
      have hy := evalMark e m.val h (vec e.symm y)
      rw [vec_go,ha] at hy
      rw [hy]
      ext i; simp [vec,Pi.smul_apply,smul_eq_mul]
  · intro y hy
    have hz : vec e.symm y = 0 := by
      apply m.property.2.2
      rintro A ⟨h,rfl⟩
      have he := evalMark e m.val h (vec e.symm y)
      rw [vec_go,hy _ ⟨_,rfl⟩] at he
      simpa only [vec_back,vec_zero] using congrArg (vec e.symm) he.symm
    simpa only [vec_go,vec_zero] using congrArg (vec e) hz

theorem unit_map {n : ℕ} {P : Matrix (Fin n) (Fin n) k} (hp : IsUnit P) :
    IsUnit (P.map e) := hp.map (e.toRingHom.mapMatrix)

theorem fixed {m n : GoodMarks k u} (hn : FixedIso m.val n.val) :
    FixedIso (lift e m).val (lift e n).val := by
  obtain ⟨P,Q,hP,hQ,h⟩ := (fixed_module_iso_iff_marked_equiv _ _
    m.property.2.1 n.property.2.1).mp hn
  apply (fixed_module_iso_iff_marked_equiv _ _
    (lift e m).property.2.1 (lift e n).property.2.1).mpr
  refine ⟨P.map e,Q.map e,unit_map e hP,unit_map e hQ,?_⟩
  intro a
  change Q.map e * (m.val (vec e.symm a)).map e = (n.val (vec e.symm a)).map e * P.map e
  ext i j
  exact (RingHom.map_matrix_mul Q (m.val (vec e.symm a)) i j e.toRingHom).symm.trans
    ((congrArg (fun M : Rect k u => e (M i j)) (h _)).trans
      (RingHom.map_matrix_mul (n.val (vec e.symm a)) P i j e.toRingHom))

def classes (u : ℕ) : GoodClasses k u ≃ GoodClasses l u where
  toFun := Quotient.map (lift e) (fun _ _ h => fixed e h)
  invFun := Quotient.map (lift e.symm) (fun _ _ h => fixed e.symm h)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with | _ a =>
      exact congrArg (Quotient.mk (goodSetoid k u)) (show lift e.symm (lift e a) = a from
        Subtype.ext (mark_back e a.val))
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with | _ a =>
      exact congrArg (Quotient.mk (goodSetoid l u)) (show lift e (lift e.symm a) = a from
        Subtype.ext (mark_back e.symm a.val))

theorem binaryCount [Fintype k] (h : Fintype.card k = 2) : Nat.card (GoodClasses k 3) = 35 := by
  rw [← Nat.card_congr (classes (ZMod.ringEquivOfPrime k Nat.prime_two h) 3)]
  exact binary_three_two_class_count

#print axioms classes
#print axioms binaryCount
end P029.FieldTransport
