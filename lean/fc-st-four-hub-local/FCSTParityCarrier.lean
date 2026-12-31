import FCSTParityFlip
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fintype.Option

/-! Native fixed-length list vectors, with a faithful decoding into the
already verified labelled incidence and its nonclosing rotation. -/
namespace FCSTParity

universe u v
variable {S : Type u} {T : Type v} {n : Nat}

abbrev CarrierState (S : Type u) (T : Type v) (n : Nat) :=
  List.Vector (Option T × S) n
abbrev CarrierIncidence (S : Type u) (T : Type v) (n : Nat) :=
  Σ _ : CarrierState S T n, Move S T

def decodeIncidence (i : CarrierIncidence S T n) : Incidence S T :=
  (i.1.toList,i.2)

theorem decode_incidence_length (i : CarrierIncidence S T n) :
    (decodeIncidence i).1.length = n := i.1.2

theorem decode_incidence_injective :
    Function.Injective (@decodeIncidence S T n) := by
  intro i j h
  rcases i with ⟨p,m⟩
  rcases j with ⟨q,k⟩
  change (p.toList,m) = (q.toList,k) at h
  have hp : p = q := List.Vector.toList_injective (Prod.mk.inj h).1
  have hm : m = k := (Prod.mk.inj h).2
  cases hp
  cases hm
  rfl

variable [DecidableEq S]

/-- The list-level transition is lifted without inventing new states.
Length preservation makes the dependent branch succeed on every
nonclosing incidence. -/
def finiteRotate (x : S) (i : CarrierIncidence S T n) : CarrierIncidence S T n :=
  let j := rotateIncidence x (decodeIncidence i)
  if h : j.1.length = n then ⟨⟨j.1,h⟩,j.2⟩ else i

theorem finite_rotate_decode (x : S) (i : CarrierIncidence S T n)
    (h : (rotateIncidence x (decodeIncidence i)).1.length = n) :
    decodeIncidence (finiteRotate x i) = rotateIncidence x (decodeIncidence i) := by
  unfold finiteRotate
  rw [dif_pos h] <;> rfl

variable [Fintype S] [Fintype T] [DecidableEq T]
variable (D : S → S → Prop) (A : T → S → Prop)
variable [DecidableRel D] [∀ t w, Decidable (A t w)]

theorem finite_rotate_nonclosing (x y : S) (i : CarrierIncidence S T n)
    (hD : ∀ a b, D a b → D b a) (hloop : ∀ a, ¬ D a a)
    (hi : Nonclosing D A x y (decodeIncidence i)) :
    Nonclosing D A x y (decodeIncidence (finiteRotate x i)) ∧
      finiteRotate x (finiteRotate x i) = i ∧ finiteRotate x i ≠ i := by
  have h := rotate_nonclosing D A x y (decodeIncidence i) hD hloop hi
  have hl : (rotateIncidence x (decodeIncidence i)).1.length = n :=
    h.2.2.2.trans (decode_incidence_length i)
  have hd := finite_rotate_decode x i hl
  refine ⟨?_,?_,?_⟩
  · rw [hd]
    exact h.1
  · apply decode_incidence_injective
    have hl2 : (rotateIncidence x (decodeIncidence (finiteRotate x i))).1.length = n := by
      rw [hd,h.2.1,decode_incidence_length]
    rw [finite_rotate_decode x _ hl2,hd,h.2.1]
  · intro he
    exact h.2.2.1 (hd.symm.trans (congrArg decodeIncidence he))

end FCSTParity
