/- OPL295 final thin cardinal consumer of the actual Stage5 injection.
   No enumeration of permutations or new counting algorithm. -/
import OPL295InversionStrip
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

open scoped List
namespace OPL295

theorem invWord_length {n k : Nat} (w : InvWord n k) :
    w.val.length=n := by
  simpa using w.property.1.length_eq

/-- The finite literal subtype embeds into finite coordinate vectors.
    Each value lies in the original rank range; no fallback default. -/
def invWordCoordinates {n k : Nat} (w : InvWord n k) (i : Fin n) : Fin n := by
  have hi : i.val < w.val.length := by
    rw [invWord_length w]
    exact i.isLt
  refine ⟨w.val[i.val]'hi,?_⟩
  have hm : w.val[i.val]'hi ∈ w.val := List.getElem_mem hi
  exact List.mem_range.mp (w.property.1.mem_iff.mp hm)

theorem invWordCoordinates_injective (n k : Nat) :
    Function.Injective (@invWordCoordinates n k) := by
  intro x y h
  apply Subtype.ext
  apply List.ext_getElem
  · exact (invWord_length x).trans (invWord_length y).symm
  · intro i hx hy
    have hi : i<n := by rwa [invWord_length x] at hx
    have he := congrArg Fin.val (congrFun h (⟨i,hi⟩ : Fin n))
    exact he

theorem invWord_finite (n k : Nat) : Finite (InvWord n k) :=
  Finite.of_injective (@invWordCoordinates n k) (invWordCoordinates_injective n k)

/-- The actual integer count of literal fixed-inversion avoiding words,
    not a cardinal junk value: finiteness is separately proven. -/
noncomputable def avoidingCount (n k : Nat) : Nat := Nat.card (InvWord n k)

theorem fixed_inversion_strip_card_le (n k m : Nat)
    (hk : k ≤ tri n) (hm : 2 ≤ m) (hlo : m-1 ≤ n) (hhi : n ≤ tri m)
    (hbudget : m*(tri n-k+1) ≤ n+1) :
    avoidingCount n k ≤ avoidingCount (n+1) k := by
  letI : Finite (InvWord n k) := invWord_finite n k
  letI : Finite (InvWord (n+1) k) := invWord_finite (n+1) k
  obtain ⟨f,_,hf⟩ := fixed_inversion_strip_injection n k m hk hm hlo hhi hbudget
  exact Nat.card_le_card_of_injective f hf

/-- Independent exact empty permutation control, including true finiteness. -/
def zeroInvWord : InvWord 0 0 := by
  refine ⟨[],List.Perm.refl [],?_,rfl⟩
  intro a b c d _ _ _ hs
  have h := hs.length_le
  simp at h

def zeroInvWordEquiv : InvWord 0 0 ≃ Fin 1 where
  toFun _ := 0
  invFun _ := zeroInvWord
  left_inv := by
    intro w
    apply Subtype.ext
    change ([] : List Nat)=w.val
    have he := List.length_eq_zero_iff.mp (invWord_length w)
    exact he.symm
  right_inv := by
    intro i
    apply Fin.ext
    have hi := i.isLt
    change 0=i.val
    omega

theorem avoidingCount_zero : avoidingCount 0 0 = 1 := by
  unfold avoidingCount
  rw [Nat.card_congr zeroInvWordEquiv]
  simp

end OPL295
