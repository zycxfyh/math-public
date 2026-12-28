/- P028 / arXiv:2612.40528v1 Problem 9.2, source candidate NOT compiled.
   Use genuine Mathlib Subring of eventual constants, not an abstract
   localization axiom or a model of finite truncations. -/
import Mathlib.Tactic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
namespace IMM28
noncomputable section
variable (k : Type) [Field k]

def EventuallyConstant (f : ℕ → k) : Prop :=
  ∃ a : k, ∃ N : ℕ, ∀ n ≥ N, f n=a

def eventualRing : Subring (ℕ → k) where
  carrier := {f | EventuallyConstant k f}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := by
    rintro f g ⟨a,N,hN⟩ ⟨b,M,hM⟩
    exact ⟨a+b,max N M,fun n hn => by
      change f n+g n=a+b
      rw [hN n (le_trans (le_max_left _ _) hn),hM n (le_trans (le_max_right _ _) hn)]⟩
  mul_mem' := by
    rintro f g ⟨a,N,hN⟩ ⟨b,M,hM⟩
    exact ⟨a*b,max N M,fun n hn => by
      change f n*g n=a*b
      rw [hN n (le_trans (le_max_left _ _) hn),hM n (le_trans (le_max_right _ _) hn)]⟩
  neg_mem' := by
    rintro f ⟨a,N,hN⟩
    exact ⟨-a,N,fun n hn => by change -(f n) = -a; rw [hN n hn]⟩

abbrev R := eventualRing k

def coord (r : R k) (n : ℕ) : k := r.val n

@[simp] theorem at_zero (n : ℕ) : coord k (0:R k) n=0 := rfl
@[simp] theorem at_one (n : ℕ) : coord k (1:R k) n=1 := rfl
@[simp] theorem at_add (r s : R k) (n : ℕ) : coord k (r+s) n=coord k r n+coord k s n := rfl
@[simp] theorem at_mul (r s : R k) (n : ℕ) : coord k (r*s) n=coord k r n*coord k s n := rfl
@[simp] theorem at_neg (r : R k) (n : ℕ) : coord k (-r) n= -coord k r n := rfl
@[simp] theorem at_sub (r s : R k) (n : ℕ) : coord k (r-s) n=coord k r n-coord k s n := rfl

theorem R_ext {r s : R k} (h : ∀ n, coord k r n=coord k s n) : r=s :=
  Subtype.ext (funext h)

def constant (a : k) : R k := ⟨fun _ => a,⟨a,0,fun _ _ => rfl⟩⟩

@[simp] theorem at_constant (a : k) (n : ℕ) : coord k (constant k a) n=a := rfl

def tail (r : R k) : k := Classical.choose r.property

theorem tail_spec (r : R k) : ∃ N : ℕ, ∀ n≥N, coord k r n=tail k r :=
  Classical.choose_spec r.property

theorem unique_tail (r : R k) (a : k) (N : ℕ) (h : ∀ n≥N, coord k r n=a) :
    tail k r=a := by
  obtain ⟨M,hM⟩ := tail_spec k r
  exact (hM (max N M) (le_max_right _ _)).symm.trans (h (max N M) (le_max_left _ _))

@[simp] theorem tail_constant (a : k) : tail k (constant k a)=a :=
  unique_tail k _ a 0 (fun _ _=>rfl)

def tailHom : R k →+* k where
  toFun := tail k
  map_zero' := unique_tail k _ 0 0 (fun _ _=>rfl)
  map_one' := unique_tail k _ 1 0 (fun _ _=>rfl)
  map_add' := by
    intro r s
    obtain ⟨N,hN⟩ := tail_spec k r
    obtain ⟨M,hM⟩ := tail_spec k s
    apply unique_tail k _ _ (max N M)
    intro n hn
    rw [at_add,hN n (le_trans (le_max_left _ _) hn),hM n (le_trans (le_max_right _ _) hn)]
  map_mul' := by
    intro r s
    obtain ⟨N,hN⟩ := tail_spec k r
    obtain ⟨M,hM⟩ := tail_spec k s
    apply unique_tail k _ _ (max N M)
    intro n hn
    rw [at_mul,hN n (le_trans (le_max_left _ _) hn),hM n (le_trans (le_max_right _ _) hn)]

@[simp] theorem tail_zero : tail k (0:R k)=0 := (tailHom k).map_zero
@[simp] theorem tail_one : tail k (1:R k)=1 := (tailHom k).map_one
@[simp] theorem tail_add (r s : R k) : tail k (r+s)=tail k r+tail k s := (tailHom k).map_add _ _
@[simp] theorem tail_mul (r s : R k) : tail k (r*s)=tail k r*tail k s := (tailHom k).map_mul _ _
@[simp] theorem tail_sub (r s : R k) : tail k (r-s)=tail k r-tail k s := (tailHom k).map_sub _ _

/-- Actual delta and cofinite mask idempotents, both members of the actual ring. -/
def delta (j : ℕ) : R k :=
  ⟨fun n => if n=j then 1 else 0,⟨0,j+1,fun n hn => if_neg (by omega)⟩⟩

def mask (N : ℕ) : R k :=
  ⟨fun n => if N≤n then 1 else 0,⟨1,N,fun n hn=>if_pos hn⟩⟩

@[simp] theorem delta_at (j n : ℕ) : coord k (delta k j) n=if n=j then 1 else 0 := rfl
@[simp] theorem mask_at (N n : ℕ) : coord k (mask k N) n=if N≤n then 1 else 0 := rfl
@[simp] theorem tail_delta (j : ℕ) : tail k (delta k j)=0 :=
  unique_tail k _ _ (j+1) (fun n hn=>by simp [delta_at,show n≠j by omega])
@[simp] theorem tail_mask (N : ℕ) : tail k (mask k N)=1 :=
  unique_tail k _ _ N (fun n hn=>by simp [mask_at,hn])

/-- Every fixed residue-class occurs cofinally; equality along one such
    class therefore determines equality of eventual values. -/
theorem tail_eq_of_residue (r s : R k) (j : ℕ) (hj:j<3)
    (h : ∀ n, n%3=j → coord k r n=coord k s n) : tail k r=tail k s := by
  obtain ⟨N,hN⟩ := tail_spec k r
  obtain ⟨M,hM⟩ := tail_spec k s
  let n := 3*(N+M)+j
  have hn : n%3=j := by dsimp [n]; omega
  exact (hN n (by dsimp [n]; omega)).symm.trans
    ((h n hn).trans (hM n (by dsimp [n]; omega)))

/-- Use exactly the multiplicative set of eventual value 1.
    Over F₂ this is exactly the complement of the maximal finite-support ideal. -/
def denom : Submonoid (R k) where
  carrier := {r | tail k r=1}
  one_mem' := tail_one k
  mul_mem' := by intro r s hr hs; change tail k (r*s)=1; rw [tail_mul,hr,hs,mul_one]

def maskDenom (N : ℕ) : denom k := ⟨mask k N,tail_mask k N⟩

theorem eq_tail_mask (r s : R k) (h : tail k r=tail k s) :
    ∃ N, mask k N*r=mask k N*s := by
  obtain ⟨N,hN⟩ := tail_spec k r
  obtain ⟨M,hM⟩ := tail_spec k s
  refine ⟨max N M,R_ext k ?_⟩
  intro n
  by_cases hn : max N M≤n
  · simp [hn,hN n (le_trans (le_max_left _ _) hn),
      hM n (le_trans (le_max_right _ _) hn),h]
  · simp [hn]

/-- k, with the actual tail map, satisfies Mathlib's native localization
    characteristic predicate. No formal symbol for a localization without
    proving its universal conditions. -/
instance tailAlgebra : Algebra (R k) k := (tailHom k).toAlgebra

theorem localized_ring : IsLocalization (denom k) k := by
  apply (isLocalization_iff (denom k) k).mpr
  refine ⟨?_,?_,?_⟩
  · intro s
    change IsUnit (tail k s.val)
    rw [s.property]
    exact isUnit_one
  · intro a
    refine ⟨(constant k a,1),?_⟩
    change a*tail k (1:R k)=tail k (constant k a)
    simp
  · intro r s h
    change tail k r=tail k s at h
    obtain ⟨N,hN⟩ := eq_tail_mask k r s h
    exact ⟨maskDenom k N,hN⟩

end
end IMM28
