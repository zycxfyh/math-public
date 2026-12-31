/- STATIC, uncompiled. Exact finite temporal words in an infinite CA.
   The input coordinates outside the N real pivots are fixed arbitrarily. -/
import OPL180Extreme
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Order.Fin.Basic
namespace OPL180

def pivot {n : Nat} (i r : Int) (start : Nat) (j : Fin n) : Int :=
  boundary i r (start+j.val)

theorem pivot_strict (i r : Int) (start n : Nat) (hr : 0 < r) :
    StrictMono (pivot (n:=n) i r start) := by
  intro a b hab
  have hc : ((start+a.val : Nat) : Int) < ((start+b.val : Nat) : Int) := by
    have hab' : a.val < b.val := hab
    omega
  have hm := mul_lt_mul_of_pos_right hc hr
  unfold pivot boundary
  omega

/-- Fill actual pivot positions by the prescribed bits, and leave every
    other initial coordinate equal to an arbitrary base configuration. -/
noncomputable def fill {n : Nat} (base : Config) (P : Fin n → Int)
    (bits : Fin n → Bool) (z : Int) : Bool := by
  classical
  exact if h : ∃ j, P j = z then bits (Classical.choose h) else base z

theorem fill_at {n : Nat} (base : Config) (P : Fin n → Int)
    (bits : Fin n → Bool) (hP : Function.Injective P) (j : Fin n) :
    fill base P bits (P j) = bits j := by
  classical
  have h : ∃ k, P k = P j := ⟨j,rfl⟩
  have hj : Classical.choose h = j := hP (Classical.choose_spec h)
  simp only [fill,dif_pos h,hj]

theorem fill_outside {n : Nat} (base : Config) (P : Fin n → Int)
    (bits : Fin n → Bool) (z : Int) (h : ¬ ∃ j, P j = z) :
    fill base P bits z = base z := by
  classical
  simp [fill,h]

theorem fill_agree_below {n : Nat} (base : Config) (P : Fin n → Int)
    (u v : Fin n → Bool) (hP : StrictMono P) (j : Fin n)
    (hsame : ∀ k < j, u k = v k) :
    ∀ z < P j, fill base P u z = fill base P v z := by
  classical
  intro z hz
  by_cases he : ∃ k, P k = z
  · have hval : P (Classical.choose he) = z := Classical.choose_spec he
    have hk : Classical.choose he < j := by
      by_contra hh
      have hle : j ≤ Classical.choose he := le_of_not_gt hh
      have hp := hP.monotone hle
      omega
    simp only [fill,dif_pos he]
    exact hsame _ hk
  · simp [fill,he]

noncomputable def temporalTrace {w n : Nat} (f : LocalRule w)
    (i r : Int) (start : Nat) (base : Config)
    (bits : Fin n → Bool) : Fin n → Bool :=
  fun j => run f r (start+j.val) (fill base (pivot i r start) bits) i

/-- First differing pivot gives a first differing time output.
    This is injective with an arbitrary fixed infinite complement. -/
theorem temporal_trace_injective {w n : Nat} (f : LocalRule w)
    (hf : RightPermutive f) (i r : Int) (start : Nat)
    (base : Config) (hr : 0 < r) :
    Function.Injective (temporalTrace (n:=n) f i r start base) := by
  classical
  intro u v htrace
  by_contra hne
  have hd : ∃ j : Fin n, u j ≠ v j := by
    by_contra hn
    apply hne
    funext j
    by_contra hj
    exact hn ⟨j,hj⟩
  let bad (q : Nat) : Prop := ∃ j : Fin n, j.val=q ∧ u j≠v j
  have hex : ∃ q, bad q := by
    obtain ⟨j,hj⟩ := hd
    exact ⟨j.val,j,rfl,hj⟩
  have hs : bad (Nat.find hex) := Nat.find_spec hex
  obtain ⟨j,hj,hneq⟩ := hs
  have hbefore : ∀ k < j, u k = v k := by
    intro k hk
    by_contra hbad
    have hlt : k.val < Nat.find hex := by
      have hk' : k.val < j.val := hk
      omega
    exact (Nat.find_min hex hlt) ⟨k,rfl,hbad⟩
  let P : Fin n → Int := pivot i r start
  have hp : StrictMono P := pivot_strict i r start n hr
  have hbelow : ∀ z < boundary i r (start+j.val),
      fill base P u z = fill base P v z :=
    fill_agree_below base P u v hp j hbefore
  have hlast : fill base P u (boundary i r (start+j.val)) ≠
      fill base P v (boundary i r (start+j.val)) := by
    change fill base P u (P j) ≠ fill base P v (P j)
    rw [fill_at base P u hp.injective,fill_at base P v hp.injective]
    exact hneq
  have hc := run_extreme f hf r (start+j.val) (fill base P u)
    (fill base P v) i hbelow hlast
  exact hc (congrFun htrace j)

/-- Both domain and codomain are the very same finite function type.
    No counting heuristic, finite-ring assumption, or independent words assumed. -/
theorem temporal_trace_bijective {w n : Nat} (f : LocalRule w)
    (hf : RightPermutive f) (i r : Int) (start : Nat)
    (base : Config) (hr : 0 < r) :
    Function.Bijective (temporalTrace (n:=n) f i r start base) :=
  (Finite.injective_iff_bijective).mp
    (temporal_trace_injective (n:=n) f hf i r start base hr)

theorem temporal_trace_unique {w n : Nat} (f : LocalRule w)
    (hf : RightPermutive f) (i r : Int) (start : Nat)
    (base : Config) (hr : 0 < r) (target : Fin n → Bool) :
    ∃! bits : Fin n → Bool, temporalTrace f i r start base bits = target := by
  have hb := temporal_trace_bijective (n:=n) f hf i r start base hr
  obtain ⟨bits,hb'⟩ := hb.2 target
  exact ⟨bits,hb',fun v hv => hb.1 (hv.trans hb'.symm)⟩

/-- Concrete calibration: the right-copy rule returns exactly the pivot bits. -/
theorem temporal_trace_rightCopy {n : Nat} (w : Nat) (i r : Int)
    (start : Nat) (base : Config) (hr : 0 < r) (bits : Fin n → Bool) :
    temporalTrace (rightCopy w) i r start base bits = bits := by
  funext j
  unfold temporalTrace
  rw [run_rightCopy]
  exact fill_at base (pivot i r start) bits
    (pivot_strict i r start n hr).injective j

end OPL180
