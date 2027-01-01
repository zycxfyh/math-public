/- OPL295 Stage5: literal fixed-inversion interpretation of the
   proved finite strip injection, with a common computable decoder. -/
import OPL295StripChoice

open scoped List
namespace OPL295

def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => decide (y < x))).length + inversions xs

theorem incident_counts (x : Nat) (l : List Nat) (hx : x ∉ l) :
    (l.filter (fun y => decide (y < x))).length +
      (l.filter (fun y => decide (x < y))).length = l.length := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have hne : x ≠ y := fun h => hx (by simp [h])
    have ht : x ∉ ys := fun h => hx (by simp [h])
    have hi := ih ht
    by_cases h : x < y
    · have h' : ¬ y < x := by omega
      simp [h,h'] <;> omega
    · have h' : y < x := by omega
      simp [h,h'] <;> omega

theorem inversions_add_noninv (l : List Nat) (hn : l.Nodup) :
    inversions l + noninv l = tri l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    have hc := incident_counts x xs hx
    have h := ih hxs
    change ((xs.filter (fun y => decide (y<x))).length+inversions xs) +
      ((xs.filter (fun y => decide (x<y))).length+noninv xs) =
      tri xs.length + xs.length
    omega

theorem inversion_perm_balance (l : List Nat) (n : Nat)
    (hp : List.Perm l (List.range n)) :
    inversions l+noninv l=tri n := by
  have h := inversions_add_noninv l (List.nodup_range.perm hp.symm)
  have hl : l.length=n := by simpa using hp.length_eq
  rwa [hl] at h

def InvWord (n k : Nat) :=
  {l : List Nat // List.Perm l (List.range n) ∧ Avoid1324 l ∧ inversions l=k}

theorem fixed_inv_replacement_exists (n k m : Nat)
    (hk : k ≤ tri n) (hm : 2 ≤ m) (hlo : m-1 ≤ n) (hhi : n ≤ tri m)
    (hbudget : m*(tri n-k+1) ≤ n+1) (l : InvWord n k) :
    ∃ w : InvWord (n+1) k, decodeStrip (m-1) w.val=l.val := by
  have h := inversion_perm_balance l.val n l.property.1
  have hr : noninv l.val=tri n-k := by
    rw [l.property.2.2] at h
    omega
  let v : NoninvWord n (tri n-k) := ⟨l.val,l.property.1,l.property.2.1,hr⟩
  obtain ⟨w,hd⟩ := strip_replacement_exists n (tri n-k) m hm hlo hhi hbudget v
  have hb := inversion_perm_balance w.val (n+1) w.property.1
  rw [w.property.2.2] at hb
  change inversions w.val+(tri n-k+n)=tri n+n at hb
  have hnew : inversions w.val=k := by omega
  exact ⟨⟨w.val,w.property.1,w.property.2.1,hnew⟩,hd⟩

/-- Exact high-inversion strip injection, not the original asymptotic
    growth problem. The reconstructed finite word is a common left inverse. -/
theorem fixed_inversion_strip_injection (n k m : Nat)
    (hk : k ≤ tri n) (hm : 2 ≤ m) (hlo : m-1 ≤ n) (hhi : n ≤ tri m)
    (hbudget : m*(tri n-k+1) ≤ n+1) :
    ∃ f : InvWord n k → InvWord (n+1) k,
      (∀ l, decodeStrip (m-1) (f l).val=l.val) ∧ Function.Injective f := by
  let f := fun l : InvWord n k =>
    Classical.choose (fixed_inv_replacement_exists n k m hk hm hlo hhi hbudget l)
  have hd : ∀ l, decodeStrip (m-1) (f l).val=l.val := by
    intro l
    exact Classical.choose_spec (fixed_inv_replacement_exists n k m hk hm hlo hhi hbudget l)
  refine ⟨f,hd,?_⟩
  intro l l' hh
  exact Subtype.ext ((hd l).symm.trans
    ((congrArg (fun w : InvWord (n+1) k => decodeStrip (m-1) w.val) hh).trans (hd l')))

end OPL295
