import ProfileAllShoreArgmax
open scoped BigOperators
namespace SparsePartition.RealPower
noncomputable section

/-- Same row predicate at residual masses below one full part.
No constrained-low optimization predicate is introduced. -/
lemma rowOK_residual {s m b z d e : ℕ} (hs : 2≤s) (hb : b<m) :
    rowOK s m b z d e ↔
      2*z≤m ∧ 2*d≤m ∧ (0<e→2*(d+1)≤m) ∧
      e<s-1 ∧ b=z+(s-1)*d+e := by
  have hzero : b/m=0 := Nat.div_eq_of_lt hb
  unfold rowOK
  simp only [hzero,Nat.sub_zero,Nat.zero_mul,zero_add]
  constructor
  · rintro ⟨_,hz,hd,he,_,het,hb',_⟩
    exact ⟨hz,hd,he,het (by omega),hb'⟩
  · rintro ⟨hz,hd,he,het,hb'⟩
    refine ⟨by omega,hz,hd,he,?_,fun _=>het,hb',?_⟩
    · intro H; omega
    · omega

lemma rowCost_residual (p : ℝ) {s m b z d e : ℕ} (hb : b<m) :
    rowCost p s m b z d e=
      F m p z + ((s-1-e:ℕ):ℝ)*F m p d + (e:ℝ)*F m p ((d:ℝ)+1) := by
  unfold rowCost
  rw [Nat.div_eq_of_lt hb,Nat.sub_zero]

/-- Every residual mass below m has an actual row when there are at least
two remaining slots: put at most floor(m/2) in the special slot and
divide the remaining mass as evenly as possible. -/
lemma residual_row_exists {s m b : ℕ} (hm : 2≤m) (hs : 2≤s) (hb : b<m) :
    ∃ z d e, rowOK s m b z d e := by
  let t:=s-1
  let z:=min b (m/2)
  let w:=b-z
  let d:=w/t
  let e:=w%t
  have ht : 0<t := by dsimp [t]; omega
  have he : e<t := Nat.mod_lt _ ht
  have hmass : e+t*d=w := Nat.mod_add_div w t
  have hz : 2*z≤m := by dsimp [z]; omega
  have hw : w≤m/2 := by dsimp [w,z]; omega
  have htd : d≤t*d := by
    simpa using Nat.mul_le_mul_right d (show 1≤t by omega)
  have hd : 2*d≤m := by omega
  have hup : 0<e→2*(d+1)≤m := by omega
  refine ⟨z,d,e,(rowOK_residual hs hb).mpr ⟨hz,hd,hup,he,?_⟩⟩
  change b=z+t*d+e
  have hzB : z≤b := min_le_left _ _
  have hwB : b=z+w := by dsimp [w]; omega
  omega

private lemma residual_low_step {p : ℝ} {m d : ℕ} (hp : 1≤p)
    (hd : 2*(d+1)≤m) : F m p d<F m p ((d:ℝ)+1) := by
  apply low_strict hp (by positivity) (by linarith)
  exact_mod_cast hd

private lemma residual_low_sub {p : ℝ} {m z : ℕ} (hp : 1≤p)
    (hz : 0<z) (hzM : 2*z≤m) : F m p (z-1:ℕ)<F m p z :=
  low_strict hp (by positivity) (by exact_mod_cast (show z-1<z by omega))
    (by exact_mod_cast hzM)

/-- Shave any actual one-exception row by one. A row at the upper
integer low cap is never pushed above it. -/
theorem residual_row_shave {s m b z d e : ℕ} {p : ℝ}
    (hs : 2≤s) (hb : b<m) (hb0 : 0<b) (hp : 1≤p)
    (hr : rowOK s m b z d e) :
    ∃ z' d' e',rowOK s m (b-1) z' d' e' ∧
      rowCost p s m (b-1) z' d' e'<rowCost p s m b z d e := by
  have hb' : b-1<m := by omega
  obtain ⟨hz,hd,hup,he,hmass⟩ := (rowOK_residual hs hb).mp hr
  by_cases hZ : 0<z
  · refine ⟨z-1,d,e,(rowOK_residual hs hb').mpr ⟨by omega,hd,hup,he,by omega⟩,?_⟩
    rw [rowCost_residual p hb',rowCost_residual p hb]
    linarith only [residual_low_sub hp hZ hz]
  have hz0 : z=0 := by omega
  by_cases hE : 0<e
  · refine ⟨z,d,e-1,(rowOK_residual hs hb').mpr ⟨hz,hd,fun h=>hup hE,by omega,by omega⟩,?_⟩
    have hsub : s-1-(e-1)=s-1-e+1 := by omega
    have hlt := residual_low_step hp (hup hE)
    rw [rowCost_residual p hb',rowCost_residual p hb,hsub,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub hE]
    push_cast
    linarith only [hlt]
  have he0 : e=0 := by omega
  have hd0 : 0<d := by
    by_contra! H
    rw [hz0,he0,show d=0 by omega] at hmass
    simp at hmass
    omega
  let t:=s-1
  have ht : 0<t := by dsimp [t]; omega
  have hmul : t*(d-1)+(t-1)=t*d-1 := by
    have h : t≤t*d := by
      simpa using Nat.mul_le_mul_left t (show 1≤d by omega)
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  refine ⟨z,d-1,t-1,(rowOK_residual hs hb').mpr ⟨hz,by omega,?_,by dsimp [t]; omega,?_⟩,?_⟩
  · intro H
    omega
  · change b-1=z+t*(d-1)+(t-1)
    rw [hz0,zero_add,hmul]
    change b=z+t*d+e at hmass
    omega
  · have hcast : ((d-1:ℕ):ℝ)+1=(d:ℝ) := by
      rw [Nat.cast_sub hd0]; norm_num
    have hcount : s-1-(t-1)=1 := by dsimp [t]; omega
    have hcount0 : s-1-e=t := by dsimp [t]; omega
    have hlt := residual_low_sub hp hd0 hd
    rw [rowCost_residual p hb',rowCost_residual p hb,hcount,hcount0,hcast,he0,
      Nat.cast_one,Nat.cast_zero,Nat.cast_sub ht]
    norm_num
    linarith only [hlt]

/-- Only the same lowValues list min is used. At b=m take a monotone
sentinel equal to the preceding residual value, NOT the native pure row. -/
def rowLowMin (p : ℝ) (s m b : ℕ) : ℝ :=
    ((lowValues p s m (min b (m-1))).min?).getD 0

lemma rowLowMin_spec {p : ℝ} {s m b : ℕ} (hm : 2≤m) (hs : 2≤s) (hb : b<m) :
    rowLowMin p s m b∈lowValues p s m b ∧
      ∀ c∈lowValues p s m b,rowLowMin p s m b≤c := by
  obtain ⟨z,d,e,H⟩ := residual_row_exists hm hs hb
  have hv : rowCost p s m b z d e ∈ lowValues p s m b :=
    lowValues_iff.mpr (Or.inr ⟨z,d,e,H,rfl⟩)
  have hne : lowValues p s m b≠[] := by
    intro H; rw [H] at hv; simp at hv
  let c:= (lowValues p s m b).min hne
  have hc : (lowValues p s m b).min?=some c := List.min?_eq_some_min hne
  have H := List.min?_eq_some_iff.mp hc
  simpa only [rowLowMin,min_eq_left (show b≤m-1 by omega),hc,Option.getD_some] using H

lemma rowLowMin_single_bound {p : ℝ} {s m b : ℕ} (hm : 2≤m)
    (hs : 2≤s) (hp : 1≤p) (hb : 2*b≤m) :
    rowLowMin p s m b≤F m p b := by
  have hb' : b<m := by omega
  have hr : rowOK s m b b 0 0 :=
    (rowOK_residual hs hb').mpr ⟨hb,by omega,by omega,by omega,by simp⟩
  have hv : F m p b∈lowValues p s m b := by
    apply lowValues_iff.mpr
    refine Or.inr ⟨b,0,0,hr,?_⟩
    simp [rowCost_residual p hb',zero_cost hp]
  exact (rowLowMin_spec hm hs hb').2 _ hv

lemma rowLowMin_zero {p : ℝ} {s m : ℕ} (hm : 2≤m)
    (hs : 2≤s) (hp : 1≤p) : rowLowMin p s m 0=0 := by
  have hM := (rowLowMin_spec (p:=p) hm hs (by omega : 0<m)).1
  rcases lowValues_iff.mp hM with ⟨H,_⟩|⟨z,d,e,H,hc⟩
  · have hpM : 0<s*m := Nat.mul_pos (by omega) (by omega)
    omega
  · obtain ⟨_,_,_,_,hMass⟩ := (rowOK_residual hs (by omega : 0<m)).mp H
    have hd : d=0 := by
      have h := Nat.mul_le_mul_right d (show 1≤s-1 by omega)
      simp only [Nat.one_mul] at h
      omega
    have hz : z=0 := by omega
    have he : e=0 := by omega
    rw [hc,hz,hd,he]
    simp [rowCost_residual p (by omega : 0<m),zero_cost hp]

lemma rowLowMin_step {p : ℝ} {s m b : ℕ} (hm : 2≤m) (hs : 2≤s)
    (hp : 1≤p) (hb : b+1<m) :
    rowLowMin p s m b<rowLowMin p s m (b+1) := by
  have H := (rowLowMin_spec (p:=p) hm hs hb).1
  rcases lowValues_iff.mp H with ⟨he,_⟩|⟨z,d,e,H,hc⟩
  · have hmS := Nat.mul_le_mul_right m (show 1≤s by omega)
    rw [Nat.one_mul] at hmS
    omega
  · obtain ⟨z',d',e',Hr,hlt⟩ := residual_row_shave hs hb (by omega) hp H
    have hb' : b<m := by omega
    have Hr' : rowOK s m b z' d' e' := by simpa using Hr
    have hmL : rowCost p s m b z' d' e'∈lowValues p s m b :=
      lowValues_iff.mpr (Or.inr ⟨z',d',e',Hr',rfl⟩)
    rw [hc]
    exact ((rowLowMin_spec hm hs hb').2 _ hmL).trans_lt (by simpa using hlt)

theorem rowLowMin_strict {p : ℝ} {s m : ℕ} (hm : 2≤m) (hs : 2≤s)
    (hp : 1≤p) :
    ∀ a b, a<b → b<m → rowLowMin p s m a<rowLowMin p s m b := by
  intro a b hab hb
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : a=b
    · subst a; exact rowLowMin_step hm hs hp hb
    · exact (ih (by omega) (by omega)).trans (rowLowMin_step hm hs hp hb)

lemma rowLowMin_end (p : ℝ) (s m : ℕ) :
    rowLowMin p s m m=rowLowMin p s m (m-1) := by
  have H : m-1≤m := Nat.sub_le _ _
  simp only [rowLowMin,min_eq_right H,min_self]

theorem rowLowMin_weak {p : ℝ} {s m : ℕ} (hm : 2≤m) (hs : 2≤s)
    (hp : 1≤p) {a b : ℕ} (hab : a≤b) (hb : b≤m) :
    rowLowMin p s m a≤rowLowMin p s m b := by
  rcases eq_or_lt_of_le hab with rfl|hlt
  · exact le_rfl
  by_cases he : b=m
  · subst b
    rw [rowLowMin_end]
    rcases eq_or_lt_of_le (show a≤m-1 by omega) with h|h
    · rw [h]
    · exact (rowLowMin_strict hm hs hp a (m-1) h (by omega)).le
  · exact (rowLowMin_strict hm hs hp a b hlt (by omega)).le

lemma rowLowMin_end_positive {p : ℝ} {s m : ℕ}
    (hm : 2≤m) (hs : 2≤s) (hp : 1≤p) : 0<rowLowMin p s m m := by
  rw [rowLowMin_end,←rowLowMin_zero hm hs hp]
  exact rowLowMin_strict hm hs hp 0 (m-1) (by omega) (by omega)

lemma rowLowMin_nonneg {p : ℝ} {s m b : ℕ}
    (hm : 2≤m) (hs : 2≤s) (hp : 1≤p) (hb : b≤m) :
    0≤rowLowMin p s m b := by
  rw [←rowLowMin_zero hm hs hp]
  exact rowLowMin_weak hm hs hp (Nat.zero_le _) hb

#print axioms residual_row_exists
#print axioms residual_row_shave
#print axioms rowLowMin_spec
#print axioms rowLowMin_strict
#print axioms rowLowMin_weak
#print axioms rowLowMin_single_bound
#print axioms rowLowMin_end_positive

end
end SparsePartition.RealPower
