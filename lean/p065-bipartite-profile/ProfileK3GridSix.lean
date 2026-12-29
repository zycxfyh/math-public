import ProfileK3SupportSix
import ProfileSaturationMain
import Mathlib.Tactic.FieldSimp

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators

lemma scale_F {p m x : ℝ} (hm : 0<m) (hx : 0≤x) (hxm : x≤m) :
    F m p x = (m*m)^p * F 1 p (x/m) := by
  have hg : g m x = (m*m)*g 1 (x/m) := by
    unfold g
    field_simp [ne_of_gt hm] <;> ring
  unfold F
  rw [hg,Real.mul_rpow (by positivity) (g_nonneg_norm (div_nonneg hx hm.le)
    (by exact (div_le_iff₀ hm).mpr (by simpa using hxm)))]

-- Finite grid support in the exact unnormalized cost. It is essential
-- that x be integer, since the secant can lie above F between d and d+1.
lemma grid_secant_six {p : ℝ} {m d x : ℕ} (hp : 6≤p) (hm : 0<m)
    (hd : 4*(d+1)≤m) (hx : 2*x≤m) :
    F m p d + ((x:ℝ)-d)*(F m p ((d:ℝ)+1)-F m p d) ≤ F m p x := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hdR : 4*((d:ℝ)+1)≤m := by exact_mod_cast hd
  have hxR : 2*(x:ℝ)≤m := by exact_mod_cast hx
  have h1 : (d:ℝ)/m<((d:ℝ)+1)/m := (div_lt_div_iff_of_pos_right hmR).mpr (by linarith)
  have h2 : ((d:ℝ)+1)/m≤quarter := (div_le_iff₀ hmR).mpr (by unfold quarter; linarith)
  have h3 : (x:ℝ)/m≤half := (div_le_iff₀ hmR).mpr (by unfold half; linarith)
  have hgrid : (x:ℝ)/m≤(d:ℝ)/m ∨ ((d:ℝ)+1)/m≤(x:ℝ)/m := by
    rcases le_or_gt x d with h|h
    · exact Or.inl ((div_le_div_iff_of_pos_right hmR).mpr (by exact_mod_cast h))
    · exact Or.inr ((div_le_div_iff_of_pos_right hmR).mpr (by exact_mod_cast (show d+1≤x by omega)))
  have h := secant_support_six (p:=p) hp (a:=(d:ℝ)/m) (b:=((d:ℝ)+1)/m)
    (x:=(x:ℝ)/m) (by positivity) h1 h2 (by positivity) h3 hgrid
  have hs : (((d:ℝ)+1)/m - (d:ℝ)/m) = 1/m := by ring
  have hdiff : ((x:ℝ)/m-(d:ℝ)/m) / (1/m) = (x:ℝ)-d := by
    field_simp [ne_of_gt hmR] <;> ring
  have hproduct : (((x:ℝ)/m-(d:ℝ)/m)*
      ((F 1 p (((d:ℝ)+1)/m)-F 1 p ((d:ℝ)/m)) /
        (((d:ℝ)+1)/m-(d:ℝ)/m))) =
      ((x:ℝ)-d)*(F 1 p (((d:ℝ)+1)/m)-F 1 p ((d:ℝ)/m)) := by
    rw [hs]
    calc
      _ = (((x:ℝ)/m-(d:ℝ)/m)/(1/m))*
          (F 1 p (((d:ℝ)+1)/m)-F 1 p ((d:ℝ)/m)) := by ring
      _ = _ := by rw [hdiff]
  rw [hproduct] at h
  rw [scale_F (p:=p) hmR (by positivity : 0≤(d:ℝ)) (by linarith : (d:ℝ)≤m),
    scale_F (p:=p) hmR (by positivity : 0≤(d:ℝ)+1) (by linarith : (d:ℝ)+1≤m),
    scale_F (p:=p) hmR (by positivity : 0≤(x:ℝ)) (by linarith : (x:ℝ)≤m)]
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by positivity : 0≤(m:ℝ)*m) p)
  linarith only [hmul]

lemma grid_tangent_six {p : ℝ} {m d x : ℕ} (hp : 6≤p) (hm : 0<m)
    (hd : 4*d≤m) (hx : 2*x≤m) :
    F m p d + ((x:ℝ)-d)*((m*m:ℝ)^p * D 1 p ((d:ℝ)/m)/m) ≤ F m p x := by
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hdR : 4*(d:ℝ)≤m := by exact_mod_cast hd
  have hxR : 2*(x:ℝ)≤m := by exact_mod_cast hx
  have h := tangent_support_six (p:=p) hp (a:=(d:ℝ)/m) (x:=(x:ℝ)/m)
    (by positivity) ((div_le_iff₀ hmR).mpr (by unfold quarter; linarith))
    (by positivity) ((div_le_iff₀ hmR).mpr (by unfold half; linarith))
  unfold tangent at h
  rw [scale_F (p:=p) hmR (by positivity : 0≤(d:ℝ)) (by linarith : (d:ℝ)≤m),
    scale_F (p:=p) hmR (by positivity : 0≤(x:ℝ)) (by linarith : (x:ℝ)≤m)]
  have he : (m*m:ℝ)^p * (((x:ℝ)/m-(d:ℝ)/m)*D 1 p ((d:ℝ)/m)) =
      ((x:ℝ)-d)*((m*m:ℝ)^p*D 1 p ((d:ℝ)/m)/m) := by ring
  have hmul := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by positivity : 0≤(m:ℝ)*m) p)
  linarith only [hmul,he]

def threeBalanced (p : ℝ) (m a : ℕ) : ℝ :=
  let d := a/3
  let e := a%3
  ((3-e:ℕ):ℝ)*F m p d + (e:ℝ)*F m p ((d:ℝ)+1)

-- The lower bound uses the actual integer grid and all low triples.
theorem threeBalanced_lower {p : ℝ} {m a x y z : ℕ} (hp : 6≤p) (hm : 0<m)
    (ha : a≤3*(m/4)) (hs : x+y+z=a)
    (hx : 2*x≤m) (hy : 2*y≤m) (hz : 2*z≤m) :
    threeBalanced p m a ≤ F m p x + F m p y + F m p z := by
  let d := a/3
  let e := a%3
  have he : e<3 := Nat.mod_lt _ (by decide)
  have hq : a=3*d+e := by
    have h := Nat.mod_add_div a 3
    dsimp [d,e]; omega
  have hmass : (x:ℝ)+(y:ℝ)+(z:ℝ)=3*(d:ℝ)+(e:ℝ) := by
    exact_mod_cast (hs.trans hq)
  unfold threeBalanced
  change ((3-e:ℕ):ℝ)*F m p d + (e:ℝ)*F m p ((d:ℝ)+1) ≤ _
  by_cases he0 : e=0
  · have hd : 4*d≤m := by omega
    let L := (m*m:ℝ)^p*D 1 p ((d:ℝ)/m)/m
    have hx' := grid_tangent_six hp hm hd hx
    have hy' := grid_tangent_six hp hm hd hy
    have hz' := grid_tangent_six hp hm hd hz
    change F m p d+((x:ℝ)-d)*L≤F m p x at hx'
    change F m p d+((y:ℝ)-d)*L≤F m p y at hy'
    change F m p d+((z:ℝ)-d)*L≤F m p z at hz'
    have hh := congrArg (fun t:ℝ=>t*L) hmass
    rw [he0] at hh ⊢
    norm_num only [Nat.cast_zero,Nat.sub_zero,Nat.cast_ofNat,zero_mul,add_zero] at hh ⊢
    linarith only [hx',hy',hz',hh]
  · have hd : 4*(d+1)≤m := by omega
    let L := F m p ((d:ℝ)+1)-F m p d
    have hx' := grid_secant_six hp hm hd hx
    have hy' := grid_secant_six hp hm hd hy
    have hz' := grid_secant_six hp hm hd hz
    change F m p d+((x:ℝ)-d)*L≤F m p x at hx'
    change F m p d+((y:ℝ)-d)*L≤F m p y at hy'
    change F m p d+((z:ℝ)-d)*L≤F m p z at hz'
    have hh := congrArg (fun t:ℝ=>t*L) hmass
    rw [Nat.cast_sub he.le]
    dsimp [L] at hh hx' hy' hz'
    norm_num only [Nat.cast_ofNat]
    linarith only [hx',hy',hz',hh]

#print axioms grid_secant_six
#print axioms grid_tangent_six
#print axioms threeBalanced_lower
end
end SparsePartition.RealPower
