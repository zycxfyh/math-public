import ProfileCubicCentral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

namespace SparsePartition.RealPower
noncomputable section
open Set

/-- Concave-pair analogue of weak majorization. -/
lemma lowPower_concave_pair {r X Y U V : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hX : 0 ≤ X) (hXU : X ≤ U) (hUV : U ≤ V) (hVY : V ≤ Y)
    (hSum : X+Y ≤ U+V) : X^r+Y^r ≤ U^r+V^r := by
  by_cases h : X=Y
  · have hu : U=X := by linarith
    have hv : V=X := by linarith
    rw [hu,hv,h]
  have hxy : X<Y := lt_of_le_of_ne (hXU.trans (hUV.trans hVY)) h
  let t := (U-X)/(Y-X)
  have ht0 : 0≤t := div_nonneg (sub_nonneg.mpr hXU) (sub_pos.mpr hxy).le
  have ht1 : t≤1 := (div_le_iff₀ (sub_pos.mpr hxy)).mpr (by linarith)
  have hte : t*(Y-X)=U-X := by
    dsimp [t]
    field_simp [ne_of_gt (sub_pos.mpr hxy)]
  have hu : (1-t)*X+t*Y=U := by nlinarith only [hte]
  have hv : t*X+(1-t)*Y=X+Y-U := by nlinarith only [hte]
  have hY : 0≤Y := hX.trans hxy.le
  have hcv := Real.concaveOn_rpow hr0 hr1
  have hfun : ∀ ⦃a b : ℝ⦄, 0≤a → 0≤b → a+b=1 →
      a*X^r+b*Y^r≤(a*X+b*Y)^r := by
    intro a b ha hb hab
    simpa only [smul_eq_mul] using (hcv.2 (show X∈Ici (0:ℝ) from hX)
      (show Y∈Ici (0:ℝ) from hY) ha hb hab)
  have hc := hfun (by linarith : 0≤1-t) ht0 (by ring : (1-t)+t=1)
  have hd := hfun ht0 (by linarith : 0≤1-t) (by ring : t+(1-t)=1)
  rw [hu] at hc
  rw [hv] at hd
  have hv' := Real.rpow_le_rpow (show 0≤X+Y-U by linarith) (show X+Y-U≤V by linarith) hr0
  linarith only [hc,hd,hv']

lemma lowPower_F_square {m p x : ℝ} (hx : 0≤x) (hxm : x≤m) :
    F m p x = ((g m x)^2)^(p/2) := by
  have hg : 0≤g m x := mul_nonneg hx (sub_nonneg.mpr hxm)
  unfold F
  rw [←Real.rpow_two,←Real.rpow_mul hg]
  congr 1 <;> ring

lemma lowPower_g_nat_mono {m x y : ℕ} (hxy : x≤y) (hy : 2*y≤m) :
    g m x≤g m y := by
  have hxy' : (x:ℝ)≤y := by exact_mod_cast hxy
  have hy' : 2*(y:ℝ)≤m := by exact_mod_cast hy
  unfold g
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy') (show 0≤(m:ℝ)-x-y by linarith)]

lemma lowPower_F_nat_mono {p : ℝ} {m x y : ℕ} (hp : 1≤p)
    (hxy : x≤y) (hy : 2*y≤m) : F m p x≤F m p y := by
  unfold F
  apply Real.rpow_le_rpow _ (lowPower_g_nat_mono hxy hy) (by linarith)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show x≤m by omega)))

lemma lowPower_sq_nat_mono {m x y : ℕ} (hxy:x≤y) (hy:2*y≤m) :
    (g m x)^2≤(g m y)^2 := by
  have h := lowPower_g_nat_mono hxy hy
  have hx0 : 0≤g m x := mul_nonneg (by positivity)
    (sub_nonneg.mpr (by exact_mod_cast (show x≤m by omega)))
  nlinarith only [sq_nonneg (g m y-g m x), mul_nonneg hx0 (sub_nonneg.mpr h)]

lemma lowPower_square_pair_identity {m h x y : ℝ} (hs:x+y=h) :
    (g m x)^2+(g m y)^2=(g m h)^2+2*(x*y)*(x*y-(m-h)*(m-2*h)) := by
  unfold g
  rw [←hs]
  ring

lemma lowPower_lift_pair {p : ℝ} {m X Y U V : ℕ}
    (hp : 1≤p) (hp2:p≤2)
    (hXU:X≤U) (hUV:U≤V) (hVY:V≤Y) (hY:2*Y≤m)
    (hs:(g m X)^2+(g m Y)^2≤(g m U)^2+(g m V)^2) :
    F m p X+F m p Y≤F m p U+F m p V := by
  have h := lowPower_concave_pair (r:=p/2) (by linarith) (by linarith)
    (sq_nonneg (g m X)) (lowPower_sq_nat_mono hXU (by omega))
    (lowPower_sq_nat_mono hUV (by omega)) (lowPower_sq_nat_mono hVY hY) hs
  rw [lowPower_F_square (x:=(X:ℝ)) (by positivity) (by exact_mod_cast (show X≤m by omega)),
      lowPower_F_square (x:=(Y:ℝ)) (by positivity) (by exact_mod_cast (show Y≤m by omega)),
      lowPower_F_square (x:=(U:ℝ)) (by positivity) (by exact_mod_cast (show U≤m by omega)),
      lowPower_F_square (x:=(V:ℝ)) (by positivity) (by exact_mod_cast (show V≤m by omega))]
  exact h

lemma lowPower_even_pair_ordered {p : ℝ} {h x y : ℕ}
    (hp : 1≤p) (hp2:p≤2) (hxy:x≤y) (hs:x+y=h) :
    F (2*h:ℕ) p h ≤ F (2*h:ℕ) p x+F (2*h:ℕ) p y := by
  have hs' : (x:ℝ)+y=h := by exact_mod_cast hs
  have hsq := lowPower_square_pair_identity (m:=2*(h:ℝ)) hs'
  have h0 : g (2*(h:ℝ)) 0=0 := by simp [g]
  have hc : (g (2*(h:ℝ)) 0)^2+(g (2*(h:ℝ)) h)^2≤
      (g (2*(h:ℝ)) x)^2+(g (2*(h:ℝ)) y)^2 := by
    rw [h0,hsq]
    nlinarith only [sq_nonneg ((x:ℝ)*y)]
  have hc' : (g (2*h:ℕ) 0)^2+(g (2*h:ℕ) h)^2≤
      (g (2*h:ℕ) x)^2+(g (2*h:ℕ) y)^2 := by exact_mod_cast hc
  have hv := lowPower_lift_pair (m:=2*h) (X:=0) (Y:=h) (U:=x) (V:=y)
    hp hp2 (by omega) hxy (by omega) (by omega) (by simpa only [Nat.cast_zero] using hc')
  simpa [zero_cost hp] using hv

lemma lowPower_even_pair {p : ℝ} {h x y : ℕ}
    (hp : 1≤p) (hp2:p≤2) (hs:x+y=h) :
    F (2*h:ℕ) p h ≤ F (2*h:ℕ) p x+F (2*h:ℕ) p y := by
  rcases le_total x y with hxy|hyx
  · exact lowPower_even_pair_ordered hp hp2 hxy hs
  · simpa only [add_comm (F (2*h:ℕ) p y)] using lowPower_even_pair_ordered hp hp2 hyx (by omega : y+x=h)

lemma lowPower_odd_nonzero_ordered {p : ℝ} {h x y : ℕ}
    (hp:1≤p) (hp2:p≤2) (hx:1≤x) (hxy:x≤y) (hs:x+y=h) :
    F (2*h+1:ℕ) p 1+F (2*h+1:ℕ) p (h-1:ℕ)≤
      F (2*h+1:ℕ) p x+F (2*h+1:ℕ) p y := by
  by_cases hh : h=2
  · have hx1 : x=1 := by omega
    have hy1 : y=1 := by omega
    simp [hh,hx1,hy1]
  have hh3 : 3≤h := by omega
  have hs' : (x:ℝ)+y=h := by exact_mod_cast hs
  have hx' : (1:ℝ)≤x := by exact_mod_cast hx
  have hy' : (1:ℝ)≤y := by exact_mod_cast (show 1≤y by omega)
  have hh' : (3:ℝ)≤h := by exact_mod_cast hh3
  have ht : (h:ℝ)-1≤(x:ℝ)*y := by nlinarith only [hs',mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]
  have hd : 0≤((x:ℝ)*y-((h:ℝ)-1))*((x:ℝ)*y+((h:ℝ)-1)-((h:ℝ)+1)) :=
    mul_nonneg (sub_nonneg.mpr ht) (by linarith)
  have hsq := lowPower_square_pair_identity (m:=2*(h:ℝ)+1) hs'
  have hbase := lowPower_square_pair_identity (m:=2*(h:ℝ)+1) (h:=(h:ℝ)) (x:=1) (y:=(h:ℝ)-1) (by ring)
  have hc : (g (2*(h:ℝ)+1) 1)^2+(g (2*(h:ℝ)+1) ((h:ℝ)-1))^2≤
      (g (2*(h:ℝ)+1) x)^2+(g (2*(h:ℝ)+1) y)^2 := by
    rw [hbase,hsq]
    nlinarith only [hd]
  have hc' : (g (2*h+1:ℕ) 1)^2+(g (2*h+1:ℕ) (h-1:ℕ))^2≤
      (g (2*h+1:ℕ) x)^2+(g (2*h+1:ℕ) y)^2 := by
    push_cast [Nat.cast_sub (show 1≤h by omega)]
    exact hc
  simpa only [Nat.cast_one] using lowPower_lift_pair (m:=2*h+1) (X:=1) (Y:=h-1) (U:=x) (V:=y) hp hp2 hx hxy (by omega) (by omega) (by simpa only [Nat.cast_one] using hc')

lemma lowPower_odd_nonzero {p : ℝ} {h x y : ℕ}
    (hp:1≤p) (hp2:p≤2) (hx:1≤x) (hy:1≤y) (hs:x+y=h) :
    F (2*h+1:ℕ) p 1+F (2*h+1:ℕ) p (h-1:ℕ)≤
      F (2*h+1:ℕ) p x+F (2*h+1:ℕ) p y := by
  rcases le_total x y with hxy|hyx
  · exact lowPower_odd_nonzero_ordered hp hp2 hx hxy hs
  · simpa only [add_comm (F (2*h+1:ℕ) p y)] using
      lowPower_odd_nonzero_ordered hp hp2 hy hyx (by omega : y+x=h)

#print axioms lowPower_concave_pair
#print axioms lowPower_even_pair
#print axioms lowPower_odd_nonzero
end
end SparsePartition.RealPower
