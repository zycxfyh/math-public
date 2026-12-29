import ProfileLowPowerPair

namespace SparsePartition.RealPower
noncomputable section

/-- Exact central powered cost for the new real interval 1 ≤ p ≤ 2. -/
def lowPowerCenter (p : ℝ) (m : ℕ) : ℝ :=
  if m%2=0 ∨ m/2≤1 then F m p (m/2:ℕ)
  else min (F m p (m/2:ℕ)) (F m p 1+F m p (m/2-1:ℕ))

lemma lowPower_center_even {p : ℝ} {m : ℕ} (he : m%2=0) :
    lowPowerCenter p m=F m p (m/2:ℕ) := by simp [lowPowerCenter,he]

lemma lowPower_center_odd {p : ℝ} {h : ℕ} (hh : 2≤h) :
    lowPowerCenter p (2*h+1)=min (F (2*h+1:ℕ) p h)
      (F (2*h+1:ℕ) p 1+F (2*h+1:ℕ) p (h-1:ℕ)) := by
  unfold lowPowerCenter
  rw [show (2*h+1)%2=1 by omega,show (2*h+1)/2=h by omega]
  simp [show ¬h≤1 by omega]

lemma lowPower_center_witness {p : ℝ} {m : ℕ} (hp : 1≤p) :
    ∃ x y : ℕ, x+y=m/2 ∧ F m p x+F m p y=lowPowerCenter p m := by
  by_cases he : m%2=0 ∨ m/2≤1
  · refine ⟨0,m/2,by omega,?_⟩
    simp [lowPowerCenter,he,zero_cost hp]
  · by_cases hle : F m p (m/2:ℕ)≤F m p 1+F m p (m/2-1:ℕ)
    · refine ⟨0,m/2,by omega,?_⟩
      simp [lowPowerCenter,he,min_eq_left hle,zero_cost hp]
    · refine ⟨1,m/2-1,by omega,?_⟩
      simp only [lowPowerCenter,if_neg he,min_eq_right (le_of_not_ge hle),Nat.cast_one]

lemma lowPower_center_pair_lower {p : ℝ} {m x y : ℕ} (hp:1≤p) (hp2:p≤2)
    (hs:x+y=m/2) : lowPowerCenter p m≤F m p x+F m p y := by
  by_cases he : m%2=0
  · rw [lowPower_center_even he]
    have hh : m=2*(m/2) := by omega
    have h := lowPower_even_pair (h:=m/2) hp hp2 hs
    rw [←hh] at h
    exact h
  · by_cases hl : m/2≤1
    · have hzero : x=0 ∨ y=0 := by omega
      rcases hzero with rfl|rfl
      · simp only [Nat.cast_zero,zero_cost hp,zero_add] at *
        simpa [lowPowerCenter,he,hl,hs]
      · simp only [Nat.cast_zero,zero_cost hp,add_zero] at *
        simpa [lowPowerCenter,he,hl,hs]
    · have hh : m=2*(m/2)+1 := by omega
      have hform : lowPowerCenter p m=min (F m p (m/2:ℕ))
          (F m p 1+F m p (m/2-1:ℕ)) := by simp [lowPowerCenter,he,hl]
      rw [hform]
      by_cases hx : x=0
      · subst x
        simp only [Nat.cast_zero,zero_cost hp,zero_add] at *
        have hy : y=m/2 := by omega
        rw [hy]
        exact min_le_left _ _
      by_cases hy : y=0
      · subst y
        simp only [Nat.cast_zero,zero_cost hp,add_zero] at *
        have hx' : x=m/2 := by omega
        rw [hx']
        exact min_le_left _ _
      have h := lowPower_odd_nonzero (h:=m/2) hp hp2 (show 1≤x by omega)
        (show 1≤y by omega) hs
      rw [←hh] at h
      exact (min_le_right _ _).trans h

lemma lowPower_trim_pair {p : ℝ} {m x y : ℕ} (hp:1≤p) (hp2:p≤2)
    (hx:2*x≤m) (hy:2*y≤m) (hs:m/2≤x+y) :
    lowPowerCenter p m≤F m p x+F m p y := by
  let u := min (m/2) x
  let v := m/2-u
  have hu : u≤x := min_le_right _ _
  have hv : v≤y := by dsimp [u,v]; omega
  have h := lowPower_center_pair_lower hp hp2 (show u+v=m/2 by dsimp [u,v]; omega)
  exact h.trans (add_le_add (lowPower_F_nat_mono hp hu hx) (lowPower_F_nat_mono hp hv hy))

lemma lowPower_pair_candidate {p : ℝ} {m b x y : ℕ} (hm : 0<m)
    (hb : b<m) (hx : 2*x≤m) (hy : 2*y≤m) (hs:x+y=b) :
    lowCandidate p 3 m (m+b) (F m p x+F m p y) := by
  have hr : (m+b)/m=1 := div_exact hm hb (by omega)
  right
  refine ⟨x,y,0,?_,?_⟩
  · unfold rowOK
    rw [hr]
    change 1<3 ∧ 2*x≤m ∧ 2*y≤m ∧ (0>0→2*(y+1)≤m) ∧
      (1=0→y=0∧(0:ℕ)=0) ∧ (1>0→0<1) ∧ m+b=1*m+x+1*y+0 ∧ x+1*y+0<m
    exact ⟨by omega,hx,hy,by omega,by omega,by omega,by omega,by omega⟩
  · simp [rowCost,hr]

/-- Closed minimum of the original integer quota problem at the central shore. -/
theorem lowPower_center_exact {p : ℝ} {m : ℕ} (hp:1≤p) (hp2:p≤2) (hm:2≤m) :
    minimumValue p 3 m (m+m/2)=some (lowPowerCenter p m) := by
  let b := m/2
  have hb : b<m := by dsimp [b]; omega
  have hb2 : 2*b≤m := by dsimp [b]; omega
  obtain ⟨x,y,hxy,hc⟩ := lowPower_center_witness (m:=m) hp
  have hmember : candidate p 3 m (m+b) (lowPowerCenter p m) := by
    rw [←hc]
    exact Or.inl (lowPower_pair_candidate (by omega) hb (by omega) (by omega) hxy)
  have hall (c : ℝ) (hc : candidate p 3 m (m+b) c) : lowPowerCenter p m≤c := by
    rcases hc with hc|hc
    · obtain ⟨u,v,_,_,huv,hc⟩ := low_two_row_extract (by omega : 0<m) hb hc
      rw [hc]
      exact lowPower_center_pair_lower hp hp2 huv
    · have he : 3*m-(m+b)=m+(m-b) := by dsimp [b]; omega
      rw [he] at hc
      obtain ⟨u,v,hu,hv,huv,hc⟩ := low_two_row_extract (by omega : 0<m)
        (show m-b<m by dsimp [b]; omega) hc
      rw [hc]
      exact lowPower_trim_pair hp hp2 hu hv (by omega)
  change minimumValue p 3 m (m+b)=some (lowPowerCenter p m)
  simp only [minimumValue,if_pos (show m+b≤3*m by omega)]
  exact List.min?_eq_some_iff.mpr ⟨values_iff.mpr hmember,fun c hc=>hall c (values_iff.mp hc)⟩

theorem lowPower_native_center {p : ℝ} {m : ℕ} (hp:1≤p) (hp2:p≤2) (hm:2≤m) :
    (∃ q : Fin (m+m/2) ⊕ Fin (3*m-(m+m/2))→Fin 3, balanced m q ∧
      graphCost p (completeBipartiteGraph (Fin (m+m/2)) (Fin (3*m-(m+m/2)))) q=lowPowerCenter p m) ∧
    ∀ q : Fin (m+m/2) ⊕ Fin (3*m-(m+m/2))→Fin 3, balanced m q →
      lowPowerCenter p m≤graphCost p
        (completeBipartiteGraph (Fin (m+m/2)) (Fin (3*m-(m+m/2)))) q := by
  obtain ⟨c,hc,ha,hb⟩ := native_minimum (k:=3) (a:=m+m/2) (by omega : 0<m) hp (by omega)
  have he : c=lowPowerCenter p m := Option.some.inj (hc.symm.trans (lowPower_center_exact hp hp2 hm))
  subst c
  exact ⟨ha,hb⟩

#print axioms lowPower_center_exact
#print axioms lowPower_native_center
end
end SparsePartition.RealPower
