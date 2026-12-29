import ProfileMiddleGlobalLocalRound
import ProfileMiddleGlobalNative

namespace SparsePartition.RealPower
noncomputable section
open scoped BigOperators
open SimpleGraph

/-- An explicit low rounded quota with the exact existing score,
without any extra assumption on the original minimum. -/
lemma inter_rounded_low_witness {m a : ℕ} {p : ℝ} (hm : 6  ≤  m) (ha : a  ≤  m) :
    ∃ v : Fin 3→ℕ, feasible m a v ∧ (∀ i, 2*v i  ≤  m) ∧
      cost m p v=interScale m p*interRoundCost p m a := by
  let d := a/3
  let e := a%3
  let v : Fin 3→ℕ := fun i=>d+if i.val < e then 1 else 0
  have he : e<3 := Nat.mod_lt _ (by omega)
  have hmass : 3*d+e=a := by dsimp [d,e]; omega
  have hd1 : 2*(d+1)  ≤  m := by omega
  have hvlow (i : Fin 3) : 2*v i  ≤  m := by dsimp [v]; split <;> omega
  have hv : feasible m a v := by
    constructor
    · intro i
      have := hvlow i
      omega
    · have hh : e=0∨e=1∨e=2 := by omega
      rcases hh with h|h|h <;> simp [v,h,Fin.sum_univ_three] <;> omega
  refine ⟨v,hv,hvlow,?_⟩
  have h0 := interF_scale (p:=p) (show 0 < m by omega) (x:=d) (by omega)
  have h1 := interF_scale (p:=p) (show 0 < m by omega) (x:=d+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at h1
  unfold cost interRoundCost
  change (∑ i : Fin 3,F m p (v i))=
    interScale m p*((3-(e:ℝ))*interF p ((d:ℝ)/m)+(e:ℝ)*interF p (((d:ℝ)+1)/m))
  have hh : e=0∨e=1∨e=2 := by omega
  rcases hh with h|h|h <;> simp [v,h,Fin.sum_univ_three,h0,h1] <;> ring

/-- Original finite trim is reused. Low auxiliary coordinates ensure
that reducing individual quotas cannot increase real power cost. -/
lemma inter_trim_low_witness {m a A : ℕ} {p : ℝ} (hp : 1  ≤  p) (ha : a  ≤  A)
    {v : Fin 3→ℕ} (hv : feasible m A v) (hvlow : ∀ i, 2*v i  ≤  m) :
    ∃ w : Fin 3→ℕ, feasible m a w ∧ cost m p w  ≤  cost m p v := by
  obtain ⟨w,hw,_,hs⟩ := trim (Finset.univ : Finset (Fin 3)) v a (by rw [hv.2]; exact ha)
  have hfeas : feasible m a w := ⟨fun i=>(hw i).trans (hv.1 i),hs⟩
  refine ⟨w,hfeas,?_⟩
  unfold cost
  apply Finset.sum_le_sum
  intro i _
  rcases eq_or_lt_of_le (hw i) with h|h
  · rw [h]
  · exact (low_strict hp (by positivity) (by exact_mod_cast h) (by exact_mod_cast hvlow i)).le

/-- Sharper outer cap using a larger auxiliary low rounded quota
at A=max(a,floor(m/2)), then actual monotone trimming. -/
theorem inter_outer_cap_tighter {m a : ℕ} {p c r : ℝ} (hm : 60  ≤  m) (ha : a  ≤  m)
    (hp : 2  ≤  p) (hp3 : p  ≤  3) (hr : 1/2  ≤  r) (hr1 : r  ≤  1)
    (hc : minimumValue p 3 m a=some c) :
    c  ≤  interScale m p*(interCut p r+26/(3*(m:ℝ)^2)) := by
  have hm0 : 0 < m := by omega
  have hp1 : 1  ≤  p := by linarith
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hA0 : 0  ≤  (a:ℝ)/m := by positivity
  have hA1 : (a:ℝ)/m  ≤  1 := (div_le_iff₀ hmR).mpr (by simpa using (show (a:ℝ)  ≤  m by exact_mod_cast ha))
  have hs := interScale_pos hm0 p
  obtain ⟨d,hd,hall⟩ := inter_minimum_exists (a:=a) hm0 hp1 (by omega)
  have hdc := Option.some.inj (hd.symm.trans hc)
  subst d
  by_cases H : (a:ℝ)/m  ≤  r
  · let A := max a (m/2)
    have hAA : a  ≤  A := le_max_left _ _
    have hhalf : m/2  ≤  A := le_max_right _ _
    have hAm : A  ≤  m := max_le ha (by omega)
    have hAr : (A:ℝ)/m  ≤  r := by
      by_cases h : m/2  ≤  a
      · dsimp [A]
        rw [max_eq_left h]
        exact H
      · have h' : a  ≤  m/2 := by omega
        dsimp [A]
        rw [max_eq_right h']
        have hf : ((m/2:ℕ):ℝ)/m  ≤  1/2 := by
          apply (div_le_iff₀ hmR).mpr
          have Hf : 2*((m/2:ℕ):ℝ)  ≤  m := by exact_mod_cast (show 2*(m/2)  ≤  m by omega)
          linarith only [Hf]
        exact hf.trans hr
    obtain ⟨v,hv,hvlow,hvc⟩ := inter_rounded_low_witness (m:=m) (a:=A) (p:=p) (by omega) hAm
    obtain ⟨w,hw,hwc⟩ := inter_trim_low_witness hp1 hAA hv hvlow
    have HT := (hall w hw).trans hwc
    rw [hvc] at HT
    have hcomp : (A:ℝ)/(3*m)  ≤  r/3 := by
      rw [show (A:ℝ)/(3*m)=((A:ℝ)/m)/3 by ring]
      linarith
    have hround := interRoundCost_local_upper hm hhalf hAm hp hp3
    have hmono := interF_mono (by linarith : 0  ≤  p) (by positivity : 0  ≤  (A:ℝ)/(3*m)) hcomp (by linarith : r/3  ≤  1/2)
    have hcut : 3*interF p (r/3)  ≤  interCut p r := le_max_right _ _
    exact HT.trans (mul_le_mul_of_nonneg_left (by linarith only [hround,hmono,hcut]) hs.le)
  · let v : Fin 3→ℕ := fun i=>if i=0 then a else 0
    have hv : feasible m a v := by
      constructor
      · intro i
        dsimp [v]; split <;> omega
      · simp [v,Fin.sum_univ_three]
    have HT := hall v hv
    have hvC : cost m p v=F m p a := by
      simp [cost,v,Fin.sum_univ_three,zero_cost hp1]
    rw [hvC,interF_scale hm0 ha] at HT
    have hmono : interF p ((a:ℝ)/m)  ≤  interF p r := by
      rw [←interF_symmetry p ((a:ℝ)/m),←interF_symmetry p r]
      exact interF_mono (by linarith) (by linarith) (by linarith) (by linarith)
    have hcut : interF p r  ≤  interCut p r := le_max_left _ _
    exact HT.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hmono,hcut,show 0  ≤  26/(3*(m:ℝ)^2) by positivity]) hs.le)

/-- A deliberately reusable interface: any proven continuous gap
constant delta is consumed by the same original finite graph bridge. -/
def InterContinuousGap (p delta : ℝ) : Prop :=
  ∀ x : ℝ, 0  ≤  x → x  ≤  1/4 →
    ∃ r : ℝ, 1/2  ≤  r ∧ r  ≤  1 ∧ interCut p r+delta < interPair p x

lemma inter_pair_gap_tighter {m x y : ℕ} {p delta : ℝ} (hm : 2  ≤  m)
    (hp : 2  ≤  p) (hp3 : p  ≤  3) (hgap : InterContinuousGap p delta)
    (hx : 2*x  ≤  m) (hy : 2*y  ≤  m) (hs : x+y=m/2) :
    ∃ r : ℝ, 1/2  ≤  r ∧ r  ≤  1 ∧
      interCut p r+delta < interF p ((x:ℝ)/m)+interF p ((y:ℝ)/m)+2*((m%2:ℕ):ℝ)/m := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let X : ℝ := (x:ℝ)/m
  let Y : ℝ := (y:ℝ)/m
  let E : ℝ := ((m%2:ℕ):ℝ)/(2*m)
  have hX : 0  ≤  X := by dsimp [X]; positivity
  have hY : 0  ≤  Y := by dsimp [Y]; positivity
  have hE : 0  ≤  E := by dsimp [E]; positivity
  have hsumR : (x:ℝ)+(y:ℝ)=((m/2:ℕ):ℝ) := by exact_mod_cast hs
  have hdivR : 2*((m/2:ℕ):ℝ)+((m%2:ℕ):ℝ)=m := by
    exact_mod_cast (show 2*(m/2)+m%2=m by omega)
  have hsum : X+Y+E=1/2 := by
    dsimp [X,Y,E]
    field_simp [hmR.ne']
    nlinarith only [hsumR,hdivR]
  let z := min X (Y+E)
  have hz : 0  ≤  z := le_min hX (add_nonneg hY hE)
  have hz1 : z  ≤  1/4 := by
    by_cases H : X  ≤  Y+E
    · dsimp [z]; rw [min_eq_left H]; linarith
    · dsimp [z]; rw [min_eq_right (by linarith : Y+E ≤ X)]; linarith
  have he : interPair p z=interF p X+interF p (Y+E) := by
    by_cases H : X  ≤  Y+E
    · dsimp [z,interPair]; rw [min_eq_left H,show 1/2-X=Y+E by linarith]
    · dsimp [z,interPair]
      rw [min_eq_right (by linarith : Y+E ≤ X),show 1/2-(Y+E)=X by linarith,add_comm]
  obtain ⟨r,hr,hr1,H⟩ := hgap z hz hz1
  have hinc := interD_lipschitz_tighter hp hp3 hY (show Y ≤ Y+E by linarith) (show Y+E  ≤  1/2 by linarith)
  rw [he] at H
  refine ⟨r,hr,hr1,?_⟩
  change interCut p r+delta < interF p X+interF p Y+2*((m%2:ℕ):ℝ)/m
  have hE' : 4*((Y+E)-Y)=2*((m%2:ℕ):ℝ)/m := by dsimp [E]; ring
  linarith only [H,hinc,hE']

/-- Parameterized exact integer guard. No empirical size scanning. -/
lemma inter_error_tighter_of {m n o : ℕ} {delta : ℝ}
    (hm : (m%2=0 ∧ n  ≤  m) ∨ o  ≤  m) (hn : 0 < n) (hno : n  ≤  o)
    (hEven : 26/(3*(n:ℝ)^2) < delta)
    (hOdd : 26/(3*(o:ℝ)^2)+2/(o:ℝ) < delta) :
    26/(3*(m:ℝ)^2)+2*((m%2:ℕ):ℝ)/m < delta := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hoR : 0 < (o:ℝ) := by exact_mod_cast (show 0 < o by omega)
  have hm0 : 0 < m := by rcases hm with ⟨_,h⟩|h <;> omega
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hratio {v : ℕ} (hv : 0 < v) (hvm : v  ≤  m) :
      26/(3*(m:ℝ)^2)  ≤  26/(3*(v:ℝ)^2) := by
    have hR : (v:ℝ)  ≤  m := by exact_mod_cast hvm
    have hvR : 0 < (v:ℝ) := by exact_mod_cast hv
    have hSq : 3*(v:ℝ)^2  ≤  3*(m:ℝ)^2 := by
      nlinarith only [hR,mul_nonneg (sub_nonneg.mpr hR) (show 0  ≤  (m:ℝ)+v by linarith)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hSq
  by_cases H : m%2=0
  · have hL : n  ≤  m := by rcases hm with ⟨_,h⟩|h <;> omega
    have hdiv := hratio hn hL
    rw [H]; push_cast
    simp only [Nat.cast_zero,mul_zero,zero_div,add_zero]
    exact hdiv.trans_lt hEven
  · have hL : o  ≤  m := by rcases hm with ⟨h,_⟩|h; contradiction; exact h
    have hR : (o:ℝ)  ≤  m := by exact_mod_cast hL
    have hdiv := hratio (show 0 < o by omega) hL
    have hdiv2 := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num) hoR hR
    rw [show m%2=1 by omega]; push_cast
    norm_num at hOdd ⊢
    linarith only [hdiv,hdiv2,hOdd]

/-- The new strict finite outer estimate plus the previous checked
central candidate/trim/complement structure. No new graph model. -/
theorem inter_global_center_guarded {m : ℕ} {p delta : ℝ} (hm : 60  ≤  m)
    (hp : 2  ≤  p) (hp3 : p  ≤  3) (hgap : InterContinuousGap p delta)
    (herr : 26/(3*(m:ℝ)^2)+2*((m%2:ℕ):ℝ)/m < delta) :
    ∃ c, minimumValue p 3 m (m+m/2)=some c ∧ maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, (minimumValue p 3 m a=some c ↔ a=m+m/2∨a=2*m-m/2) := by
  have hm0 : 0 < m := by omega
  have hp1 : 1  ≤  p := by linarith
  obtain ⟨c,x,y,hC,hx,hy,hxy,hcost⟩ := inter_central_pair_minimum (by omega : 2 ≤ m) hp1
  have small (a : ℕ) (ha : a < m+m/2) : ∃ d, minimumValue p 3 m a=some d ∧ d < c := by
    obtain ⟨d,hd,hall⟩ := inter_minimum_exists hm0 hp1 (a:=a) (by omega)
    refine ⟨d,hd,?_⟩
    by_cases H : a  ≤  m
    · obtain ⟨r,hr,hr1,hpair⟩ := inter_pair_gap_tighter (by omega : 2 ≤ m) hp hp3 hgap hx hy hxy
      have HC := inter_outer_cap_tighter hm H hp hp3 hr hr1 hd
      have ht : interCut p r+26/(3*(m:ℝ)^2) < interF p ((x:ℝ)/m)+interF p ((y:ℝ)/m) := by linarith only [hpair,herr]
      rw [hcost,interF_scale hm0 (show x ≤ m by omega),interF_scale hm0 (show y ≤ m by omega),←mul_add]
      exact HC.trans_lt (mul_lt_mul_of_pos_left ht (interScale_pos hm0 p))
    · let b := a-m
      obtain ⟨u,v,hu,hv,hs,hlt⟩ := inter_trim_pair hp1 hx hy (b:=b) (by dsimp [b]; omega)
      have hrow : lowCandidate p 3 m (m+b) (F m p u+F m p v) :=
        (inter_low_pair_row hm0 (by dsimp [b]; omega)).mp ⟨u,v,hu,hv,hs,rfl⟩
      have hb : m+b=a := by dsimp [b]; omega
      rw [hb] at hrow
      obtain ⟨q,hq,hqc⟩ := candidate_realized hp1 (by omega : a ≤ 3*m) (Or.inl hrow)
      exact ((hall q hq).trans_eq hqc).trans_lt (hlt.trans_eq hcost.symm)
  have all (a : ℕ) (ha : a ≤ 3*m) :
      minimumValue p 3 m a=some c ∨ ∃ d, minimumValue p 3 m a=some d ∧ d < c := by
    by_cases h : a ≤ m+m/2
    · rcases eq_or_lt_of_le h with rfl|h
      · exact Or.inl hC
      · exact Or.inr (small a h)
    · let b:=3*m-a
      have hb : b ≤ m+m/2 := by dsimp [b]; omega
      rcases eq_or_lt_of_le hb with he|he
      · apply Or.inl
        apply (inter_minimum_complement ha).mpr
        change minimumValue p 3 m b=some c
        rw [he]
        exact hC
      · obtain ⟨d,hd,hlt⟩ := small b he
        exact Or.inr ⟨d,(inter_minimum_complement ha).mpr hd,hlt⟩
  have hmax : maximumValue p 3 m=some c := by
    unfold maximumValue
    apply List.max?_eq_some_iff.mpr
    refine ⟨List.mem_filterMap.mpr ⟨m+m/2,List.mem_range.mpr (by omega),hC⟩,?_⟩
    intro d hd
    obtain ⟨a,ha,had⟩ := List.mem_filterMap.mp hd
    have hA : a ≤ 3*m := by have := List.mem_range.mp ha; omega
    rcases all a hA with he|⟨e,he,hlt⟩
    · exact (Option.some.inj (had.symm.trans he)).le
    · exact (Option.some.inj (had.symm.trans he)).trans_le hlt.le
  refine ⟨c,hC,hmax,?_⟩
  intro a ha
  constructor
  · intro H
    by_cases h : a ≤ m+m/2
    · rcases eq_or_lt_of_le h with rfl|h
      · exact Or.inl rfl
      · obtain ⟨d,hd,hlt⟩ := small a h
        exact False.elim (hlt.ne (Option.some.inj (hd.symm.trans H)))
    · let b := 3*m-a
      have hb : b ≤ m+m/2 := by dsimp [b]; omega
      rcases eq_or_lt_of_le hb with he|he
      · right; dsimp [b] at he; omega
      · obtain ⟨d,hd,hlt⟩ := small b he
        have H' := (inter_minimum_complement ha).mp H
        exact False.elim (hlt.ne (Option.some.inj (hd.symm.trans H')))
  · rintro (rfl|rfl)
    · exact hC
    · apply (inter_minimum_complement ha).mpr
      rw [show 3*m-(2*m-m/2)=m+m/2 by omega]
      exact hC

/-- Original native graph terminal parametrized by the real gap and
certified finite error, so later refinements need no second proof. -/
theorem inter_global_extremizer_guarded {m : ℕ} {p delta : ℝ} (hm : 60  ≤  m)
    (hp : 2  ≤  p) (hp3 : p  ≤  3) (hgap : InterContinuousGap p delta)
    (herr : 26/(3*(m:ℝ)^2)+2*((m%2:ℕ):ℝ)/m < delta) :
    ∃ c, maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, ∀ G : SimpleGraph (Fin a⊕Fin (3*m-a)),
      G ≤ completeBipartiteGraph (Fin a) (Fin (3*m-a)) →
      ((∀ t : Fin a⊕Fin (3*m-a)→Fin 3, balanced m t → c^(1/p:ℝ) ≤ graphNorm p G t) ↔
      G=completeBipartiteGraph (Fin a) (Fin (3*m-a)) ∧ (a=m+m/2∨a=2*m-m/2)) := by
  obtain ⟨c,_,hmax,H⟩ := inter_global_center_guarded hm hp hp3 hgap herr
  refine ⟨c,hmax,?_⟩
  intro a ha G hG
  rw [bipartite_norm_extremizer_iff (by omega) (by omega : 2 ≤ m) (by linarith) ha hG hmax,H a ha]

def interGate74 (m : ℕ) : Prop := (m%2=0 ∧ 74  ≤  m) ∨ 1205  ≤  m

lemma inter_gate74_error {m : ℕ} (hm : interGate74 m) :
    26/(3*(m:ℝ)^2)+2*((m%2:ℕ):ℝ)/m < 1/600 :=
  inter_error_tighter_of (n:=74) (o:=1205) (delta:=1/600) hm
    (by omega) (by omega) (by norm_num) (by norm_num)

theorem inter_global_center_74_1205 {m : ℕ} {p : ℝ} (hm : interGate74 m)
    (hp : 2 ≤ p) (hp3 : p ≤ 3) :
    ∃ c, minimumValue p 3 m (m+m/2)=some c ∧ maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, (minimumValue p 3 m a=some c ↔ a=m+m/2∨a=2*m-m/2) := by
  have hm60 : 60 ≤ m := by rcases hm with ⟨_,h⟩|h <;> omega
  have hgap : InterContinuousGap p (1/600) := fun _ hx hx1=>inter_uniform_gap hp hp3 hx hx1
  exact inter_global_center_guarded hm60 hp hp3 hgap (inter_gate74_error hm)

/-- Independent stronger theorem relying on the earlier already
accepted 1/600 scalar gap, before the wider phase ratio is validated. -/
theorem inter_global_extremizer_74_1205 {m : ℕ} {p : ℝ} (hm : interGate74 m)
    (hp : 2  ≤  p) (hp3 : p  ≤  3) :
    ∃ c, maximumValue p 3 m=some c ∧
      ∀ a ≤ 3*m, ∀ G : SimpleGraph (Fin a⊕Fin (3*m-a)),
      G ≤ completeBipartiteGraph (Fin a) (Fin (3*m-a)) →
      ((∀ t : Fin a⊕Fin (3*m-a)→Fin 3, balanced m t → c^(1/p:ℝ) ≤ graphNorm p G t) ↔
      G=completeBipartiteGraph (Fin a) (Fin (3*m-a)) ∧ (a=m+m/2∨a=2*m-m/2)) := by
  have hm60 : 60  ≤  m := by rcases hm with ⟨_,h⟩|h <;> omega
  have hgap : InterContinuousGap p (1/600) := fun _ hx hx1=>inter_uniform_gap hp hp3 hx hx1
  have herr := inter_error_tighter_of (n:=74) (o:=1205) (delta:=1/600) hm
    (by omega) (by omega) (by norm_num) (by norm_num)
  exact inter_global_extremizer_guarded hm60 hp hp3 hgap herr

#print axioms inter_rounded_low_witness
#print axioms inter_trim_low_witness
#print axioms inter_outer_cap_tighter
#print axioms inter_pair_gap_tighter
#print axioms inter_error_tighter_of
#print axioms inter_global_center_guarded
#print axioms inter_global_extremizer_guarded
#print axioms inter_gate74_error
#print axioms inter_global_center_74_1205
#print axioms inter_global_extremizer_74_1205
end
end SparsePartition.RealPower
