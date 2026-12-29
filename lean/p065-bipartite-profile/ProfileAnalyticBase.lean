import ProfileBipartite

open scoped BigOperators
open SimpleGraph
namespace SparsePartition

/-- Realize r full bins, l copies of u, j copies of v, and remaining zero bins. -/
lemma grouped_quota {k m a r l j u v : ℕ}
    (hn : r+l+j≤k) (hu : u≤m) (hv : v≤m)
    (hmass : a=r*m+l*u+j*v) :
    ∃ x : Fin k→ℕ, feasible m a x ∧ score m x=(l:ℤ)*f m u+(j:ℤ)*f m v := by
  let T := Fin r ⊕ (Fin l ⊕ (Fin j ⊕ Fin (k-r-l-j)))
  let p : T→ℕ := Sum.elim (fun _=>m) (Sum.elim (fun _=>u) (Sum.elim (fun _=>v) (fun _=>0)))
  have hcard : Fintype.card (Fin k)=Fintype.card T := by
    simp [T]
    omega
  let w : Fin k ≃ T := Fintype.equivOfCardEq hcard
  let x : Fin k→ℕ := p ∘ w
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro i
    change p (w i)≤m
    generalize w i=a
    rcases a with a|a
    · simp [p]
    rcases a with a|a
    · simp [p,hu]
    rcases a with a|a <;> simp [p,hv]
  · change (∑ i,p (w i))=a
    rw [w.sum_comp p]
    change (∑ i:Fin r ⊕ (Fin l ⊕ (Fin j ⊕ Fin (k-r-l-j))),
      (Sum.elim (fun _=>m) (Sum.elim (fun _=>u) (Sum.elim (fun _=>v) (fun _=>0)))) i)=a
    simp [Fintype.sum_sum_type,hmass,add_assoc,mul_comm]
  · unfold score
    change (∑ i,f m (p (w i)))=_
    rw [w.sum_comp (fun i:T=>f m (p i))]
    change (∑ i:Fin r ⊕ (Fin l ⊕ (Fin j ⊕ Fin (k-r-l-j))),
      f m ↑((Sum.elim (fun _=>m) (Sum.elim (fun _=>u) (Sum.elim (fun _=>v) (fun _=>0)))) i : ℕ))=_
    simp [Fintype.sum_sum_type,f_full,f_zero]

lemma division_cap {a k m : ℕ} (hm : 0<m) (ha : a≤k*m) :
    a/m≤k ∧ (a/m=k → a%m=0) := by
  have h := Nat.mod_add_div a m
  have hcap : m*(a/m)≤m*k := by rw [Nat.mul_comm m k]; omega
  have hr : a/m≤k := le_of_not_gt (fun hh =>
    (not_lt_of_ge hcap) (Nat.mul_lt_mul_of_pos_left hh hm))
  refine ⟨hr,fun he=>?_⟩
  rw [he,Nat.mul_comm m k] at h
  omega

lemma pure_quota {k m a : ℕ} (hm : m>0) (ha : a≤k*m) :
    ∃ x : Fin k→ℕ, feasible m a x ∧ score m x=f m ↑(a%m : ℕ) := by
  let r:=a/m
  let b:=a%m
  have hr := division_cap hm ha
  have hb : b<m := Nat.mod_lt a hm
  have hmass : a=r*m+b := by
    have h:=Nat.mod_add_div a m
    rw [Nat.mul_comm m (a/m)] at h
    dsimp [r,b]; omega
  by_cases h : r=k
  · have hb0 : b=0 := hr.2 h
    have heq : a=k*m := by rw [h,hb0,add_zero] at hmass; exact hmass
    refine ⟨fun _=>m,⟨fun _=>le_rfl,by simp [heq]⟩,?_⟩
    rw [show a%m=0 from hb0]
    simp [score,f_full,f_zero]
  · obtain ⟨x,hx,hs⟩ := grouped_quota (k:=k) (m:=m) (a:=a) (r:=r) (l:=1) (j:=0) (u:=b) (v:=0)
      (by have := hr.1; change r≤k at this; omega) hb.le (by omega) (by simpa using hmass)
    exact ⟨x,hx,by simpa [b] using hs⟩

lemma min_le_quota {k m a : ℕ} {c : ℤ} {x : Fin k→ℕ}
    (hk : k>0) (hm : m>0) (ha : a≤k*m)
    (hc : minimumValue k m a=some c) (hx : feasible m a x) :
    c≤score m x := by
  obtain ⟨d,hd,_,hall⟩ := native_minimum hk hm ha
  have hcd : c=d := Option.some.inj (hc.symm.trans hd)
  subst d
  obtain ⟨p,hp,_,hpc⟩ := quota_balanced hx
  simpa [hpc] using hall p hp

lemma min_candidate {k m a : ℕ} {c : ℤ} (ha : a≤k*m)
    (hc : minimumValue k m a=some c) : candidate k m a c := by
  have he : (values k m a).min?=some c := by simpa [minimumValue,ha] using hc
  exact values_iff.mp (List.min?_eq_some_iff.mp he).1

lemma min_value_exists {k m a : ℕ} (hk:k>0) (hm:m>0) (ha:a≤k*m) :
    ∃ c, minimumValue k m a=some c := by
  obtain ⟨c,hc,_,_⟩ := native_minimum hk hm ha
  exact ⟨c,hc⟩

lemma max_eq_of_uniform {k m : ℕ} {c : ℤ}
    (hu : ∀ a ≤ k*m, ∀ d, minimumValue k m a=some d → d≤c)
    (hrow : ∃ a≤k*m, minimumValue k m a=some c) :
    maximumValue k m=some c := by
  obtain ⟨a,ha,he⟩ := hrow
  apply List.max?_eq_some_iff.mpr
  refine ⟨List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),he⟩,?_⟩
  intro d hd
  obtain ⟨b,hb,hval⟩ := List.mem_filterMap.mp hd
  have hb' := List.mem_range.mp hb
  exact hu b (by omega) d hval

lemma max_strict_of_uniform {k m : ℕ} {c : ℤ} (hk:k>0) (hm:m>0)
    (hu : ∀ a ≤ k*m, ∀ d, minimumValue k m a=some d → d<c) :
    ∃ d, maximumValue k m=some d ∧ d<c := by
  obtain ⟨d,hd,_,_⟩ := native_maximum hk hm
  have hmem : d∈maxValues k m := (List.max?_eq_some_iff.mp hd).1
  obtain ⟨a,ha,hval⟩ := List.mem_filterMap.mp hmem
  have ha' := List.mem_range.mp ha
  exact ⟨d,hd,hu a (by omega) d hval⟩

/-- Arithmetic exact cap on single partial bin, even m=2u. -/
lemma even_quota_cap {u b : ℤ} (hb : 0≤b) (hb' : b≤2*u) :
    f (2*u) b≤u^4 := by
  have hq : q (2*u) b≤u^2 := by unfold q; nlinarith [sq_nonneg (b-u)]
  have hq0 := q_nonneg hb hb'
  have hh := mul_nonneg (sub_nonneg.mpr hq) (show 0≤u^2+q (2*u) b by positivity)
  unfold f
  nlinarith only [hh]
lemma even_quota_strict {u b : ℤ} (hb : 0≤b) (hb' : b≤2*u) (hne : b≠u) :
    f (2*u) b<u^4 := by
  have hz : b-u≠0 := sub_ne_zero.mpr hne
  have hs : 0<(b-u)^2 := sq_pos_of_ne_zero hz
  have hq : q (2*u) b<u^2 := by unfold q; nlinarith only [hs]
  have hq0 := q_nonneg hb hb'
  have hh := mul_pos (sub_pos.mpr hq) (show 0<u^2+q (2*u) b by omega)
  unfold f
  nlinarith only [hh]

lemma even_uniform {k u a : ℕ} (hk:k>0) (hu:u>0) (ha:a≤k*(2*u))
    {c : ℤ} (hc : minimumValue k (2*u) a=some c) : c≤(u:ℤ)^4 := by
  obtain ⟨x,hx,hs⟩ := pure_quota (m:=2*u) (by omega) ha
  have h := min_le_quota hk (by omega : 2*u>0) ha hc hx
  rw [hs] at h
  have hb := Nat.mod_lt a (by omega : 2*u>0)
  have hcap := even_quota_cap (u:=(u:ℤ)) (b:=(a%(2*u):ℕ)) (by omega) (by omega)
  push_cast at h hcap
  exact h.trans hcap

end SparsePartition
