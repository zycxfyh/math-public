import ProfileRealPowerQuota

open scoped BigOperators
open SimpleGraph
namespace SparsePartition.RealPower

-- The tuple is the old one-exception geometry, now independent of p.
def rowOK (k m a z d e : ℕ) : Prop :=
  let r := a/m
  let t := k-r-1
  r<k ∧ 2*z≤m ∧ 2*d≤m ∧ (e>0→2*(d+1)≤m) ∧
    (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧
    a=r*m+z+t*d+e ∧ z+t*d+e<m

noncomputable def rowCost (p : ℝ) (k m a z d e : ℕ) : ℝ :=
  let t := k-a/m-1
  F m p z + ((t-e:ℕ):ℝ)*F m p d + (e:ℝ)*F m p (↑d+1)

def lowCandidate (p : ℝ) (k m a : ℕ) (c : ℝ) : Prop :=
  (a=k*m ∧ c=0) ∨
  ∃ z d e : ℕ, rowOK k m a z d e ∧ c=rowCost p k m a z d e

def candidate (p : ℝ) (k m a : ℕ) (c : ℝ) : Prop :=
  lowCandidate p k m a c ∨ lowCandidate p k m (k*m-a) c

lemma full_cost (m : ℕ) {p : ℝ} (hp : 1≤p) : F m p m=0 := by
  have hs : F m p (m:ℝ)=F m p 0 := by simpa using symmetry (m:ℝ) p 0
  rw [hs,zero_cost hp]

lemma low_cost {k m : ℕ} {p : ℝ} (hp : 1≤p) (x : Fin k→ℕ) :
    cost m p x=∑ i∈lowSet m x,F m p (x i) := by
  classical
  have hs := Finset.sum_sdiff (f:=fun i => F m p (x i)) (Finset.subset_univ (lowSet m x))
  change (∑ i∈Finset.univ\lowSet m x,F m p (x i)) + _ = cost m p x at hs
  have hz : (∑ i∈Finset.univ\lowSet m x,F m p (x i))=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have he : x i=m := by by_contra h; exact (Finset.mem_sdiff.mp hi).2 (mem_lowSet.mpr h)
    rw [he,full_cost m hp]
  simpa [hz] using hs.symm

theorem low_candidate_of_minimal {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : m>0) (hp : 1≤p) (hx : minimal m a p x) (hl : lowForm m x) :
    lowCandidate p k m a (cost m p x) := by
  classical
  let S := lowSet m x
  let r := k-S.card
  have ha : a=r*m+∑ i∈S,x i := low_mass hx.1
  have hb : (∑ i∈S,x i)<m := residual_mass_lt hm hp hx hl
  have hdiv : a/m=r := div_exact hm hb ha
  have hcost : cost m p x=∑ i∈S,F m p (x i) := low_cost hp x
  by_cases hSn : S.Nonempty
  · right
    have hr : r<k := by
      have := Finset.card_pos.mpr hSn
      have hs := Finset.card_le_univ S
      simp only [Fintype.card_fin] at hs
      dsimp [r]; omega
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S x hSn
    let T := S.erase j
    let t := k-r-1
    have hsk : S.card≤k := by simpa using Finset.card_le_univ S
    have hcard : T.card=t := by
      dsimp [T,t,r]
      rw [Finset.card_erase_of_mem hj]
      omega
    have hzlo := (hl j).resolve_left (mem_lowSet.mp hj)
    have hsum := Finset.sum_erase_add S x hj
    have hsco := Finset.sum_erase_add S (fun i => F m p (x i)) hj
    change (∑ i∈T,x i)+x j=∑ i∈S,x i at hsum
    change (∑ i∈T,F m p (x i))+F m p (x j)=∑ i∈S,F m p (x i) at hsco
    by_cases hT : T.Nonempty
    · obtain ⟨l,hlT,hmin⟩ := Finset.exists_min_image T x hT
      let d := x l
      let E := T.filter (fun i => x i=d+1)
      let R := T.filter (fun i => x i≠d+1)
      let e := E.card
      have hvalues (i : Fin k) (hi : i∈T) : x i=d ∨ x i=d+1 := by
        have h1 : d≤x i := hmin i hi
        have h2 : x i≤d+1 := low_tail_after_max hm hp hx hl hj hlT hi hmax
        omega
      have hE (i : Fin k) (hi : i∈E) : x i=d+1 := (Finset.mem_filter.mp hi).2
      have hR (i : Fin k) (hi : i∈R) : x i=d :=
        (hvalues i (Finset.mem_filter.mp hi).1).resolve_right (Finset.mem_filter.mp hi).2
      have hd : 2*d≤m := (hl l).resolve_left (mem_lowSet.mp (Finset.mem_erase.mp hlT).2)
      have he : e>0→2*(d+1)≤m := by
        intro h
        obtain ⟨i,hi⟩ := Finset.card_pos.mp h
        have hhi := (hl i).resolve_left (mem_lowSet.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).2)
        rw [hE i hi] at hhi
        exact hhi
      have het : e<t := by
        have hsub : E⊆T := Finset.filter_subset _ _
        have hn : l∉E := by simp [E,d]
        have hs : E⊂T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun eT=>hn (eT.symm ▸ hlT)⟩
        exact (Finset.card_lt_card hs).trans_le hcard.le
      have hrCard : R.card=t-e := by
        have h := Finset.card_filter_add_card_filter_not (s:=T) (p:=fun i=>x i=d+1)
        change e+R.card=T.card at h
        omega
      have hmass : ∑ i∈T,x i=t*d+e := by
        have h := Finset.sum_filter_add_sum_filter_not T (fun i=>x i=d+1) x
        change (∑ i∈E,x i)+(∑ i∈R,x i)=∑ i∈T,x i at h
        rw [sum_constant_on E x (d+1) hE,sum_constant_on R x d hR,hrCard] at h
        change e*(d+1)+(t-e)*d=∑ i∈T,x i at h
        have heq : e*(d+1)+(t-e)*d=t*d+e := by
          rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul]
          have := Nat.mul_le_mul_right d het.le
          omega
        exact h.symm.trans heq
      have hscore : ∑ i∈T,F m p (x i)=((t-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (↑d+1) := by
        have h := Finset.sum_filter_add_sum_filter_not T (fun i=>x i=d+1) (fun i=>F m p (x i))
        change (∑ i∈E,F m p (x i))+(∑ i∈R,F m p (x i))=∑ i∈T,F m p (x i) at h
        rw [Finset.sum_congr rfl (fun i hi=>congrArg (fun n:ℕ=>F m p n) (hE i hi)),
            Finset.sum_congr rfl (fun i hi=>congrArg (fun n:ℕ=>F m p n) (hR i hi))] at h
        simp only [Finset.sum_const,nsmul_eq_mul] at h
        change (e:ℝ)*F m p (↑(d+1:ℕ))+(R.card:ℝ)*F m p d=∑ i∈T,F m p (x i) at h
        rw [hrCard,Nat.cast_add,Nat.cast_one] at h
        linarith
      rw [hmass] at hsum
      rw [hscore] at hsco
      refine ⟨x j,d,e,?_,?_⟩
      · unfold rowOK
        rw [hdiv]
        change r<k ∧ 2*x j≤m ∧ 2*d≤m ∧ (e>0→2*(d+1)≤m) ∧
          (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧ a=r*m+x j+t*d+e ∧ x j+t*d+e<m
        exact ⟨hr,hzlo,hd,he,fun h=>False.elim (by omega),fun _=>het,by omega,by omega⟩
      · unfold rowCost; rw [hdiv]
        change cost m p x=F m p (x j)+((t-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (↑d+1)
        linarith
    · have he : T=∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      have ht : t=0 := by rw [he] at hcard; simpa using hcard.symm
      rw [he] at hsum hsco
      simp only [Finset.sum_empty,zero_add] at hsum hsco
      refine ⟨x j,0,0,?_,?_⟩
      · unfold rowOK; rw [hdiv]
        change r<k ∧ 2*x j≤m ∧ 2*0≤m ∧ (0>0→2*(0+1)≤m) ∧
          (t=0→(0:ℕ)=0∧(0:ℕ)=0) ∧ (t>0→0<t) ∧ a=r*m+x j+t*0+0 ∧ x j+t*0+0<m
        simp only [Nat.mul_zero,add_zero]
        exact ⟨hr,hzlo,by omega,by omega,by simp,by omega,by omega,by omega⟩
      · have htt : k-r-1=0 := ht
        simp [rowCost,hdiv,htt,hcost,←hsco]
  · left
    have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hSn
    rw [he] at ha hcost
    have hr : r=k := by simp [r,he]
    simpa [hr] using And.intro ha hcost

theorem candidate_of_minimal {k m a : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : m>0) (hp : 1≤p) (hx : minimal m a p x) :
    candidate p k m a (cost m p x) := by
  rcases low_orientation hp hx with h|h
  · exact Or.inl (low_candidate_of_minimal hm hp hx h)
  · have hc := low_candidate_of_minimal hm hp (complement_minimal hx) h
    rw [cost_complement hx.1.1,Fintype.card_fin] at hc
    exact Or.inr hc

theorem low_candidate_realized {k m a : ℕ} {p c : ℝ} (hp : 1≤p)
    (h : lowCandidate p k m a c) : ∃ x : Fin k→ℕ, feasible m a x ∧ cost m p x=c := by
  classical
  rcases h with ⟨ha,hc⟩|⟨z,d,e,h,hc⟩
  · exact ⟨fun _=>m,⟨fun _=>le_rfl,by simp [ha]⟩,by simp [cost,hc,full_cost m hp]⟩
  let r := a/m
  let t := k-r-1
  change r<k ∧ 2*z≤m ∧ 2*d≤m ∧ (e>0→2*(d+1)≤m) ∧
    (t=0→d=0∧e=0) ∧ (t>0→e<t) ∧ a=r*m+z+t*d+e ∧ z+t*d+e<m at h
  obtain ⟨hr,hz,hd,he,hzero,hpos,ha,_⟩ := h
  have het : e≤t := by
    by_cases h : t=0
    · simp [h,(hzero h).2]
    · exact (hpos (by omega)).le
  let J := Fin r ⊕ Unit ⊕ Fin e ⊕ Fin (t-e)
  let v : J→ℕ := Sum.elim (fun _=>m) (Sum.elim (fun _=>z) (Sum.elim (fun _=>d+1) (fun _=>d)))
  have hJ : Fintype.card (Fin k)=Fintype.card J := by
    simp [J]
    dsimp [t]; omega
  let w := Fintype.equivOfCardEq hJ
  refine ⟨v∘w,⟨?_,?_⟩,?_⟩
  · intro i
    change v (w i)≤m
    generalize w i = b
    rcases b with b|b
    · simp [v]
    rcases b with b|b
    · simp [v]; omega
    rcases b with b|b
    · have := he (Nat.zero_lt_of_lt b.isLt); simp [v]; omega
    · simp [v]; omega
  · change (∑ i,v (w i))=a
    rw [w.sum_comp v]
    simp only [v,J,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,Nat.cast_id]
    have hsum : e*(d+1)+(t-e)*d=t*d+e := by
      rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul]
      have := Nat.mul_le_mul_right d het
      omega
    omega
  · change (∑ i,F m p (v (w i)))=c
    rw [w.sum_comp (fun i:J=>F m p (v i))]
    simp only [v,J,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Fintype.card_unit,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      full_cost m hp,mul_zero,zero_add,one_mul]
    rw [hc]
    unfold rowCost
    change _=F m p z+((t-e:ℕ):ℝ)*F m p d+(e:ℝ)*F m p (↑d+1)
    ring

theorem candidate_realized {k m a : ℕ} {p c : ℝ} (hp : 1≤p) (ha : a≤k*m)
    (h : candidate p k m a c) : ∃ x : Fin k→ℕ, feasible m a x ∧ cost m p x=c := by
  rcases h with h|h
  · exact low_candidate_realized hp h
  · obtain ⟨x,hx,hc⟩ := low_candidate_realized hp h
    have hy := complement_feasible hx
    simp only [Fintype.card_fin] at hy
    rw [show k*m-(k*m-a)=a by omega] at hy
    exact ⟨complement m x,hy,by rw [cost_complement hx.1,hc]⟩

theorem exact_minimum {k m a : ℕ} {p : ℝ} (hm : m>0) (hp : 1≤p)
    (ha : a≤k*m) :
    ∃ c, candidate p k m a c ∧ (∀ d, candidate p k m a d→c≤d) ∧
      (∃ x : Fin k→ℕ, feasible m a x ∧ cost m p x=c) ∧
      ∀ x : Fin k→ℕ, feasible m a x → c≤cost m p x := by
  classical
  have hsum : a≤∑ _ : Fin k,m := by simpa using ha
  obtain ⟨x,hx,_,hs⟩ := trim (Finset.univ : Finset (Fin k)) (fun _=>m) a hsum
  obtain ⟨y,hy⟩ := exists_minimal p (x:=x) ⟨hx,hs⟩
  refine ⟨cost m p y,candidate_of_minimal hm hp hy,?_,⟨y,hy.1,rfl⟩,hy.2.1⟩
  intro d hd
  obtain ⟨v,hv,hdv⟩ := candidate_realized hp ha hd
  exact (hy.2.1 v hv).trans_eq hdv

#print axioms exact_minimum
end SparsePartition.RealPower
