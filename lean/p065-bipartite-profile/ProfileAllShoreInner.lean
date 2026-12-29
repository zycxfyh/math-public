import ProfilePureResidual
open scoped BigOperators
namespace SparsePartition.RealPower
noncomputable section

/-- Actual labeled quota vector, split into pure full slots and a
rounded residual. The finite equivalence records the split exactly. -/
def liftedRoundedShape {k : ℕ} (m r t b : ℕ) (x : Fin k→ℕ) : Prop :=
  ∃ e : Fin k ≃ Fin r ⊕ Fin t, ∃ y : Fin t→ℕ,
    x=slotLift m e y ∧ outerRoundedShape b y

lemma lifted_rounded_cost {k m r t b : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hp : 1≤p) (ht : 0<t) (hx : feasible m (r*m+b) x)
    (hr : liftedRoundedShape m r t b x) : cost m p x=generalBalancedScore p m t b := by
  obtain ⟨e,y,rfl,hy⟩ := hr
  have hf := slotLift_residual_feasible e hx
  rw [slotLift_cost,full_cost m hp,mul_zero,zero_add,outer_rounded_cost ht hf hy]

/-- In a low orientation of an interior optimum the residual must be
rounded: a singleton of mass ≥2 admits the strict small-pair exchange,
and the otherwise missing two-slot large-residual case cannot occur. -/
theorem ordinary_inner_low_rounded {k r t m b : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hp : (5:ℝ)/2≤p) (hr : 0<r) (ht : 2≤t)
    (hb : b<m) (hk : r+t=k) (hx : costOnlyMinimal m (r*m+b) p x)
    (hl : lowForm m x) : liftedRoundedShape m r t b x := by
  classical
  have hp1 : 1≤p := by linarith
  obtain ⟨e,y,heq,hy,hly⟩ := ordinary_low_split hm hp1 hb hk hx hl
  refine ⟨e,y,heq,?_⟩
  by_cases h3 : 3≤t
  · rcases outer_shape_no_cutoff hp h3 hm hb.le hy with hround|hsingle
    · exact hround
    · obtain ⟨j,hj,hzero⟩ := hsingle
      have hhalf : 2*b≤m := by simpa [hj] using hly j
      by_cases hbig : 2≤b
      · obtain ⟨i,hi⟩ : ∃ i : Fin t,i≠j := by
          by_contra! H
          have he0 := H ⟨0,by omega⟩
          have he1 := H ⟨1,by omega⟩
          have he : (⟨0,by omega⟩ : Fin t)=⟨1,by omega⟩ := he0.trans he1.symm
          exact (by omega : 0≠1) (congrArg Fin.val he)
        have hstep := small_pair_step_five_halves (m:=m) (x:=0) (y:=b) hp
          (by simpa using hhalf) (by simpa using hbig)
        have H := costOnly_pair hy hi (u:=1) (v:=b-1)
          (by omega) (by omega) (by rw [hzero i hi,hj]; omega)
        rw [hzero i hi,hj] at H
        exact False.elim ((not_lt_of_ge H) (by simpa using hstep))
      · have hd : b/t=0 := Nat.div_eq_of_lt (by omega)
        intro i
        rw [hd]
        by_cases H : i=j
        · subst i
          rw [hj]
          omega
        · exact Or.inl (hzero i H)
  · have ht2 : t=2 := by omega
    subst t
    have hhalf := ordinary_low_mass_le_half_of_capacity hm hp1 hb (by decide : 0<2)
      hk (by omega : 2≤r+1) hx hl
    exact pair_small_ordinary_rounded hp hhalf hy

lemma interior_complement_mass {k r t m b : ℕ}
    (ht : 0<t) (hb : b<m) (hk : r+t=k) :
    (t-1)*m+(m-b)=k*m-(r*m+b) := by
  rw [←hk,Nat.add_mul,Nat.sub_mul]
  have H : m≤t*m := by simpa using Nat.mul_le_mul_right m ht
  omega

/-- The actual ordinary minimum has one of the two lifted rounded
profiles, in the original shore or the genuinely complemented shore. -/
theorem ordinary_inner_two_shapes {k r t m b : ℕ} {p : ℝ} {x : Fin k→ℕ}
    (hm : 0<m) (hp : (5:ℝ)/2≤p) (hr : 0<r) (ht : 2≤t)
    (hb0 : 0<b) (hb : b<m) (hk : r+t=k)
    (hx : costOnlyMinimal m (r*m+b) p x) :
    liftedRoundedShape m r t b x ∨
      liftedRoundedShape m (t-1) (r+1) (m-b) (complement m x) := by
  have hp1 : 1≤p := by linarith
  rcases costOnly_low_orientation hp1 hx with hlo|hlo
  · exact Or.inl (ordinary_inner_low_rounded hm hp hr ht hb hk hx hlo)
  · right
    have H := costOnly_complement hx
    rw [Fintype.card_fin,←interior_complement_mass (by omega : 0<t) hb hk] at H
    exact ordinary_inner_low_rounded hm hp (by omega : 0<t-1) (by omega : 2≤r+1)
      (by omega : m-b<m) (by omega : (t-1)+(r+1)=k) H hlo

/-- Exact all-optimizer fixed proper interior shore; no cutoff and no
size threshold. The complement is part of the original quota semantics. -/
theorem inner_quota_no_cutoff {k r t m b : ℕ} {p : ℝ}
    (hm : 0<m) (hp : (5:ℝ)/2≤p) (hr : 0<r) (ht : 2≤t)
    (hb0 : 0<b) (hb : b<m) (hk : r+t=k) :
    let B := generalBalancedScore p m t b
    let C := generalBalancedScore p m (r+1) (m-b)
    minimumValue p k m (r*m+b)=some (min B C) ∧
      ∀ x : Fin k→ℕ, feasible m (r*m+b) x →
        (costOnlyMinimal m (r*m+b) p x ↔
        (liftedRoundedShape m r t b x ∧ B≤C) ∨
        (liftedRoundedShape m (t-1) (r+1) (m-b) (complement m x) ∧ C≤B)) := by
  dsimp only
  have hp1 : 1≤p := by linarith
  let a := r*m+b
  let B := generalBalancedScore p m t b
  let C := generalBalancedScore p m (r+1) (m-b)
  have hmass := interior_complement_mass (by omega : 0<t) hb hk
  have ha : a≤k*m := by
    rw [←hk,Nat.add_mul]
    dsimp [a]
    have H : m≤t*m := by simpa using Nat.mul_le_mul_right m (show 0<t by omega)
    omega
  have hc (x : Fin k→ℕ) (hx : feasible m a x)
      (hshape : liftedRoundedShape m (t-1) (r+1) (m-b) (complement m x)) :
      cost m p x=C := by
    have hf := complement_feasible hx
    rw [Fintype.card_fin,show a=r*m+b from rfl,←hmass] at hf
    rw [←cost_complement hx.1]
    exact lifted_rounded_cost hp1 (by omega) hf hshape
  obtain ⟨u,_,_,⟨x,hx,hxc⟩,hall⟩ := exact_minimum hm hp1 ha
  have hxopt : costOnlyMinimal m a p x := ⟨hx,by intro y hy; rw [hxc]; exact hall y hy⟩
  obtain ⟨y,hy,hyc⟩ := rounded_residual_realized hp1 (by omega : 0<t) hb hk
  have hUB : u≤B := (hall y hy).trans_eq hyc
  obtain ⟨z,hz,hzc⟩ := rounded_residual_realized (k:=k) (r:=t-1) (t:=r+1) hp1
    (by omega : 0<r+1) (by omega : m-b<m) (by omega)
  rw [hmass] at hz
  have hz' := complement_feasible hz
  rw [Fintype.card_fin,show k*m-(k*m-(r*m+b))=a by dsimp [a]; omega] at hz'
  have hUC : u≤C := by
    have H := hall _ hz'
    rw [cost_complement hz.1,hzc] at H
    exact H
  have hlow : min B C≤u := by
    rcases ordinary_inner_two_shapes hm hp hr ht hb0 hb hk hxopt with h|h
    · rw [←hxc,lifted_rounded_cost hp1 (by omega) hx h]
      exact min_le_left _ _
    · rw [←hxc,hc x hx h]
      exact min_le_right _ _
  have he : u=min B C := le_antisymm (le_min hUB hUC) hlow
  have hv := (costOnly_minimum_iff hm hp1 hx).mp hxopt
  rw [hxc,he] at hv
  refine ⟨hv,?_⟩
  intro w hw
  constructor
  · intro hopt
    have hval := Option.some.inj (hv.symm.trans ((costOnly_minimum_iff hm hp1 hw).mp hopt))
    rcases ordinary_inner_two_shapes hm hp hr ht hb0 hb hk hopt with h|h
    · refine Or.inl ⟨h,?_⟩
      rw [lifted_rounded_cost hp1 (by omega) hw h] at hval
      rw [←hval]
      exact min_le_right _ _
    · refine Or.inr ⟨h,?_⟩
      rw [hc w hw h] at hval
      change C≤B
      rw [←hval]
      exact min_le_left _ _
  · intro h
    apply (costOnly_minimum_iff hm hp1 hw).mpr
    rcases h with ⟨h,hBC⟩|⟨h,hCB⟩
    · rw [lifted_rounded_cost hp1 (by omega) hw h]
      exact hv.trans (congrArg some (min_eq_left hBC))
    · rw [hc w hw h]
      exact hv.trans (congrArg some (min_eq_right hCB))

#print axioms lifted_rounded_cost
#print axioms ordinary_inner_low_rounded
#print axioms ordinary_inner_two_shapes
#print axioms inner_quota_no_cutoff
end
end SparsePartition.RealPower
