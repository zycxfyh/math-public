import BooleanSupportDescent
import PolynomialBridge
import RationalBridge

/-! Native polynomial bridge candidate for the optional constant and zero
coordinate class. The Boolean descent itself has already been qualified.
This file still requires kernel verification. -/

namespace PositiveQuadratic.ConstantsCandidate
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

structure RawSystem where
  S : RawSupport (ι := ι)
  c : ι → ℚ≥0
  l : ι → ι → ℚ≥0
  q : ι → ι × ι → ℚ≥0
  cne : ∀ i, i ∈ S.C → c i ≠ 0
  lne : ∀ i j, j ∈ S.L i → l i j ≠ 0
  qne : ∀ i p, p ∈ S.Q i → q i p ≠ 0

abbrev Poly (ι : Type u) := MvPolynomial ι ℚ≥0

private theorem add_eq_zero_iff' (p q : Poly ι) :
    p+q=0 ↔ p=0 ∧ q=0 := by
  constructor
  · intro h
    have H (a : ι →₀ ℕ) : p.coeff a=0 ∧ q.coeff a=0 :=
      nnrat_zero_sum_free _ _ (by
        simpa using (congrArg (fun z : Poly ι => z.coeff a) h))
    constructor
    · ext a
      simp [(H a).1]
    · ext a
      simp [(H a).2]
  · rintro ⟨rfl,rfl⟩; simp

private theorem add_ne_zero_iff' (p q:Poly ι) :
    p+q≠0 ↔ p≠0 ∨ q≠0 := by
  change (¬ (p+q=0)) ↔ _
  rw [add_eq_zero_iff',not_and_or]

private theorem sum_ne_zero_iff' {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Poly ι) :
    (∑ a ∈ s, f a) ≠ 0 ↔ ∃ a ∈ s, f a ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simp only [add_ne_zero_iff',ih,Finset.mem_insert]
    constructor
    · rintro (h|⟨b,hb,hf⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,hf⟩
    · rintro ⟨b,hb,hf⟩
      rcases hb with rfl|hb
      · exact Or.inl hf
      · exact Or.inr ⟨b,hb,hf⟩

private theorem sup_nat_pos_iff {α : Type*} (s : Finset α) (f : α → ℕ) :
    0<s.sup f ↔ ∃ a ∈ s, 0<f a := by
  constructor
  · intro h
    by_contra! H
    have hz : s.sup f ≤ 0 := Finset.sup_le (fun a ha => H a ha)
    omega
  · rintro ⟨a,ha,hp⟩
    exact hp.trans_le (Finset.le_sup ha)

private theorem sum_degree_pos_iff {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Poly ι) :
    0<(∑ a ∈ s, f a).totalDegree ↔ ∃ a ∈ s, 0<(f a).totalDegree := by
  rw [degree_sum_no_cancel nnrat_zero_sum_free,sup_nat_pos_iff]

private theorem C_mul_nz (a : ℚ≥0) (ha : a≠0) (p : Poly ι) :
    C a * p ≠ 0 ↔ p ≠ 0 := by
  constructor
  · intro h hp; exact h (by simp [hp])
  · intro hp
    exact mul_ne_zero (by simpa using ha) hp

private theorem C_mul_degree (a : ℚ≥0) (ha : a≠0) (p : Poly ι) :
    (C a*p).totalDegree=p.totalDegree := by
  by_cases hp:p=0
  · simp [hp]
  · rw [totalDegree_mul_of_isDomain (by simpa using ha) hp,totalDegree_C,zero_add]

private theorem product_degree_pos (p q : Poly ι) :
    0<(p*q).totalDegree ↔
      p≠0 ∧ q≠0 ∧ (0<p.totalDegree ∨ 0<q.totalDegree) := by
  by_cases hp:p=0
  · simp [hp]
  by_cases hq:q=0
  · simp [hq]
  rw [totalDegree_mul_of_isDomain hp hq]
  simp [hp,hq,Nat.add_pos_iff_pos_or_pos]

namespace RawSystem
variable (F : RawSystem (ι := ι))

noncomputable def constant (i : ι) : Poly ι :=
  if i ∈ F.S.C then C (F.c i) else 0

noncomputable def step (P : ι → Poly ι) (i : ι) : Poly ι :=
  F.constant i + (∑ j ∈ F.S.L i,C (F.l i j)*P j) +
       (∑ p ∈ F.S.Q i,C (F.q i p)*(P p.1*P p.2))

noncomputable def coordinates : ℕ → ι → Poly ι
  | 0 => X
  | k+1 => F.step (coordinates k)

/-- Identify actual nonzero polynomials and positive degrees with
the corresponding finite sets in the qualified Boolean system. -/
noncomputable def liveOf (_F : RawSystem (ι := ι)) (P : ι → Poly ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => P i ≠ 0)

noncomputable def activeOf (_F : RawSystem (ι := ι)) (P : ι → Poly ι) : Finset ι :=
  Finset.univ.filter (fun i => 0<(P i).totalDegree)

theorem mem_liveOf (P : ι → Poly ι) (i : ι) : i∈F.liveOf P ↔ P i≠0 := by
  classical
  unfold liveOf
  exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem constant_nz (i : ι) : F.constant i ≠ 0 ↔ i ∈ F.S.C := by
  by_cases h:i∈F.S.C
  · simp [constant,h,F.cne i h]
  · simp [constant,h]

theorem constant_degree (i : ι) : (F.constant i).totalDegree=0 := by
  unfold constant
  split_ifs <;> simp

theorem step_liveOf (P : ι → Poly ι) :
    F.liveOf (F.step P) = F.S.nextLive (F.liveOf P) := by
  classical
  ext i
  simp only [mem_liveOf,RawSupport.nextLive,Finset.mem_filter,Finset.mem_univ,true_and,step,
    add_ne_zero_iff',sum_ne_zero_iff',constant_nz]
  constructor
  · rintro ((h|⟨j,hj,hp⟩)|⟨p,hp,hv⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j,hj,(C_mul_nz _ (F.lne i j hj) _).mp hp⟩)
    · have hq := (C_mul_nz _ (F.qne i p hp) _).mp hv
      exact Or.inr (Or.inr ⟨p,hp,fun h=>hq (by simp [h]), fun h=>hq (by simp [h])⟩)
  · rintro (h|⟨j,hj,hv⟩|⟨p,hp,h1,h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨j,hj,(C_mul_nz _ (F.lne i j hj) _).mpr hv⟩)
    · exact Or.inr ⟨p,hp,(C_mul_nz _ (F.qne i p hp) _).mpr (mul_ne_zero h1 h2)⟩

theorem step_activeOf (P : ι → Poly ι) :
    F.activeOf (F.step P) = F.S.nextActive (F.liveOf P) (F.activeOf P) := by
  classical
  ext i
  simp only [activeOf,mem_liveOf,RawSupport.nextActive,Finset.mem_filter,Finset.mem_univ,
    true_and,step,degree_add_no_cancel nnrat_zero_sum_free,constant_degree,zero_max,
    lt_max_iff,sum_degree_pos_iff]
  constructor
  · rintro (⟨j,hj,hv⟩|⟨p,hp,hv⟩)
    · rw [C_mul_degree _ (F.lne i j hj)] at hv
      exact Or.inl ⟨j,hj,fun h=>by simp [h] at hv,hv⟩
    · rw [C_mul_degree _ (F.qne i p hp),product_degree_pos] at hv
      exact Or.inr ⟨p,hp,hv.1,hv.2.1,hv.2.2⟩
  · rintro (⟨j,hj,_,hv⟩|⟨p,hp,h1,h2,hv⟩)
    · exact Or.inl ⟨j,hj,by rwa [C_mul_degree _ (F.lne i j hj)]⟩
    · exact Or.inr ⟨p,hp,by
        rw [C_mul_degree _ (F.qne i p hp),product_degree_pos]
        exact ⟨h1,h2,hv⟩⟩

theorem coordinates_live (k : ℕ) :
    F.liveOf (F.coordinates k)=F.S.live k := by
  classical
  induction k with
  | zero => ext i; simp [mem_liveOf,coordinates,RawSupport.live,evolve,X_ne_zero]
  | succ k ih =>
    rw [coordinates,F.step_liveOf,ih]
    rfl

theorem coordinates_active (k : ℕ) :
    F.activeOf (F.coordinates k)=F.S.active k := by
  classical
  induction k with
  | zero => ext i; simp [activeOf,coordinates,RawSupport.active,totalDegree_X]
  | succ k ih =>
    rw [coordinates,F.step_activeOf,F.coordinates_live,ih]
    rfl

/-- Exact transient bound for the nonzero and positive-degree support of
actual polynomial iterates. This is not yet the eventual degree bound. -/
theorem polynomial_support_stabilization :
    ∃ S D T, D ⊆ S ∧ T ≤ Fintype.card ι-D.card ∧
      ∀ k, T≤k → F.liveOf (F.coordinates k)=S ∧ F.activeOf (F.coordinates k)=D := by
  obtain ⟨S,D,T,hSD,hT,h⟩ := F.S.joint_stabilization
  exact ⟨S,D,T,hSD,hT,fun k hk => by
    rw [F.coordinates_live,F.coordinates_active]
    exact h k hk⟩

end RawSystem
end PositiveQuadratic.ConstantsCandidate
