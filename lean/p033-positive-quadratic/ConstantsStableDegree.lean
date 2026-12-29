import ConstantsPolynomialSupport
import GraphCriterion

/-! Eventual live-bonus graph: only monomials with surviving factors
contribute, and a quadratic monomial with one constant factor is a
linear dependency on its active factor. Static candidate; no new
kernel run has yet checked this file. -/
namespace PositiveQuadratic.ConstantsCandidate
open MvPolynomial
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

namespace RawSupport
variable (R : RawSupport (ι := ι))

noncomputable def liveLinear (S D : Finset ι) (i : ↥D) : Finset ↥D := by
  classical
  exact Finset.univ.filter fun j =>
    j.val ∈ R.L i.val ∨
    (∃ p ∈ R.Q i.val, p.1=j.val ∧ p.2∈S ∧ p.2∉D) ∨
    (∃ p ∈ R.Q i.val, p.2=j.val ∧ p.1∈S ∧ p.1∉D)

noncomputable def liveQuadratic (D : Finset ι) (i : ↥D) : Finset (↥D × ↥D) :=
  Finset.univ.filter fun p => (p.1.val,p.2.val) ∈ R.Q i.val

noncomputable def liveSupport (S D : Finset ι) (hDS : D ⊆ S)
    (hfix : R.nextActive S D=D) : Support (ι := ↥D) where
  L := R.liveLinear S D
  Q := R.liveQuadratic D
  nonempty := by
    classical
    intro i
    have hi:i.val∈R.nextActive S D := by rw [hfix];exact i.property
    simp only [nextActive,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    rcases hi with ⟨j,hj,hs,hd⟩|⟨p,hp,h1,h2,ha|ha⟩
    · exact Or.inl ⟨⟨j,hd⟩,by simp [liveLinear,hj]⟩
    · by_cases hb:p.2∈D
      · exact Or.inr ⟨(⟨p.1,ha⟩,⟨p.2,hb⟩),by simp [liveQuadratic,hp]⟩
      · exact Or.inl ⟨⟨p.1,ha⟩,by
          simp only [liveLinear,Finset.mem_filter,Finset.mem_univ,true_and]
          exact Or.inr (Or.inl ⟨p,hp,rfl,h2,hb⟩)⟩
    · by_cases hb:p.1∈D
      · exact Or.inr ⟨(⟨p.1,hb⟩,⟨p.2,ha⟩),by simp [liveQuadratic,hp]⟩
      · exact Or.inl ⟨⟨p.2,ha⟩,by
          simp only [liveLinear,Finset.mem_filter,Finset.mem_univ,true_and]
          exact Or.inr (Or.inr ⟨p,hp,rfl,h1,hb⟩)⟩

end RawSupport

namespace RawSystem
variable (F : RawSystem (ι := ι))

private theorem scaled_mul_degree (a : ℚ≥0) (ha : a≠0) (p : Poly ι) :
    (C a*p).totalDegree=p.totalDegree := by
  by_cases hp:p=0
  · simp [hp]
  · rw [totalDegree_mul_of_isDomain (by simpa using ha) hp,totalDegree_C,zero_add]

theorem all_step_degree (P : ι → Poly ι) (B : ℕ)
    (hB : ∀ i, (P i).totalDegree≤B) (i : ι) :
    (F.step P i).totalDegree≤2*B := by
  rw [step,degree_add_no_cancel nnrat_zero_sum_free,degree_add_no_cancel nnrat_zero_sum_free,
    F.constant_degree,zero_max,degree_sum_no_cancel nnrat_zero_sum_free,
    degree_sum_no_cancel nnrat_zero_sum_free]
  apply max_le
  · apply Finset.sup_le
    intro j hj
    rw [scaled_mul_degree _ (F.lne i j hj)]
    have h:=hB j
    omega
  · apply Finset.sup_le
    intro p hp
    rw [scaled_mul_degree _ (F.qne i p hp)]
    have h:=totalDegree_mul (P p.1) (P p.2)
    have h1:=hB p.1
    have h2:=hB p.2
    omega

theorem transient_bound (k : ℕ) (i : ι) :
    (F.coordinates k i).totalDegree≤2^k := by
  induction k generalizing i with
  | zero => simp [coordinates,totalDegree_X]
  | succ k ih =>
    rw [coordinates,pow_succ]
    exact (F.all_step_degree _ _ ih i).trans_eq (Nat.mul_comm _ _)

set_option maxHeartbeats 900000 in
private theorem step_active_degree_exact
    (S D : Finset ι) (hDS:D⊆S) (hfix:F.S.nextActive S D=D)
    (P : ι → Poly ι) (hS:F.liveOf P=S) (hD:F.activeOf P=D) (i : ↥D) :
    (F.step P i.val).totalDegree =
      (F.S.liveSupport S D hDS hfix).step (fun j=>(P j.val).totalDegree) i := by
  classical
  have liveNz (j : ι) : j∈S ↔ P j≠0 := by
    rw [← hS]; simp [liveOf]
  have activePos (j : ι) : j∈D ↔ 0<(P j).totalDegree := by
    rw [← hD]; simp [activeOf]
  have inactiveZero (j : ι) (hj:j∉D) : (P j).totalDegree=0 :=
    Nat.eq_zero_of_not_pos (fun h => hj ((activePos j).mpr h))
  let C := F.S.liveSupport S D hDS hfix
  let d : ↥D→ℕ := fun j=>(P j.val).totalDegree
  have rawFormula :
      (F.step P i.val).totalDegree =
      max ((F.S.L i.val).sup (fun j=>(P j).totalDegree))
          ((F.S.Q i.val).sup (fun p=>(P p.1*P p.2).totalDegree)) := by
    rw [step,degree_add_no_cancel nnrat_zero_sum_free,degree_add_no_cancel nnrat_zero_sum_free,
      F.constant_degree,zero_max,degree_sum_no_cancel nnrat_zero_sum_free,
      degree_sum_no_cancel nnrat_zero_sum_free]
    congr 1
    · apply Finset.sup_congr rfl
      intro j hj; exact scaled_mul_degree _ (F.lne i.val j hj) _
    · apply Finset.sup_congr rfl
      intro p hp; exact scaled_mul_degree _ (F.qne i.val p hp) _
  rw [rawFormula]
  change _ = C.step d i
  apply le_antisymm
  · apply max_le
    · apply Finset.sup_le
      intro j hj
      by_cases hd:j∈D
      · exact C.linear_le_step d (show (⟨j,hd⟩ : ↥D)∈C.L i from by
          simp [C,RawSupport.liveSupport,RawSupport.liveLinear,hj])
      · simp [inactiveZero j hd]
    · apply Finset.sup_le
      intro p hp
      by_cases hs1:p.1∈S
      · by_cases hs2:p.2∈S
        · rw [totalDegree_mul_of_isDomain ((liveNz _).mp hs1) ((liveNz _).mp hs2)]
          by_cases h1:p.1∈D
          · by_cases h2:p.2∈D
            · exact C.quadratic_le_step d (show ((⟨p.1,h1⟩ : ↥D),⟨p.2,h2⟩)∈C.Q i from by
                simp [C,RawSupport.liveSupport,RawSupport.liveQuadratic,hp])
            · rw [inactiveZero _ h2,add_zero]
              apply C.linear_le_step d (show (⟨p.1,h1⟩ : ↥D)∈C.L i from ?_)
              simp only [C,RawSupport.liveSupport,RawSupport.liveLinear,Finset.mem_filter,
                Finset.mem_univ,true_and]
              exact Or.inr (Or.inl ⟨p,hp,rfl,hs2,h2⟩)
          · by_cases h2:p.2∈D
            · rw [inactiveZero _ h1,zero_add]
              apply C.linear_le_step d (show (⟨p.2,h2⟩ : ↥D)∈C.L i from ?_)
              simp only [C,RawSupport.liveSupport,RawSupport.liveLinear,Finset.mem_filter,
                Finset.mem_univ,true_and]
              exact Or.inr (Or.inr ⟨p,hp,rfl,hs1,h1⟩)
            · simp [inactiveZero _ h1,inactiveZero _ h2]
        · have hz:P p.2=0 := by by_contra hn; exact hs2 ((liveNz _).mpr hn)
          simp [hz]
      · have hz:P p.1=0 := by by_contra hn; exact hs1 ((liveNz _).mpr hn)
        simp [hz]
  · unfold Support.step
    apply max_le
    · apply Finset.sup_le
      intro j hj
      simp only [C,RawSupport.liveSupport,RawSupport.liveLinear,Finset.mem_filter,
        Finset.mem_univ,true_and] at hj
      rcases hj with hj|⟨p,hp,he,hs,hd⟩|⟨p,hp,he,hs,hd⟩
      · exact (Finset.le_sup (f:=fun x=>(P x).totalDegree) hj).trans (le_max_left _ _)
      · have heS:j.val∈S := hDS j.property
        have hprod := totalDegree_mul_of_isDomain
          ((liveNz _).mp (he.symm ▸ heS)) ((liveNz _).mp hs)
        rw [inactiveZero _ hd,add_zero] at hprod
        have H : (P j.val).totalDegree≤(P p.1*P p.2).totalDegree := by
          rw [←he,hprod]
        exact (H.trans (Finset.le_sup (f:=fun p : ι×ι =>(P p.1*P p.2).totalDegree) hp)).trans (le_max_right _ _)
      · have heS:j.val∈S := hDS j.property
        have hprod := totalDegree_mul_of_isDomain
          ((liveNz _).mp hs) ((liveNz _).mp (he.symm ▸ heS))
        rw [inactiveZero _ hd,zero_add] at hprod
        have H : (P j.val).totalDegree≤(P p.1*P p.2).totalDegree := by
          rw [←he,hprod]
        exact (H.trans (Finset.le_sup (f:=fun p : ι×ι =>(P p.1*P p.2).totalDegree) hp)).trans (le_max_right _ _)
    · apply Finset.sup_le
      intro p hp
      have hq : (p.1.val,p.2.val)∈F.S.Q i.val := by
        simpa [C,RawSupport.liveSupport,RawSupport.liveQuadratic] using hp
      have he : (P p.1.val*P p.2.val).totalDegree=(P p.1.val).totalDegree+(P p.2.val).totalDegree :=
        totalDegree_mul_of_isDomain ((liveNz _).mp (hDS p.1.property)) ((liveNz _).mp (hDS p.2.property))
      change (P p.1.val).totalDegree+(P p.2.val).totalDegree≤_
      rw [←he]
      have hsup := Finset.le_sup (f:=fun q : ι×ι => (P q.1*P q.2).totalDegree) hq
      change (P p.1.val*P p.2.val).totalDegree≤
          (F.S.Q i.val).sup (fun q : ι×ι =>(P q.1*P q.2).totalDegree) at hsup
      exact hsup.trans (le_max_right _ _)


/-- The all-ones recurrence of the live graph is dominated by the
actual degree vector at the stable time. Conversely, the stable
transient costs only a common factor 2^T. -/
theorem stable_comparison
    (S D : Finset ι) (T : ℕ) (hDS:D⊆S) (hfix:F.S.nextActive S D=D)
    (h : ∀ k, T≤k → F.S.live k=S ∧ F.S.active k=D) :
    let C := F.S.liveSupport S D hDS hfix
    (∀ k i, C.degrees k i ≤ (F.coordinates (T+k) i.val).totalDegree) ∧
    (∀ k i, (F.coordinates (T+k) i.val).totalDegree ≤ 2^T*C.degrees k i) := by
  classical
  let C := F.S.liveSupport S D hDS hfix
  let d (k : ℕ) (i : ↥D) := (F.coordinates (T+k) i.val).totalDegree
  have hs (k : ℕ) : F.liveOf (F.coordinates (T+k))=S :=
    (F.coordinates_live _).trans (h _ (by omega)).1
  have hd (k : ℕ) : F.activeOf (F.coordinates (T+k))=D :=
    (F.coordinates_active _).trans (h _ (by omega)).2
  have hstep (k : ℕ) : d (k+1)=C.step (d k) := by
    funext i
    change (F.coordinates (T+(k+1)) i.val).totalDegree=C.step (d k) i
    rw [Nat.add_succ,coordinates]
    exact F.step_active_degree_exact S D hDS hfix _ (hs k) (hd k) i
  have hlo : ∀ k i, C.degrees k i≤d k i := by
    intro k
    induction k with
    | zero =>
      intro i
      have H : i.val∈F.activeOf (F.coordinates T) := by
        rw [show F.activeOf (F.coordinates T)=D by simpa using hd 0]
        exact i.property
      have H' : 0<(F.coordinates T i.val).totalDegree := (Finset.mem_filter.mp H).2
      simpa [d,Support.degrees] using (Nat.succ_le_of_lt H')
    | succ k ih =>
      rw [hstep,Support.degrees]
      exact C.step_mono ih
  have hhi : ∀ k i,d k i≤2^T*C.degrees k i := by
    intro k
    induction k with
    | zero =>
      intro i
      simpa [d,Support.degrees] using F.transient_bound T i.val
    | succ k ih =>
      intro i
      rw [hstep,Support.degrees]
      apply (C.step_le_of_constraints (d:=d k) (b:=fun j=>2^T*C.step (C.degrees k) j)
        (fun a b hb => (ih b).trans (Nat.mul_le_mul_left _ (C.linear_le_step _ hb))) ?_) i
      intro a p hp
      calc
        _ ≤ 2^T*C.degrees k p.1+2^T*C.degrees k p.2 := add_le_add (ih _) (ih _)
        _ = 2^T*(C.degrees k p.1+C.degrees k p.2) := by rw [Nat.mul_add]
        _ ≤ _ := Nat.mul_le_mul_left _ (C.quadratic_le_step _ hp)
  exact ⟨hlo,hhi⟩

theorem stable_bounded_iff
    (S D : Finset ι) (T : ℕ) (hDS:D⊆S) (hfix:F.S.nextActive S D=D)
    (h : ∀ k, T≤k → F.S.live k=S ∧ F.S.active k=D) :
    (∃ B, ∀ k i, (F.coordinates k i).totalDegree≤B) ↔
      (F.S.liveSupport S D hDS hfix).noQuadraticCycle := by
  let C := F.S.liveSupport S D hDS hfix
  obtain ⟨hlo,hhi⟩ := F.stable_comparison S D T hDS hfix h
  change _ ↔ C.noQuadraticCycle
  constructor
  · rintro ⟨B,hB⟩
    exact C.bounded_iff_noQuadraticCycle.mp ⟨B,fun k i=>(hlo k i).trans (hB _ _)⟩
  · intro hc
    obtain ⟨B,hB⟩:= C.bounded_iff_noQuadraticCycle.mpr hc
    refine ⟨max (2^T) (2^T*B),?_⟩
    intro k i
    by_cases hk:k<T
    · exact (F.transient_bound k i).trans
        ((Nat.pow_le_pow_right (by decide) (by omega : k≤T)).trans (le_max_left _ _))
    · have ht : T≤k := by omega
      by_cases hi:i∈D
      · obtain he := hhi (k-T) (⟨i,hi⟩ : ↥D)
        have hsum : T+(k-T)=k := by omega
        rw [hsum] at he
        exact he.trans ((Nat.mul_le_mul_left _ (hB _ _)).trans (le_max_right _ _))
      · have hD : F.activeOf (F.coordinates k)=D :=
          (F.coordinates_active _).trans (h k ht).2
        have hz : ¬0<(F.coordinates k i).totalDegree := by
          intro hp
          apply hi
          rw [← hD]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
        simp [Nat.eq_zero_of_not_pos hz]

theorem bounded_dimension_upper
    (hb : ∃ B,∀ k i,(F.coordinates k i).totalDegree≤B) :
    ∀ k i,(F.coordinates k i).totalDegree≤2^(Fintype.card ι-1) := by
  obtain ⟨S,D,T,hDS,hT,h⟩ := F.S.joint_stabilization
  have hfix : F.S.nextActive S D=D := by
    have h0 := h T (le_refl _)
    have h1 := h (T+1) (by omega)
    calc
      _ = F.S.active (T+1) := by rw [RawSupport.active,h0.1,h0.2]
      _ = _ := h1.2
  let C := F.S.liveSupport S D hDS hfix
  obtain ⟨hlo,hhi⟩ := F.stable_comparison S D T hDS hfix h
  obtain ⟨B,hB⟩ := hb
  have hC : ∃ B,∀ k i,C.degrees k i≤B :=
    ⟨B,fun k i=>(hlo k i).trans (hB _ _)⟩
  have hd := C.bounded_degree_sharp_upper hC
  intro k i
  by_cases hk:k<T
  · have he:k≤Fintype.card ι-1:=by omega
    exact (F.transient_bound k i).trans (Nat.pow_le_pow_right (by decide) he)
  · have ht : T≤k := by omega
    by_cases hi:i∈D
    · have hp : 0<D.card := Finset.card_pos.mpr ⟨i,hi⟩
      have hT' : T≤Fintype.card ι-D.card := hT
      have hcD : D.card≤Fintype.card ι := by
        simpa using Finset.card_le_card (Finset.subset_univ D)
      have he := hhi (k-T) (⟨i,hi⟩ : ↥D)
      rw [show T+(k-T)=k by omega] at he
      calc
        _ ≤ 2^T*C.degrees (k-T) ⟨i,hi⟩ := he
        _ ≤ 2^T*2^(Fintype.card (↥D)-1) := Nat.mul_le_mul_left _ (hd _ _)
        _ = 2^(T+(D.card-1)) := by rw [Fintype.card_coe, pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    · have hD : F.activeOf (F.coordinates k)=D :=
        (F.coordinates_active _).trans (h k ht).2
      have hz : ¬0<(F.coordinates k i).totalDegree := by
        intro hp
        apply hi
        rw [← hD]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
      simp [Nat.eq_zero_of_not_pos hz]


end RawSystem
end PositiveQuadratic.ConstantsCandidate
