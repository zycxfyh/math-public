import P036F3PointwiseSide
/- UNCOMPILED. On the common invariant kernel, use T,A directly instead
   of nested shifted U,V quotient constructions. -/
namespace P036F3PointwiseSound
open P036F3PointwiseCert
variable {R : Type*} [Ring R] [Algebra F R]

theorem two_eq_neg_one (R : Type*) [Ring R] [Algebra F R] : (2:R)=-1 := by
  calc (2:R)=3-1 := by norm_num
       _ = -1 := by rw [char_three R]; simp

theorem eval_quad (X : R) (p0 p1 : F) :
    ev X (Ppoly p0 p1) = X*X+sc p1*X+sc p0 := by
  simp only [Ppoly, ev, map_one, mul_zero, add_zero, mul_one, mul_add]
  rw [scalar_move p1 X]
  abel

theorem kernel_relations (p0 p1 : F) (T A : R)
    (hp : ev (T+A) (Ppoly p0 p1)=0) (hm : ev (T-A) (Ppoly p0 p1)=0) :
    T*A+A*T+sc p1*A=0 ∧ T*T+A*A+sc p1*T+sc p0=0 := by
  let C : R := sc p1
  let c : R := sc p0
  have hp' : T*T+T*A+A*T+A*A+C*T+C*A+c=0 := by
    rw [eval_quad] at hp
    calc
      _ = (T+A)*(T+A)+C*(T+A)+c := by noncomm_ring
      _ = 0 := hp
  have hm' : T*T-T*A-A*T+A*A+C*T-C*A+c=0 := by
    rw [eval_quad] at hm
    calc
      _ = (T-A)*(T-A)+C*(T-A)+c := by noncomm_ring
      _ = 0 := hm
  have htwo : (2:R)=-1 := two_eq_neg_one R
  constructor
  · apply neg_eq_zero.mp
    calc
      -(T*A+A*T+C*A)=(2:R)*(T*A+A*T+C*A) := by rw [htwo, neg_one_mul]
      _ = (T*T+T*A+A*T+A*A+C*T+C*A+c) -
          (T*T-T*A-A*T+A*A+C*T-C*A+c) := by noncomm_ring
      _ = 0 := by rw [hp',hm',sub_zero]
  · apply neg_eq_zero.mp
    calc
      -(T*T+A*A+C*T+c)=(2:R)*(T*T+A*A+C*T+c) := by rw [htwo,neg_one_mul]
      _ = (T*T+T*A+A*T+A*A+C*T+C*A+c) +
          (T*T-T*A-A*T+A*A+C*T-C*A+c) := by noncomm_ring
      _ = 0 := by rw [hp',hm',add_zero]

theorem kernel_pair_identities (p0 p1 : F) (T A : R)
    (hp : ev (T+A) (Ppoly p0 p1)=0) (hm : ev (T-A) (Ppoly p0 p1)=0)
    (hzero : ev T (Ppoly p0 p1)*(1-T*T)=0) :
    let S := (sc p1:R)-T
    A*S=(-S)*A ∧ A*A=sc (p1*p1-p0)-S*S ∧
    ev S (fpoly p0 p1)=0 ∧
    ep S A (BP p0 p1)=(T-A)*(T+A) ∧
    ep S (-A) (BP p0 p1)=(T+A)*(T-A) := by
  let C : R := sc p1
  let c : R := sc p0
  let S := C-T
  have hTC : T*C=C*T := scalar_move p1 T
  have hAC : A*C=C*A := scalar_move p1 A
  have hSC : S*C=C*S := scalar_move p1 S
  have htwo : (2:R)=-1 := two_eq_neg_one R
  obtain ⟨hanti,hquad⟩ := kernel_relations p0 p1 T A hp hm
  have hAT : A*T=-(T*A+C*A) := by
    change T*A+A*T+C*A=0 at hanti
    calc A*T=(T*A+A*T+C*A)-(T*A+C*A) := by abel
         _ = _ := by rw [hanti,zero_sub]
  have hAA : A*A=-(T*T+C*T+c) := by
    change T*T+A*A+C*T+c=0 at hquad
    calc A*A=(T*T+A*A+C*T+c)-(T*T+C*T+c) := by abel
         _ = _ := by rw [hquad,zero_sub]
  have ha : A*S=(-S)*A := by
    change A*(C-T)=(-(C-T))*A
    rw [mul_sub,hAC,hAT]
    calc
      C*A- -(T*A+C*A)=(2:R)*(C*A)+T*A := by noncomm_ring
      _ = _ := by rw [htwo,neg_one_mul]; noncomm_ring
  have hs : A*A=sc (p1*p1-p0)-S*S := by
    rw [hAA]
    change _ = (algebraMap F R) (p1*p1-p0)-S*S
    rw [map_sub,map_mul]
    change -(T*T+C*T+c) = C*C-c-(C-T)*(C-T)
    calc
      -(T*T+C*T+c)= -T*T+(2:R)*(C*T)-c := by rw [htwo,neg_one_mul]; noncomm_ring
      _ = C*C-c-(C*C-C*T-T*C+T*T) := by rw [hTC]; noncomm_ring
      _ = _ := by noncomm_ring
  have hf : ev S (fpoly p0 p1)=0 := by
    have harg : ev S [p1,2] = T := by
      have h : (2:F)=-1 := by decide
      simp [ev,h,S,C] <;> noncomm_ring
    rw [fpoly,ev_mul,ev_comp,ev_sub,ev_mul,harg]
    simpa [ev] using hzero
  have hbase : ev S (BP p0 p1).1 = c+C*S-S*S := by
    have h : (2:F)=-1 := by decide
    simp only [BP,ev,h,map_zero,map_one,map_neg,mul_zero,add_zero,mul_neg,mul_one]
    rw [mul_add,hSC]
    noncomm_ring
  have hbase' : c+C*S-S*S=T*T-A*A := by
    change c+C*(C-T)-(C-T)*(C-T)=T*T-A*A
    rw [hAA]
    calc
      c+C*(C-T)-(C-T)*(C-T) =
          c+C*(C-T)-(C*C-C*T-T*C+T*T) := by noncomm_ring
      _ = c+C*T-T*T := by rw [hTC]; noncomm_ring
      _ = c+C*T+(2:R)*(T*T) := by rw [htwo,neg_one_mul]; noncomm_ring
      _ = _ := by noncomm_ring
  have hcross : T*A-A*T=S*A := by
    change T*A-A*T=(C-T)*A
    rw [hAT]
    calc T*A- -(T*A+C*A)=(2:R)*(T*A)+C*A := by noncomm_ring
         _ = _ := by rw [htwo,neg_one_mul]; noncomm_ring
  have htail : ev S (BP p0 p1).2 = S := by simp [BP,ev]
  have hplus : ep S A (BP p0 p1)=(T-A)*(T+A) := by
    rw [ep,hbase,hbase',htail,← hcross]
    noncomm_ring
  have hminus : ep S (-A) (BP p0 p1)=(T+A)*(T-A) := by
    rw [ep,hbase,hbase',htail,mul_neg,← hcross]
    noncomm_ring
  exact ⟨ha,hs,hf,hplus,hminus⟩

theorem kernel_both (r : Row) (h : good r=true) (T A : R)
    (hp : ev (T+A) (Ppoly r.p0 r.p1)=0)
    (hm : ev (T-A) (Ppoly r.p0 r.p1)=0)
    (hzero : ev T (Ppoly r.p0 r.p1)*(1-T*T)=0) :
    ev ((T-A)*(T+A)) r.K=0 ∧ ev ((T+A)*(T-A)) r.K=0 := by
  obtain ⟨ha,hs,hf,hpos,hneg⟩ := kernel_pair_identities r.p0 r.p1 T A hp hm hzero
  constructor
  · rw [← hpos]
    exact kernel_annihilator r h _ _ ha hs hf
  · rw [← hneg]
    exact kernel_annihilator_minus r h _ _ ha hs hf

end P036F3PointwiseSound
