/- P029 native (2,2) two standard dual-hyperplane orbit stabilizers.
   Uncompiled candidate. The exact native stabilizer orders are proved by
   equivalences, rather than importing finite bit-census cardinalities. -/
import SplitThreeFixedMarkingCount
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
namespace P029.HyperplaneStabilizers
open P029.NativeCriterion P029.SplitRing P029.MarkingOrbits
variable {k : Type*} [Field k]

abbrev M2 (k : Type*) := Matrix (Fin 2) (Fin 2) k
abbrev GL2 (k : Type*) [Field k] := (M2 k)ˣ

def upperT : Submodule k (M2 k) where
  carrier := {h | h 1 0=0}
  zero_mem' := rfl
  add_mem' := by intro a b ha hb; change a 1 0+b 1 0=0; rw [ha,hb,add_zero]
  smul_mem' := by intro r a ha; change r*a 1 0=0; rw [ha,mul_zero]

def traceT : Submodule k (M2 k) where
  carrier := {h | h 0 0+h 1 1=0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a 0 0+a 1 1=0 at ha
    change b 0 0+b 1 1=0 at hb
    change (a 0 0+b 0 0)+(a 1 1+b 1 1)=0
    linear_combination ha+hb
  smul_mem' := by
    intro r a ha
    change a 0 0+a 1 1=0 at ha
    change r*a 0 0+r*a 1 1=0
    rw [← mul_add,ha,mul_zero]

theorem unit_col0_ne_zero (g : GL2 k) :
    ¬ (g.val 0 0=0 ∧ g.val 1 0=0) := by
  intro h
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr g.isUnit
  have he : g.val.mulVec (Pi.single 0 1)=g.val.mulVec 0 := by
    rw [Matrix.mulVec_single_one,Matrix.mulVec_zero]
    ext i
    fin_cases i <;> simp [Matrix.col,h.1,h.2]
  have hz := congrFun (hi he) 0
  simp at hz

theorem unit_row1_ne_zero (g : GL2 k) :
    ¬ (g.val 1 0=0 ∧ g.val 1 1=0) := by
  intro h
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr g.isUnit
  obtain ⟨x,hx⟩ := hs (Pi.single 1 1)
  have he := congrFun hx 1
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,h.1,h.2] at he

theorem upper_diag_nonzero (g : GL2 k) (h : g.val 1 0=0) :
    g.val 0 0≠0 ∧ g.val 1 1≠0 :=
  ⟨fun z=>unit_col0_ne_zero g ⟨z,h⟩,fun z=>unit_row1_ne_zero g ⟨h,z⟩⟩

theorem upper_inverse_one (g : GL2 k) (h : g.val 1 0=0) :
    (g⁻¹).val 1 0=0 := by
  have hn := (upper_diag_nonzero g h).2
  have he : g.val*(g⁻¹).val=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
  have eq := congrFun (congrFun he 1) 0
  simp [Matrix.mul_apply,Fin.sum_univ_two,h] at eq
  simpa [Matrix.GeneralLinearGroup.coe_inv] using eq.resolve_left hn

theorem upper_inverse_iff (g : GL2 k) :
    (g⁻¹).val 1 0=0 ↔ g.val 1 0=0 :=
  ⟨fun h=>by simpa only [inv_inv] using upper_inverse_one g⁻¹ h,upper_inverse_one g⟩

theorem upper_stab_iff (g : LR k 2) :
    g∈SpaceStab (upperT : Submodule k (M2 k)) ↔
      g.1.val 1 0=0 ∧ g.2.val 1 0=0 := by
  classical
  let P := g.1
  let Q := g.2
  let B := P⁻¹
  constructor
  · intro hg
    have e0 : (!![1,0;0,0] : M2 k)∈upperT := by rfl
    have e1 : (!![0,1;0,0] : M2 k)∈upperT := by rfl
    have e2 : (!![0,0;0,1] : M2 k)∈upperT := by rfl
    have h0 := (hg _).mp e0
    have h1 := (hg _).mp e1
    have h2 := (hg _).mp e2
    change (Q.val*(!![1,0;0,0] : M2 k)*B.val) 1 0=0 at h0
    change (Q.val*(!![0,1;0,0] : M2 k)*B.val) 1 0=0 at h1
    change (Q.val*(!![0,0;0,1] : M2 k)*B.val) 1 0=0 at h2
    have eq0 : Q.val 1 0*B.val 0 0=0 := by
      simpa [Matrix.mul_apply,Fin.sum_univ_two] using h0
    have eq1 : Q.val 1 0*B.val 1 0=0 := by
      simpa [Matrix.mul_apply,Fin.sum_univ_two] using h1
    have eq2 : Q.val 1 1*B.val 1 0=0 := by
      simpa [Matrix.mul_apply,Fin.sum_univ_two] using h2
    have hQ : Q.val 1 0=0 := by
      by_contra hn
      exact unit_col0_ne_zero B
        ⟨(mul_eq_zero.mp eq0).resolve_left hn,(mul_eq_zero.mp eq1).resolve_left hn⟩
    have hB : B.val 1 0=0 :=
      (mul_eq_zero.mp eq2).resolve_left (upper_diag_nonzero Q hQ).2
    exact ⟨(upper_inverse_iff P).mp hB,hQ⟩
  · rintro ⟨hP,hQ⟩ h
    have hB := upper_inverse_one P hP
    have nq := (upper_diag_nonzero Q hQ).2
    have nb := (upper_diag_nonzero B hB).1
    change h 1 0=0 ↔ (Q.val*h*B.val) 1 0=0
    have hQ' : Q.val 1 0=0 := hQ
    have hB' : B.val 1 0=0 := hB
    have he : (Q.val*h*B.val) 1 0=Q.val 1 1*h 1 0*B.val 0 0 := by
      simp [Matrix.mul_apply,Fin.sum_univ_two,hQ',hB']
    rw [he]
    constructor
    · intro z; rw [z,mul_zero,zero_mul]
    · intro z
      exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right nb)).resolve_left nq

def UpperGL (k : Type*) [Field k] := {g : GL2 k // g.val 1 0=0}

/-- Diagonal units and one free off-diagonal coordinate parameterize B. -/
noncomputable def upperGL_equiv :
    UpperGL k ≃ (kˣ × kˣ × k) where
  toFun g := (Units.mk0 (g.val.val 0 0) (upper_diag_nonzero g.val g.property).1,
    Units.mk0 (g.val.val 1 1) (upper_diag_nonzero g.val g.property).2,g.val.val 0 1)
  invFun p :=
    let M : M2 k := !![p.1.val,p.2.2;0,p.2.1.val]
    have hM : IsUnit M.det := by
      rw [Matrix.det_fin_two]
      simpa [M] using (p.1*p.2.1).isUnit
    ⟨Matrix.GeneralLinearGroup.mk'' M hM,rfl⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g.property]
  right_inv p := by
    apply Prod.ext
    · apply Units.ext; rfl
    · apply Prod.ext
      · apply Units.ext; rfl
      · rfl

noncomputable def upperStab_equiv :
    SpaceStab (upperT : Submodule k (M2 k)) ≃ UpperGL k × UpperGL k where
  toFun g := (⟨g.val.1,((upper_stab_iff g.val).mp g.property).1⟩,
    ⟨g.val.2,((upper_stab_iff g.val).mp g.property).2⟩)
  invFun pq := ⟨(pq.1.val,pq.2.val),(upper_stab_iff _).mpr ⟨pq.1.property,pq.2.property⟩⟩
  left_inv g := by apply Subtype.ext; rfl
  right_inv pq := by apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem upper_stabilizer_card [Fintype k] :
    Nat.card (SpaceStab (upperT : Submodule k (M2 k))) =
      (Nat.card k^2)*(Nat.card kˣ)^4 := by
  rw [Nat.card_congr upperStab_equiv,Nat.card_prod,Nat.card_congr upperGL_equiv,
    Nat.card_prod,Nat.card_prod]
  ring

/-- The second canonical dual hyperplane is trace zero. Native entrywise
    tests of the annihilator show P⁻¹ Q scalar; no finite search. -/
theorem trace_stab_forces_scalar (g : LR k 2)
    (hg : g∈SpaceStab (traceT : Submodule k (M2 k))) :
    ∃ t : k,t≠0 ∧ (g.1⁻¹).val*g.2.val=t • 1 := by
  let B := (g.1⁻¹).val*g.2.val
  have ht (h : M2 k) (hh : h∈traceT) : Matrix.trace (B*h)=0 := by
    have hz := (hg h).mp hh
    change (g.2.val*h*(g.1⁻¹).val) 0 0+
      (g.2.val*h*(g.1⁻¹).val) 1 1=0 at hz
    have hr : Matrix.trace (g.2.val*h*(g.1⁻¹).val)=0 := by
      simpa [Matrix.trace,Fin.sum_univ_two] using hz
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc] at hr
    exact hr
  have h10 := ht (!![0,1;0,0]) (by change (0:k)+0=0; simp)
  have h01 := ht (!![0,0;1,0]) (by change (0:k)+0=0; simp)
  have hd := ht (!![1,0;0,-1]) (by change (1:k)+(-1)=0; simp)
  have h10' : B 1 0=0 := by
    simpa [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two] using h10
  have h01' : B 0 1=0 := by
    simpa [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two] using h01
  have hd' : B 0 0=B 1 1 := by
    apply sub_eq_zero.mp
    simpa [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg] using hd
  have he : B=B 0 0 • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply,smul_eq_mul,h10',h01',hd']
  refine ⟨B 0 0,?_,he⟩
  intro z
  have hB : IsUnit B := (g.1⁻¹).isUnit.mul g.2.isUnit
  rw [he,z,zero_smul] at hB
  exact not_isUnit_zero hB

theorem trace_stab_of_scalar (g : LR k 2) (t : k) (ht:t≠0)
    (he : (g.1⁻¹).val*g.2.val=t • 1) :
    g∈SpaceStab (traceT : Submodule k (M2 k)) := by
  intro h
  have htrace : Matrix.trace (g.2.val*h*(g.1⁻¹).val)=t*Matrix.trace h := by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,he,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]
  change h 0 0+h 1 1=0 ↔
    (g.2.val*h*(g.1⁻¹).val) 0 0+(g.2.val*h*(g.1⁻¹).val) 1 1=0
  have h0 : Matrix.trace h=h 0 0+h 1 1 := by simp [Matrix.trace,Fin.sum_univ_two]
  have h1 : Matrix.trace (g.2.val*h*(g.1⁻¹).val)=
    (g.2.val*h*(g.1⁻¹).val) 0 0+(g.2.val*h*(g.1⁻¹).val) 1 1 := by simp [Matrix.trace,Fin.sum_univ_two]
  rw [← h0,← h1,htrace]
  constructor
  · intro hz; rw [hz,mul_zero]
  · intro hz; exact (mul_eq_zero.mp hz).resolve_left ht

/-- Q=P times a unique scalar unit; this is the actual native bijection
    of the second stabilizer with GL2 × kˣ. -/
noncomputable def traceStab_equiv :
    SpaceStab (traceT : Submodule k (M2 k)) ≃ GL2 k × kˣ :=
  Equiv.ofBijective
    (fun g=>let w := trace_stab_forces_scalar g.val g.property
      (g.val.1,Units.mk0 (Classical.choose w) (Classical.choose_spec w).1))
    ⟨by
      intro g h he
      have p := congrArg Prod.fst he
      have t := congrArg (fun x : GL2 k × kˣ=>x.2.val) he
      have gh := Classical.choose_spec (trace_stab_forces_scalar g.val g.property)
      have hh := Classical.choose_spec (trace_stab_forces_scalar h.val h.property)
      have eq : (g.val.1⁻¹).val*g.val.2.val=(g.val.1⁻¹).val*h.val.2.val :=
        gh.2.trans ((congrArg (fun a : k=>a • (1 : M2 k)) t).trans
          (hh.2.symm.trans (congrArg (fun p : GL2 k=>(p⁻¹).val*h.val.2.val) p.symm)))
      have eq' : g.val.1⁻¹*g.val.2=g.val.1⁻¹*h.val.2 := Units.ext eq
      exact Subtype.ext (Prod.ext p (mul_left_cancel eq')),
      by
        intro p
        let g : LR k 2 := (p.1,p.1*Matrix.GeneralLinearGroup.scalar (Fin 2) p.2)
        have he : (g.1⁻¹).val*g.2.val=p.2.val • 1 := by
          change (p.1⁻¹).val*(p.1*Matrix.GeneralLinearGroup.scalar (Fin 2) p.2).val=_
          rw [Units.val_mul,← Matrix.mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mul,
            P029.FixedMarkingCount.scalar_matrix_eq_smul]
        let z : SpaceStab (traceT : Submodule k (M2 k)) :=
          ⟨g,trace_stab_of_scalar g p.2.val p.2.ne_zero he⟩
        refine ⟨z,Prod.ext rfl ?_⟩
        apply Units.ext
        have hh := (Classical.choose_spec (trace_stab_forces_scalar z.val z.property)).2
        have hq := hh.symm.trans he
        simpa [Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun hq 0) 0⟩

theorem trace_stabilizer_card [Fintype k] :
    Nat.card (SpaceStab (traceT : Submodule k (M2 k))) =
      Nat.card (GL2 k)*Nat.card kˣ := by
  rw [Nat.card_congr traceStab_equiv,Nat.card_prod]

#print axioms upper_stab_iff
#print axioms upper_stabilizer_card
#print axioms trace_stab_forces_scalar
#print axioms traceStab_equiv
#print axioms trace_stabilizer_card
end P029.HyperplaneStabilizers
