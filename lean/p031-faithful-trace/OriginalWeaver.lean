import WeaverResult
namespace WeaverTrace
universe u
variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
/-- Original paper's faithful condition expressed by the zero annihilator,
    and original maximal Cohen--Macaulay condition by actual local depth. -/
def paperTraceFamily : Set (Submodule R R) :=
  {I | ∃ (N : Type u) (A : AddCommGroup N) (B : Module R N),
    Module.Finite R N ∧ Module.annihilator R N = ⊥ ∧
      IsLocalRing.depth (ModuleCat.of R N) = 1 ∧ I = traceSubmodule R N}

theorem paperTraceFamily_eq_faithfulMCM :
    paperTraceFamily R = faithfulMCMTraceFamily.{u,u} R := by
  ext I
  constructor
  · rintro ⟨N,A,B,hfin,hann,hdepth,rfl⟩
    let := A
    let := B
    exact ⟨N,A,B,hfin,Module.annihilator_eq_bot.mp hann,hdepth,rfl⟩
  · rintro ⟨N,A,B,hfin,hfaith,hdepth,rfl⟩
    let := A
    let := B
    exact ⟨N,A,B,hfin,Module.annihilator_eq_bot.mpr hfaith,hdepth,rfl⟩

theorem original_weaver_question_5_1 (hdim : ringKrullDim R = 1) :
    sInf (paperTraceFamily R) =
      overringConductor R (FractionRing R) (integralClosure R (FractionRing R)) := by
  rw [paperTraceFamily_eq_faithfulMCM]
  exact weaver_question_5_1 R (FractionRing R) hdim

theorem original_conductor_membership (c : R) :
    c ∈ overringConductor R (FractionRing R) (integralClosure R (FractionRing R)) ↔
    ∀ x : integralClosure R (FractionRing R), ∃ r : R,
      algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) c * (x : FractionRing R) :=
  mem_overringConductor_iff R (FractionRing R) _ c

theorem trace_zero_module {M : Type u} [AddCommGroup M] [Module R M] [Subsingleton M] :
    traceSubmodule R M = ⊥ := by
  apply le_antisymm ?_ bot_le
  unfold traceSubmodule
  apply iSup_le
  rintro f _ ⟨x,rfl⟩
  rw [Subsingleton.elim x 0,map_zero]
  exact Submodule.zero_mem _

theorem trace_nonzero_self : traceSubmodule R R = ⊤ := by
  apply le_antisymm le_top
  unfold traceSubmodule
  intro r hr
  exact (le_iSup (fun f : R →ₗ[R] R => LinearMap.range f) LinearMap.id) ⟨r,rfl⟩

theorem trivial_module_not_faithful {M : Type u} [AddCommGroup M] [Module R M] [Subsingleton M] :
    ¬ FaithfulSMul R M := by
  intro h
  let := h
  exact zero_ne_one (FaithfulSMul.eq_of_smul_eq_smul (fun x : M => Subsingleton.elim
     ((0 : R) • x) ((1 : R) • x)))

/-- A lower-bound proof without the nontrivial-module guard is false. -/
theorem zero_module_does_not_contain_self_trace {M : Type u}
    [AddCommGroup M] [Module R M] [Subsingleton M] :
    ¬ traceSubmodule R R ≤ traceSubmodule R M := by
  rw [trace_nonzero_self, trace_zero_module]
  exact not_le_of_gt bot_lt_top

#check original_weaver_question_5_1
#check original_conductor_membership
#print axioms original_weaver_question_5_1
#print axioms original_conductor_membership
#print axioms paperTraceFamily_eq_faithfulMCM
#print axioms zero_module_does_not_contain_self_trace
#print axioms trivial_module_not_faithful
end WeaverTrace

