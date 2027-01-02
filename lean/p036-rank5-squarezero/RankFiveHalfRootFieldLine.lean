import RankFiveHalfRootQuotient
import RankFiveFieldStructural
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! UNCOMPILED. Take scalar extension of the original algebra and of the
actual annihilated line first; only then form its quotient over the closed
field. No identification with independently selected quotient extension. -/
namespace RankFiveHalfRoot
open RankFiveAmbientRank RankFiveFieldEmbedding RankFiveFieldStructural
open RankFiveDimThreeOriginal

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem original_genetic_of_line_after_algebraicClosure
    (m : Mul K V) (ω : V→ₗ[K] K) (e : V)
    (S : Submodule K (LinearMap.ker ω)) (h : Conditions m ω e S)
    (hd : Module.finrank K S≤4) (w : S) (hw : w≠0) (lam : K)
    (he : m e w.val.val=lam • w.val.val)
    (hn : ∀ x∈LinearMap.ker ω,m x w.val.val=0) :
    let L:=AlgebraicClosure K
    let X:=Fin (Module.finrank K V)→L
    ∃ M:Mul L X,∃η:X→ₗ[L] L,∃j:V→ₛₗ[algebraMap K L]X,
      Function.Injective j ∧ Submodule.span L (Set.range j)=⊤ ∧
      Module.finrank L X=Module.finrank K V ∧
      (∀x y,j (m x y)=M (j x) (j y)) ∧
      (∀x,η (j x)=algebraMap K L (ω x)) ∧
      (∃S':Submodule L (LinearMap.ker η),Module.finrank L S'≤Module.finrank K S ∧
        Conditions M η (j e) S') ∧ RankFiveCanonical.CanonicalBasis M η (j e) := by
  let L:=AlgebraicClosure K
  let φ:=algebraMap K L
  let b:=Module.finBasis K V
  let X:=Fin (Module.finrank K V)→L
  let M:Mul L X:=extendedMul φ b m
  let η:X→ₗ[L] L:=extendedWeight φ b ω
  let j:V→ₛₗ[φ]X:=embed φ b
  let S':Submodule L (LinearMap.ker η):=extendedW ω S η φ j
  have hi:Function.Injective j:=embed_injective φ b
  have hs:Submodule.span L (Set.range j)=⊤:=embed_spans φ b
  have hp:∀x y,j (m x y)=M (j x) (j y):=embed_product φ b m
  have hω:∀x,η (j x)=φ (ω x):=embed_weight φ b ω
  have hr:RankAtMostFive M η:=extended_rank φ b m ω (by norm_num) (by norm_num) h.rank
  have hc : Conditions M η (j e) S' :=
    structural_extension m ω e S h M η φ j hs hp hω hr
  have hdim : Module.finrank L S'≤Module.finrank K S := extendedW_dim ω S η φ j hω
  have hw0 : w.val.val≠0 := by
    intro hzero
    apply hw
    apply Subtype.ext; apply Subtype.ext
    exact hzero
  let z : LinearMap.ker η := ⟨j w.val.val,by change η (j w.val.val)=0; rw [hω,show ω w.val.val=0 from w.val.property,map_zero]⟩
  have hzmem : z∈S' := by
    change j w.val.val∈Submodule.span L (Set.range (jW ω S φ j))
    exact Submodule.subset_span ⟨w,rfl⟩
  let w' : S':=⟨z,hzmem⟩
  have hw' : w'≠0 := by
    intro hzero
    have hh : j w.val.val=0 := congrArg (fun t:S'=>t.val.val) hzero
    apply hw0
    apply hi
    simpa using hh
  have he' : M (j e) w'.val.val=φ lam • w'.val.val := by
    change M (j e) (j w.val.val)=φ lam • j w.val.val
    rw [←hp,he,map_smulₛₗ]
  have hn' : ∀ x∈LinearMap.ker η,M x w'.val.val=0 := by
    have hspanKer := kernel_span ω η φ j e h.weight_e hs hω
    have hbase : Set.range (jN ω φ j) ⊆ LinearMap.ker (M.flip w'.val.val) := by
      rintro x ⟨u,rfl⟩
      change M (j u.val) (j w.val.val)=0
      rw [←hp,hn u.val u.property,map_zero]
    intro x hx
    have hh : x∈Submodule.span L (Set.range (jN ω φ j)) := by rw [hspanKer]; exact hx
    exact Submodule.span_le.mpr hbase hh
  have hcanonical := original_genetic_of_line_closed M η (j e) S' hc
    (hdim.trans hd) w' hw' (φ lam) he' hn'
  refine ⟨M,η,j,hi,hs,?_,hp,hω,⟨S',hdim,hc⟩,hcanonical⟩
  simp [X,Module.finrank_fintype_fun_eq_card]

-- #print axioms original_genetic_of_line_after_algebraicClosure
end RankFiveHalfRoot
