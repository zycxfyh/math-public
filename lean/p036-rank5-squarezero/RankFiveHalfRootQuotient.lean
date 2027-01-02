import RankFiveHalfRootFlag
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Module

/-! UNCOMPILED. Actual quotient of a nonassociative algebra by a one-line
ideal, exact descent of old Conditions, and preimage-flag ascent. -/
namespace RankFiveHalfRoot
open RankFiveAmbientRank RankFiveGonshorFlag RankFiveDimThreeOriginal

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def quotientWeight (ω : V→ₗ[K] K) (L : Submodule K V) (hL : L≤LinearMap.ker ω) :
    (V ⧸ L)→ₗ[K] K := L.liftQ ω hL

def quotientMul (m : Mul K V) (L : Submodule K V)
    (hL : ∀ x y, y∈L → m x y∈L) (hc : ∀x y,m x y=m y x) :
    Mul K (V ⧸ L) := by
  let f : V→ₗ[K] (V ⧸ L) →ₗ[K] (V ⧸ L) :=
    { toFun := fun x=>L.liftQ (L.mkQ.comp (m x)) (by
        intro y hy
        change L.mkQ (m x y)=0
        exact (LinearMap.mem_ker.mp (L.ker_mkQ.symm ▸ hL x y hy)))
      map_add' := by
        intro x y
        apply L.linearMap_qext
        ext z
        change L.mkQ (m (x+y) z)=L.mkQ (m x z)+L.mkQ (m y z)
        simp [map_add,LinearMap.add_apply]
      map_smul' := by
        intro a x
        apply L.linearMap_qext
        ext z
        change L.mkQ (m (a • x) z)=a • L.mkQ (m x z)
        simp [map_smul,LinearMap.smul_apply] }
  exact L.liftQ f (by
    intro x hx
    apply L.linearMap_qext
    ext z
    change L.mkQ (m x z)=0
    rw [hc]
    exact LinearMap.mem_ker.mp (L.ker_mkQ.symm ▸ hL z x hx))

@[simp] theorem quotientMul_mkQ (m : Mul K V) (L : Submodule K V)
    (hL : ∀ x y, y∈L → m x y∈L) (hc : ∀x y,m x y=m y x) (x y : V) :
    quotientMul m L hL hc (L.mkQ x) (L.mkQ y)=L.mkQ (m x y) := rfl

@[simp] theorem quotientWeight_mkQ (ω : V→ₗ[K] K) (L : Submodule K V)
    (hL : L≤LinearMap.ker ω) (x : V) :
    quotientWeight ω L hL (L.mkQ x)=ω x := rfl

theorem quotient_pp (m : Mul K V) (L : Submodule K V)
    (hL : ∀ x y, y∈L → m x y∈L) (hc : ∀x y,m x y=m y x) (x : V) (n : ℕ) :
    pp (quotientMul m L hL hc) (L.mkQ x) n=L.mkQ (pp m x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pp_succ,pp_succ,ih,quotientMul_mkQ]

/-- Exact image of a native stable square-zero submodule in the quotient's
weight-zero kernel. Its dimension drops if a nonzero member maps to zero. -/
def imageWeightZero (ω : V→ₗ[K] K) (S : Submodule K (LinearMap.ker ω))
    (L : Submodule K V) (hL : L≤LinearMap.ker ω) :
    S →ₗ[K] LinearMap.ker (quotientWeight ω L hL) :=
  LinearMap.codRestrict _ (L.mkQ.comp ((LinearMap.ker ω).subtype.comp S.subtype))
    (fun w=>by change quotientWeight ω L hL (L.mkQ w.val.val)=0; exact w.val.property)

theorem quotient_conditions [FiniteDimensional K V]
    (m : Mul K V) (ω : V→ₗ[K] K) (e : V)
    (S : Submodule K (LinearMap.ker ω)) (h : Conditions m ω e S)
    (L : Submodule K V) (hL : L≤LinearMap.ker ω)
    (hideal : ∀x y,y∈L→m x y∈L) :
    let η := quotientWeight ω L hL
    let M := quotientMul m L hideal h.comm
    let S' := LinearMap.range (imageWeightZero ω S L hL)
    Conditions M η (L.mkQ e) S' := by
  let η := quotientWeight ω L hL
  let M := quotientMul m L hideal h.comm
  let S' := LinearMap.range (imageWeightZero ω S L hL)
  let q := L.mkQ
  have hq : Function.Surjective q := L.mkQ_surjective
  have hmul (x y : V) : M (q x) (q y)=q (m x y) := rfl
  have hw (x : V) : η (q x)=ω x := rfl
  refine ⟨h.weight_e,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨a,rfl⟩ := hq x
    obtain ⟨b,rfl⟩ := hq y
    rw [hmul,hmul,h.comm]
  · intro x y
    obtain ⟨a,rfl⟩ := hq x
    obtain ⟨b,rfl⟩ := hq y
    rw [hmul,hw,hw,hw,h.baric]
  · rintro ⟨z,w,hwz⟩
    obtain ⟨v,hv⟩ := h.stable w
    refine ⟨⟨imageWeightZero ω S L hL v,⟨v,rfl⟩⟩,?_⟩
    change M (q e) z.val=q v.val.val
    rw [←hwz]
    change M (q e) (q w.val.val)=q v.val.val
    rw [hmul,hv]
  · intro x y
    obtain ⟨a,ha⟩ := hq x.val
    obtain ⟨b,hb⟩ := hq y.val
    have ha0 : ω a=0 := by rw [←hw,ha]; exact x.property
    have hb0 : ω b=0 := by rw [←hw,hb]; exact y.property
    obtain ⟨w,hwr⟩ := h.nsquare ⟨a,ha0⟩ ⟨b,hb0⟩
    refine ⟨⟨imageWeightZero ω S L hL w,⟨w,rfl⟩⟩,?_⟩
    change M x.val y.val=q w.val.val
    rw [←ha,←hb,hmul,hwr]
  · rintro ⟨x,a,ha⟩ ⟨y,b,hb⟩
    change M x.val y.val=0
    rw [←ha,←hb]
    change M (q a.val.val) (q b.val.val)=0
    rw [hmul,h.wsquare,map_zero]
  · intro T ht hc
    let U := T.comap q
    have hu : U=⊤ := h.gen U ht (fun x hx y hy=>by
      change q (m x y)∈T
      rw [←hmul]
      exact hc _ hx _ hy)
    apply top_unique
    intro x _
    obtain ⟨v,rfl⟩ := hq x
    have hv : v∈U := by rw [hu]; exact Submodule.mem_top
    exact hv
  · obtain ⟨r,hr,c,hc⟩ := h.rank
    refine ⟨r,hr,c,?_⟩
    intro x
    obtain ⟨v,rfl⟩ := hq x
    have hh := congrArg q (hc v)
    have hp (n : ℕ) : pp M (q v) n=q (pp m v n) := quotient_pp m L hideal h.comm v n
    change pp M (q v) r + (∑ i∈Finset.range r, (c i * (η (q v))^(r-i)) • pp M (q v) i) = 0
    simp_rw [hp]
    simpa only [map_add,map_sum,map_smul,map_zero,←hw] using hh

theorem image_weightZero_dim_le_three [FiniteDimensional K V]
    (ω : V→ₗ[K] K) (S : Submodule K (LinearMap.ker ω))
    (L : Submodule K V) (hL : L≤LinearMap.ker ω)
    (hd : Module.finrank K S≤4) (w : S) (hw : w≠0) (hwL : w.val.val∈L) :
    Module.finrank K (LinearMap.range (imageWeightZero ω S L hL))≤3 := by
  let f := imageWeightZero ω S L hL
  have hwk : w∈LinearMap.ker f := by
    change f w=0
    apply Subtype.ext
    change L.mkQ w.val.val=0
    exact LinearMap.mem_ker.mp (L.ker_mkQ.symm ▸ hwL)
  have hpos : 0 < Module.finrank K (LinearMap.ker f) := by
    by_contra! hnon
    have hz : Module.finrank K (LinearMap.ker f)=0 := by omega
    have hbot : LinearMap.ker f=⊥ := Submodule.finrank_eq_zero.mp hz
    have hb : w ∈ (⊥ : Submodule K S) := hbot ▸ hwk
    have hzero : w=0 := by simpa only [Submodule.mem_bot] using hb
    exact hw hzero
  have hr := f.finrank_range_add_finrank_ker
  change Module.finrank K (LinearMap.range f)≤3
  omega

theorem original_genetic_of_line_closed [IsAlgClosed K] [CharZero K] [FiniteDimensional K V]
    (m : Mul K V) (ω : V→ₗ[K] K) (e : V)
    (S : Submodule K (LinearMap.ker ω)) (h : Conditions m ω e S)
    (hd : Module.finrank K S≤4)
    (w : S) (hw : w≠0) (lam : K)
    (he : m e w.val.val=lam • w.val.val)
    (hn : ∀ x∈LinearMap.ker ω,m x w.val.val=0) :
    RankFiveCanonical.CanonicalBasis m ω e := by
  let v := w.val.val
  let L := Submodule.span K {v}
  have hv : v≠0 := by
    intro hzero
    apply hw
    apply Subtype.ext; apply Subtype.ext
    exact hzero
  have hL : L≤LinearMap.ker ω := (Submodule.span_singleton_le_iff_mem v (LinearMap.ker ω)).mpr w.val.property
  have hvl : v∈L := Submodule.mem_span_singleton_self v
  have hmain (x : V) : m x v=(ω x*lam) • v := by
    let u:=x-ω x • e
    have hu : u∈LinearMap.ker ω := by
      change ω (x-ω x • e)=0
      simp [map_sub,map_smul,h.weight_e,smul_eq_mul]
    have hx : x=u+ω x • e := by dsimp [u]; abel
    calc
      m x v = m u v+ω x • m e v := by calc
        m x v = m (u+ω x • e) v := congrArg (fun z=>m z v) hx
        _ = _ := by simp [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
      _ = (ω x*lam) • v := by rw [hn u hu,zero_add,he,smul_smul]
  have hideal : ∀x y,y∈L→m x y∈L := by
    intro x y hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul,hmain]
    exact L.smul_mem _ (L.smul_mem _ hvl)
  have hnk : ∀x∈LinearMap.ker ω,∀y∈LinearMap.ker L.mkQ,m x y=0 := by
    intro x hx y hy
    rw [L.ker_mkQ] at hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul,hn x hx,smul_zero]
  let η:=quotientWeight ω L hL
  let M:=quotientMul m L hideal h.comm
  let S' := LinearMap.range (imageWeightZero ω S L hL)
  have hc : Conditions M η (L.mkQ e) S' := quotient_conditions m ω e S h L hL hideal
  have hd' : Module.finrank K S'≤3 :=
    image_weightZero_dim_le_three ω S L hL hd w hw hvl
  have hcb := original_genetic_closed M η (L.mkQ e) S' hc hd'
    (by norm_num) (by norm_num)
  have hf := basis_to_flag M η (L.mkQ e) hcb
  apply RankFiveCanonical.flag_to_basis m ω e
  exact lift_flag_one_line m M ω η e v L.mkQ L.mkQ_surjective
    (fun x y=> (quotientMul_mkQ m L hideal h.comm x y).symm)
    (quotientWeight_mkQ ω L hL) hv L.ker_mkQ
    (fun x hx=> by rw [L.ker_mkQ] at hx ⊢; exact hideal e x hx)
    hnk hf

-- #print axioms quotient_conditions
-- #print axioms image_weightZero_dim_le_three
-- #print axioms original_genetic_of_line_closed
end RankFiveHalfRoot
