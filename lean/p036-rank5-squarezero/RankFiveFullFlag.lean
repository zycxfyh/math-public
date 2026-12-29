import RankFiveCommonEigenline
import Mathlib.LinearAlgebra.Span.Basic
import Lean.Elab.Tactic.Omega

namespace RankFiveFullFlag
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveCommonEigenline
universe u v v'
variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]
variable {U : Type v'} [AddCommGroup U] [Module K U]

/-- A finite ascending full flag. Each successive subspace is obtained
by adjoining a single genuinely new vector. This is stronger than a
mere chain of invariant subspaces: there are no skipped dimensions. -/
def HasFlag (A B : Module.End K V) : Prop :=
  ∃ n : ℕ, ∃ F : ℕ→Submodule K V,
    F 0=⊥ ∧ F n=⊤ ∧
    (∀i<n,∃w : V,w∉F i ∧ F (i+1)=F i ⊔ Submodule.span K {w}) ∧
    (∀i≤n,∀w∈F i,B w∈F i) ∧
    (∀i<n,∀w∈F (i+1),A w∈F i)

theorem comap_span_step (f : V→ₗ[K] U) (T : Submodule K U) (x : V) :
    (T⊔Submodule.span K {f x}).comap f =
      T.comap f⊔Submodule.span K {x} := by
  ext y
  constructor
  · intro hy
    change f y ∈ T⊔Submodule.span K {f x} at hy
    obtain ⟨t,ht,z,hz,hadd⟩:=Submodule.mem_sup.mp hy
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hz
    have hmem : y-c • x ∈ T.comap f := by
      change f (y-c • x)∈T
      rw [map_sub,map_smul,←hadd]
      simpa using ht
    exact Submodule.mem_sup.mpr
      ⟨y-c • x,hmem,c • x,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,sub_add_cancel _ _⟩
  · intro hy
    obtain ⟨t,ht,z,hz,hadd⟩:=Submodule.mem_sup.mp hy
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hz
    change f y∈T⊔Submodule.span K {f x}
    rw [←hadd,map_add,map_smul]
    exact Submodule.mem_sup.mpr
      ⟨f t,ht,c • f x,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,rfl⟩

theorem span_eigenline_stable (A B : Module.End K V) (w : V) (lam : K)
    (hAw : A w=0) (hBw : B w=lam • w) :
    Stable A B (Submodule.span K {w}) := by
  constructor
  · intro x hx
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hx
    simp [hAw]
  · intro x hx
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hx
    rw [map_smul,hBw,smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨c*lam,rfl⟩

theorem span_eigenline_killed (A : Module.End K V) (w : V) (hAw : A w=0) :
    ∀x∈Submodule.span K {w},A x=0 := by
  intro x hx
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hx
  simp [hAw]

/-- Lift an actual full flag on the native quotient by a common eigenline.
The bottom step is the line itself; every later step has an explicit
new representative of the quotient's added basis vector. -/
theorem lift_eigenline_flag (A B : Module.End K V) (w : V) (hw : w≠0)
    (lam : K) (hAw : A w=0) (hBw : B w=lam • w)
    (h : let S:=Submodule.span K {w}
         let hs:=span_eigenline_stable A B w lam hAw hBw
         HasFlag (qEnd A S hs.1) (qEnd B S hs.2)) :
    HasFlag A B := by
  let S:=Submodule.span K {w}
  let hs : Stable A B S := span_eigenline_stable A B w lam hAw hBw
  change HasFlag (qEnd A S hs.1) (qEnd B S hs.2) at h
  obtain ⟨n,Fq,hzero,htop,hstep,hstable,hlower⟩:=h
  let F : ℕ→Submodule K V
    | 0 => ⊥
    | i+1 => (Fq i).comap S.mkQ
  have hfirst : F 1=S := by
    change (Fq 0).comap S.mkQ=S
    rw [hzero,Submodule.comap_bot,Submodule.ker_mkQ]
  refine ⟨n+1,F,rfl,?_,?_,?_,?_⟩
  · change (Fq n).comap S.mkQ=⊤
    rw [htop,Submodule.comap_top]
  · intro i hi
    cases i with
    | zero =>
      refine ⟨w,?_,?_⟩
      · simpa [F] using hw
      · rw [hfirst]
        change S=⊥⊔Submodule.span K {w}
        simp [S]
    | succ i =>
      have hi' : i<n := by omega
      obtain ⟨u,hu,heq⟩:=hstep i hi'
      obtain ⟨z,hz⟩:=S.mkQ_surjective u
      refine ⟨z,?_,?_⟩
      · intro hz'
        apply hu
        change S.mkQ z∈Fq i at hz'
        simpa [hz] using hz'
      · change (Fq (i+1)).comap S.mkQ=(Fq i).comap S.mkQ⊔Submodule.span K {z}
        rw [heq,←hz]
        exact comap_span_step S.mkQ (Fq i) z
  · intro i hi x hx
    cases i with
    | zero =>
      have hx0 : x=0 := by simpa [F] using hx
      simpa [F,hx0]
    | succ i =>
      have hi' : i≤n := by omega
      change S.mkQ x∈Fq i at hx
      change S.mkQ (B x)∈Fq i
      rw [qEnd_mk B S hs.2]
      exact hstable i hi' (S.mkQ x) hx
  · intro i hi x hx
    cases i with
    | zero =>
      rw [hfirst] at hx
      have hx0 : A x=0:=span_eigenline_killed A w hAw x hx
      simpa [F,hx0]
    | succ i =>
      have hi' : i<n := by omega
      change S.mkQ x∈Fq (i+1) at hx
      change S.mkQ (A x)∈Fq i
      rw [qEnd_mk A S hs.1]
      exact hlower i hi' (S.mkQ x) hx

variable [IsAlgClosed K]
/-- Induct only on the quotient by a nonzero common eigenline.
The zero-dimensional case is an actual empty flag. -/
theorem full_flag_aux (a ε b1 b0 : K) (ha : a≠0)
    (hTwo : (2:K)≠0) (hThree : (3:K)≠0) (n : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Module.finrank K V=n →
    ∀(A B : Module.End K V),FourZero A→Affine A B a ε b1 b0→HasFlag A B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hd A B hA h
    by_cases hn:n=0
    · have hdim : Module.finrank K V=0:=hd.trans hn
      letI : Subsingleton V:=Module.finrank_zero_iff.mp hdim
      refine ⟨0,(fun _=>⊥),rfl,Subsingleton.elim _ _,?_,?_,?_⟩
      · intro i hi; omega
      · intro i hi w hw
        have hw0 : w=0:=Subsingleton.elim _ _
        simp [hw0]
      · intro i hi; omega
    · letI : Nontrivial V:=Module.nontrivial_of_finrank_pos (hd.symm ▸ Nat.pos_of_ne_zero hn)
      obtain ⟨w,hw,hAw,lam,hBw⟩:=common_eigenline A B a ε b1 b0 ha hTwo hThree hA h
      let S:=Submodule.span K {w}
      let hs : Stable A B S:=span_eigenline_stable A B w lam hAw hBw
      have hs0 : S≠⊥ := by
        intro he
        apply hw
        have hm : w∈S:=Submodule.mem_span_singleton_self w
        simpa [he] using hm
      have hSpos : 0<Module.finrank K S:=
        Nat.pos_of_ne_zero (fun e=>hs0 (Submodule.finrank_eq_zero.mp e))
      have hlt : Module.finrank K (V ⧸ S)<n := by
        have hh:=S.finrank_quotient_add_finrank
        omega
      have hq := ih (Module.finrank K (V ⧸ S)) hlt (V ⧸ S) rfl
        (qEnd A S hs.1) (qEnd B S hs.2)
        (quotient_four_zero A B S hs hA) (quotient_affine A B S hs a ε b1 b0 h)
      exact lift_eigenline_flag A B w hw lam hAw hBw hq

theorem full_flag [FiniteDimensional K V]
    (A B : Module.End K V) (a ε b1 b0 : K) (ha : a≠0)
    (hTwo : (2:K)≠0) (hThree : (3:K)≠0)
    (hA : FourZero A) (h : Affine A B a ε b1 b0) : HasFlag A B :=
  full_flag_aux a ε b1 b0 ha hTwo hThree (Module.finrank K V) V rfl A B hA h

#print axioms comap_span_step
#print axioms span_eigenline_stable
#print axioms span_eigenline_killed
#print axioms lift_eigenline_flag
#print axioms full_flag_aux
#print axioms full_flag
end RankFiveFullFlag
