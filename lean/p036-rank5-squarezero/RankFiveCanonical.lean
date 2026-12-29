import RankFiveExtension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.Basic

namespace RankFiveCanonical
open RankFiveAmbientRank RankFiveGonshorFlag RankFiveOriginal RankFiveExtension
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Span of the first i of the ascending weight-zero vectors. In the
source (descending) Gonshor order this is the final part of the basis. -/
def earlier {n : ℕ} (b : Fin n→V) (i : ℕ) : Submodule K V :=
  Submodule.span K {x : V | ∃ j : Fin n, j.val < i ∧ b j = x}

theorem earlier_zero {n : ℕ} (b : Fin n→V) : earlier (K:=K) b 0=⊥ := by
  have ht : {x : V | ∃ j : Fin n, j.val < 0 ∧ b j = x}= (∅ : Set V) := by
    ext x; simp
  rw [earlier,ht,Submodule.span_empty]

theorem earlier_full {n : ℕ} (b : Fin n→V) :
    earlier (K:=K) b n=Submodule.span K (Set.range b) := by
  unfold earlier
  congr 1
  ext x
  constructor
  · rintro ⟨j,_,rfl⟩; exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩; exact ⟨j,j.isLt,rfl⟩

theorem earlier_succ {n : ℕ} (b : Fin n→V) (i : ℕ) (hi : i<n) :
    earlier (K:=K) b (i+1)=earlier (K:=K) b i⊔Submodule.span K {b ⟨i,hi⟩} := by
  unfold earlier
  rw [←Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    by_cases he:j.val=i
    · right
      have hj' : j=⟨i,hi⟩:=Fin.ext he
      rw [hj']
      exact Set.mem_singleton _
    · left
      exact ⟨j,by omega,rfl⟩
  · rintro (⟨j,hj,rfl⟩|hx)
    · exact ⟨j,by omega,rfl⟩
    · have hx' : x=b ⟨i,hi⟩:=hx
      exact ⟨⟨i,hi⟩,Nat.lt_succ_self i,hx'.symm⟩

theorem earlier_init {n : ℕ} (b : Fin (n+1)→V) (i : ℕ) (hi : i≤n) :
    earlier (K:=K) (Fin.init b) i=earlier (K:=K) b i := by
  unfold earlier
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.castSucc,hj,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    have hlt : j.val<n := by omega
    let t : Fin n:=⟨j.val,hlt⟩
    have ht : t.castSucc=j:=Fin.ext rfl
    exact ⟨t,hj,by change b t.castSucc=b j; rw [ht]⟩

/-- An ordered list where every vector is genuinely new is an actual
linearly independent family. Consume native Fin.init/snoc equivalence. -/
theorem earlier_independent {n : ℕ} (b : Fin n→V)
    (h : ∀i : Fin n,b i∉earlier (K:=K) b i.val) : LinearIndependent K b := by
  induction n with
  | zero =>
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i; exact Fin.elim0 i
  | succ n ih =>
    apply linearIndependent_finSucc'.mpr
    constructor
    · apply ih (Fin.init b)
      intro i
      rw [earlier_init b i.val (Nat.le_of_lt i.isLt)]
      exact h i.castSucc
    · have hf:=earlier_init (K:=K) b n le_rfl
      rw [earlier_full] at hf
      rw [hf]
      exact h (Fin.last n)

/-- Literal canonical basis form of the original genetic conditions,
using reversed order of the weight-zero part. The full actual Basis
contains E at index 0, and every later basis vector has weight zero.
The stronger statement N·c_i belongs to earlier vectors is equivalent
to the original pairwise multiplication triangularity by bilinearity. -/
def CanonicalBasis (m : RankFiveAmbientRank.Mul K V) (ω : V→ₗ[K] K) (E : V) : Prop :=
  ω E=1 ∧ ∃ n : ℕ,∃ B : Module.Basis (Fin (n+1)) K V,
    B 0=E ∧ (∀i : Fin n,ω (B i.succ)=0) ∧
    (∀i : Fin n,m E (B i.succ)∈earlier (K:=K) (fun j : Fin n=>B j.succ) (i.val+1)) ∧
    (∀i : Fin n,∀x∈LinearMap.ker ω,
      m x (B i.succ)∈earlier (K:=K) (fun j : Fin n=>B j.succ) i.val)

theorem flag_to_basis (m : RankFiveAmbientRank.Mul K V) (ω : V→ₗ[K] K) (E : V)
    (h : GeneticFlag m ω E) : CanonicalBasis m ω E := by
  classical
  obtain ⟨hE,k,F,hzero,htop,hstep,hstable,hlower⟩:=h
  let b : Fin k→V:=fun i=>Classical.choose (hstep i.val i.isLt)
  have hb (i : Fin k) : b i∉F i.val ∧ F (i.val+1)=F i.val⊔Submodule.span K {b i} :=
    Classical.choose_spec (hstep i.val i.isLt)
  have hEq (i : ℕ) (hi : i≤k) : F i=earlier (K:=K) b i := by
    induction i with
    | zero => rw [hzero,earlier_zero]
    | succ i ih =>
      have hik : i<k:=by omega
      rw [(hb ⟨i,hik⟩).2,ih (Nat.le_of_lt hik),earlier_succ b i hik]
  have hli : LinearIndependent K b := earlier_independent b (fun i=>by
    rw [←hEq i.val (Nat.le_of_lt i.isLt)]
    exact (hb i).1)
  have hspan : Submodule.span K (Set.range b)=LinearMap.ker ω := by
    rw [←earlier_full b,←hEq k le_rfl,htop]
  have hEn : E∉Submodule.span K (Set.range b) := by
    rw [hspan]
    intro hm
    change ω E=0 at hm
    exact one_ne_zero (hE.symm.trans hm)
  let c : Fin (k+1)→V:=Fin.cons E b
  have hc : LinearIndependent K c := hli.finCons hEn
  have hfull : Submodule.span K (Set.range c)=⊤ := by
    have hr : Set.range c={E}∪Set.range b := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        refine Fin.cases ?_ (fun i=>?_) j
        · left; simp [c]
        · right; exact ⟨i,by simp [c]⟩
      · rintro (hx|⟨i,rfl⟩)
        · exact ⟨0,by simpa [c] using (Set.mem_singleton_iff.mp hx).symm⟩
        · exact ⟨i.succ,by simp [c]⟩
    rw [hr,Submodule.span_union,hspan]
    exact LinearMap.span_singleton_sup_ker_eq_top ω (by rw [hE]; exact one_ne_zero)
  let B : Module.Basis (Fin (k+1)) K V:=Module.Basis.mk hc (by rw [hfull])
  have hBc : ∀i,B i=c i := by intro i; simp [B]
  have hBb : (fun j : Fin k=>B j.succ)=b := by funext j; simp [hBc,c]
  have hmem (i : Fin k) : b i∈F (i.val+1) := by
    rw [(hb i).2]
    exact (show Submodule.span K {b i} ≤ F i.val ⊔ Submodule.span K {b i} from le_sup_right) (Submodule.mem_span_singleton_self _)
  refine ⟨hE,k,B,?_,?_,?_,?_⟩
  · simp [hBc,c]
  · intro i
    have hm : b i∈Submodule.span K (Set.range b):=Submodule.subset_span ⟨i,rfl⟩
    rw [hspan] at hm
    simpa [hBc,c] using hm
  · intro i
    rw [hBb,←hEq (i.val+1) (by omega),hBc]
    exact hstable (i.val+1) (by omega) (b i) (hmem i)
  · intro i x hx
    rw [hBb,←hEq i.val (Nat.le_of_lt i.isLt),hBc]
    exact hlower i.val i.isLt x hx (b i) (hmem i)

theorem original_gonshor_after_algebraicClosure [FiniteDimensional K V]
    (m : RankFiveAmbientRank.Mul K V) (ω : V→ₗ[K] K)
    (E N : V) (S : Submodule K V) (h : Conditions m ω E N S)
    (hTwo : (2:K)≠0) (hThree : (3:K)≠0) :
    let L:=AlgebraicClosure K
    let X:=RankFiveAmbientCoordinates.Space L (Fin (Module.finrank K S)→L)
    ∃M : RankFiveAmbientRank.Mul L X,
    ∃j : V→ₛₗ[algebraMap K L]X,
      Function.Injective j ∧ Submodule.span L (Set.range j)=⊤ ∧
      Module.finrank L X=Module.finrank K V ∧
      (∀x y,j (m x y)=M (j x) (j y)) ∧
      (∀x,RankFiveAmbientCoordinates.weight (j x)=algebraMap K L (ω x)) ∧
      j E=RankFiveAmbientCoordinates.e ∧
      CanonicalBasis M RankFiveAmbientCoordinates.weight RankFiveAmbientCoordinates.e := by
  obtain ⟨M,j,hj,hs,hd,hm,hw,he,hflag⟩:=
    original_after_algebraicClosure m ω E N S h hTwo hThree
  exact ⟨M,j,hj,hs,hd,hm,hw,he,flag_to_basis _ _ _ hflag⟩

#print axioms earlier_independent
#print axioms flag_to_basis
#print axioms original_gonshor_after_algebraicClosure
end RankFiveCanonical
