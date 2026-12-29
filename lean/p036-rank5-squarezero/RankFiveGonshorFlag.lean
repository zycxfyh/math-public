import RankFiveAmbientCoordinates
import RankFiveFullFlag
import Mathlib.LinearAlgebra.Span.Basic

namespace RankFiveGonshorFlag
open RankFiveBlockModel RankFiveAmbientRank RankFiveAmbientCoordinates
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveFullFlag
variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Literal flag form of Gonshor's genetic conditions (source Def 2.3).
The flag spans exactly the weight-zero space and adds one vector at
each step. The order is ascending, i.e. reverse of c1,...,cn:
e F_i⊆F_i and N F_{i+1}⊆F_i. The chosen generator e is in V. -/
def GeneticFlag (m : RankFiveAmbientRank.Mul K V) (ω : V→ₗ[K] K) (e : V) : Prop :=
  ω e=1 ∧ ∃n : ℕ,∃F : ℕ→Submodule K V,
    F 0=⊥ ∧ F n=LinearMap.ker ω ∧
    (∀i<n,∃v : V,v∉F i ∧ F (i+1)=F i⊔Submodule.span K {v}) ∧
    (∀i≤n,∀v∈F i,m e v∈F i) ∧
    (∀i<n,∀x∈LinearMap.ker ω,∀v∈F (i+1),m x v∈F i)

def wL : W→ₗ[K] Space K W where
  toFun := wIn
  map_add' _ _ := by ext <;> simp [wIn]
  map_smul' _ _ := by ext <;> simp [wIn]
theorem wL_apply (w : W) : wL w=wIn (K:=K) w := rfl
theorem wL_injective : Function.Injective (wL : W→ₗ[K] Space K W) := by
  intro x y h
  exact congrArg (fun z : Space K W=>z.2.2) h

theorem wtop_sup_n :
    (Submodule.map (wL : W→ₗ[K] Space K W) ⊤)⊔Submodule.span K {n}=
      LinearMap.ker (weight : Space K W→ₗ[K] K) := by
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨w,_,rfl⟩
      rfl
    · rw [Submodule.span_singleton_le_iff_mem]
      rfl
  · intro x hx
    rcases x with ⟨t,u,w⟩
    change t=0 at hx
    subst t
    refine Submodule.mem_sup.mpr ⟨wL w,⟨w,Submodule.mem_top,rfl⟩,u • n,
      Submodule.mem_span_singleton.mpr ⟨u,rfl⟩,?_⟩
    ext <;> simp [wL,wIn,n,smul_eq_mul]

theorem N_times_W (m : RankFiveAmbientRank.Mul K (Space K W))
    (d : Data K W) (h : Table m d) (x : Space K W) (hx : x∈LinearMap.ker weight) (w : W) :
    m x (wL w)=wL (x.2.1 • d.A w) := by
  change x.1=0 at hx
  rw [exact_product m d h]
  rcases x with ⟨t,u,v⟩
  change t=0 at hx
  subst t
  ext <;> simp [formula,wL,wIn]

theorem N_times_N (m : RankFiveAmbientRank.Mul K (Space K W))
    (d : Data K W) (h : Table m d) (x y : Space K W)
    (hx : x∈LinearMap.ker weight) (hy : y∈LinearMap.ker weight) :
    m x y∈Submodule.map wL ⊤ := by
  change x.1=0 at hx
  change y.1=0 at hy
  rw [exact_product m d h]
  refine ⟨(formula d x y).2.2,Submodule.mem_top,?_⟩
  ext <;> simp [formula,wL,wIn,hx,hy]

theorem lift_W_flag (m : RankFiveAmbientRank.Mul K (Space K W))
    (d : Data K W) (ht : Table m d) (hf : HasFlag d.A d.B) :
    GeneticFlag m weight e := by
  obtain ⟨k,Fw,hzero,htop,hstep,hB,hA⟩:=hf
  let F : ℕ→Submodule K (Space K W) :=
    fun i=>if i≤k then Submodule.map wL (Fw i) else LinearMap.ker weight
  have hF (i : ℕ) (hi : i≤k) : F i=Submodule.map wL (Fw i) := if_pos hi
  have hFk : F k=Submodule.map wL ⊤ := by rw [hF k le_rfl,htop]
  have hFk1 : F (k+1)=LinearMap.ker weight := if_neg (by omega)
  refine ⟨rfl,k+1,F,?_,hFk1,?_,?_,?_⟩
  · rw [hF 0 (Nat.zero_le _),hzero,Submodule.map_bot]
  · intro i hi
    by_cases hik : i<k
    · obtain ⟨w,hw,hs⟩:=hstep i hik
      refine ⟨wL w,?_,?_⟩
      · rw [hF i (Nat.le_of_lt hik)]
        rintro ⟨z,hz,heq⟩
        exact hw ((wL_injective heq) ▸ hz)
      · rw [hF i (Nat.le_of_lt hik),hF (i+1) (by omega),hs,Submodule.map_sup,
          Submodule.map_span]
        simp
    · have hieq : i=k := by omega
      subst i
      refine ⟨n,?_,?_⟩
      · rw [hFk]
        rintro ⟨w,_,heq⟩
        have h12 : (0:K)=1 := congrArg (fun z : Space K W=>z.2.1) heq
        exact zero_ne_one h12
      · rw [hFk,hFk1,wtop_sup_n]
  · intro i hi x hx
    by_cases hik : i≤k
    · rw [hF i hik] at hx ⊢
      obtain ⟨w,hw,rfl⟩:=hx
      exact ⟨d.B w,hB i hik w hw,(ht.ew w).symm⟩
    · have hieq : i=k+1:=by omega
      subst i
      rw [hFk1] at hx ⊢
      change weight (m e x)=0
      rw [table_baric m d ht]
      rw [show weight x=0 from hx,mul_zero]
  · intro i hi x hx y hy
    by_cases hik : i<k
    · rw [hF (i+1) (by omega)] at hy
      rw [hF i (Nat.le_of_lt hik)]
      obtain ⟨w,hw,rfl⟩:=hy
      refine ⟨x.2.1 • d.A w,(Fw i).smul_mem _ (hA i hik w hw),?_⟩
      exact (N_times_W m d ht x hx w).symm
    · have hieq : i=k:=by omega
      subst i
      rw [hFk1] at hy
      rw [hFk]
      exact N_times_N m d ht x y hx hy

/-- The actual original algebraic-closed-field version of q=1:
arbitrary native bilinear product in a decomposed coordinate space,
monogenic, rank≤5, no nilpotent pencil or dimension bound on W. -/
theorem genetic_of_rank_five_table [IsAlgClosed K] [FiniteDimensional K W]
    (m : RankFiveAmbientRank.Mul K (Space K W)) (d : Data K W)
    (ht : Table m d) (hg : Generated m)
    (hTwo : (2:K)≠0) (hThree : (3:K)≠0) (hr : RankAtMostFive m weight) :
    GeneticFlag m weight e := by
  obtain ⟨hA,ha,b1,b0,h⟩:=ambient_affine m d ht hg hTwo hr
  exact lift_W_flag m d ht (full_flag d.A d.B d.a d.ε b1 b0 ha hTwo hThree hA h)

#print axioms wtop_sup_n
#print axioms N_times_W
#print axioms N_times_N
#print axioms lift_W_flag
#print axioms genetic_of_rank_five_table
end RankFiveGonshorFlag
