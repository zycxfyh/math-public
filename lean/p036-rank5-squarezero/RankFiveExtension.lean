import RankFiveOriginal
import RankFiveMatrixBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace RankFiveExtension
open RankFiveBlockModel RankFiveAmbientRank RankFiveAmbientCoordinates RankFiveGonshorFlag
open RankFiveSplitTransport RankFiveOriginal RankFiveMatrixBaseChange
open RankFiveInvariantTransfer RankFiveAffineRelation RankFiveFullFlag
open scoped BigOperators
variable {K L W ι : Type*} [Field K] [Field L]
  [AddCommGroup W] [Module K W] [Fintype ι] [DecidableEq ι]

/-- Every literal table defines a native commutative bilinear product.
This is only used to construct the extension from mapped coefficients. -/
theorem formula_comm (d : Data K W) (x y : Space K W) :
    formula d x y=formula d y x := by
  rcases x with ⟨t,u,v⟩
  rcases y with ⟨s,b,w⟩
  ext
  · simp [formula,mul_comm]
  · simp [formula] <;> ring
  · simp [formula] <;> module

theorem formula_add_left (d : Data K W) (x y z : Space K W) :
    formula d (x+y) z=formula d x z+formula d y z := by
  rcases x with ⟨t,u,v⟩
  rcases y with ⟨s,b,w⟩
  rcases z with ⟨r,c,h⟩
  ext
  · simp [formula,add_mul]
  · simp [formula,add_mul,mul_add] <;> ring
  · simp [formula,add_mul,mul_add,map_add,add_smul,smul_add] <;> module

theorem formula_smul_left (d : Data K W) (c : K) (x y : Space K W) :
    formula d (c • x) y=c • formula d x y := by
  rcases x with ⟨t,u,v⟩
  rcases y with ⟨s,b,w⟩
  ext
  · simp [formula,smul_eq_mul,mul_assoc]
  · simp [formula,smul_eq_mul] <;> ring
  · simp [formula,smul_eq_mul,smul_smul,map_smul,smul_add] <;> module

def formulaMul (d : Data K W) : RankFiveAmbientRank.Mul K (Space K W) where
  toFun x:={
    toFun:=formula d x
    map_add' := by intro y z; rw [formula_comm d x (y+z),formula_add_left,
      formula_comm d y x,formula_comm d z x]
    map_smul' := by
      intro c y
      rw [formula_comm d x (c • y),formula_smul_left,formula_comm d y x]
      rfl }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    exact formula_add_left d x y z
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro z
    exact formula_smul_left d c x z

theorem formulaMul_table (d : Data K W) : Table (formulaMul d) d := by
  constructor
  · exact formula_comm d
  · ext <;> simp [formulaMul,formula,e]
  · ext <;> simp [formulaMul,formula,e,n]
  · intro w; ext <;> simp [formulaMul,formula,e,wIn]
  · ext <;> simp [formulaMul,formula,n,wIn]
  · intro w; ext <;> simp [formulaMul,formula,n,wIn]
  · intro v w; ext <;> simp [formulaMul,formula,wIn]

noncomputable def liftData (φ : K→+*L) (b : Module.Basis ι K W) (d : Data K W) :
    Data L (ι→L) where
  a:=φ d.a
  ε:=φ d.ε
  d0:=liftVec φ b d.d0
  v:=liftVec φ b d.v
  w0:=liftVec φ b d.w0
  A:=liftEnd φ b d.A
  B:=liftEnd φ b d.B

def extendCoord (φ : K→+*L) (b : Module.Basis ι K W) :
    Space K W→ₛₗ[φ]Space L (ι→L) where
  toFun x:=(φ x.1,φ x.2.1,liftVec φ b x.2.2)
  map_add' := by intro x y; ext <;> simp [liftVec_add]
  map_smul' := by intro c x; ext <;> simp [smul_eq_mul,liftVec_smul]

theorem extendCoord_injective (φ : K→+*L) (b : Module.Basis ι K W) :
    Function.Injective (extendCoord φ b) := by
  intro x y h
  ext
  · exact φ.injective (congrArg Prod.fst h)
  · exact φ.injective (congrArg (fun z : Space L (ι→L)=>z.2.1) h)
  · exact liftVec_injective φ b (congrArg (fun z : Space L (ι→L)=>z.2.2) h)

theorem extend_formula (φ : K→+*L) (b : Module.Basis ι K W) (d : Data K W)
    (x y : Space K W) :
    extendCoord φ b (formula d x y)=formula (liftData φ b d) (extendCoord φ b x) (extendCoord φ b y) := by
  rcases x with ⟨t,u,v⟩
  rcases y with ⟨s,c,w⟩
  ext <;> simp [extendCoord,formula,liftData,map_add,map_mul,liftVec_add,liftVec_smul,liftEnd_vec]

theorem extend_e (φ : K→+*L) (b : Module.Basis ι K W) :
    extendCoord φ b e=e := by ext <;> simp [extendCoord,e,liftVec_zero]
theorem extend_n (φ : K→+*L) (b : Module.Basis ι K W) :
    extendCoord φ b n=n := by ext <;> simp [extendCoord,n,liftVec_zero]

theorem extend_w_basis (φ : K→+*L) (b : Module.Basis ι K W) (i : ι) :
    extendCoord φ b (wIn (b i))=wIn (Pi.single i 1) := by
  ext
  · simp [extendCoord,wIn]
  · simp [extendCoord,wIn]
  · simp [extendCoord,wIn,liftVec,Module.Basis.repr_self,Finsupp.single_apply,Pi.single_apply]

/-- The semilinear embedded original algebra spans the extension over L;
hence this is its genuine scalar extension in the chosen basis. -/
theorem extend_spans (φ : K→+*L) (b : Module.Basis ι K W) :
    Submodule.span L (Set.range (extendCoord φ b))=⊤ := by
  let S:=Submodule.span L (Set.range (extendCoord φ b))
  have he : (e : Space L (ι→L))∈S := Submodule.subset_span ⟨e,extend_e φ b⟩
  have hn : (n : Space L (ι→L))∈S := Submodule.subset_span ⟨n,extend_n φ b⟩
  have hw (i : ι) : (wIn (Pi.single i (1:L)))∈S :=
    Submodule.subset_span ⟨wIn (b i),extend_w_basis φ b i⟩
  apply top_unique
  intro x _
  have hsum : (∑i : ι,x.2.2 i • Pi.single i (1:L))=x.2.2 := by
    funext j
    simp [Pi.single_apply]
  have hm : wIn x.2.2∈S := by
    have hh : wL (∑i : ι,x.2.2 i • Pi.single i (1:L))∈S := by
      rw [map_sum]
      apply S.sum_mem
      intro i hi
      rw [map_smul,wL_apply]
      exact S.smul_mem _ (hw i)
    simpa [hsum,wL_apply] using hh
  rw [decomposition x]
  exact S.add_mem (S.add_mem (S.smul_mem _ he) (S.smul_mem _ hn)) hm

theorem lifted_genetic [IsAlgClosed L] (φ : K→+*L) (b : Module.Basis ι K W)
    (d : Data K W) (ha : d.a≠0) (hTwo : (2:K)≠0) (hThree : (3:K)≠0)
    (hA : FourZero d.A) (b1 b0 : K) (h : Affine d.A d.B d.a d.ε b1 b0) :
    GeneticFlag (formulaMul (liftData φ b d)) weight e := by
  have hl : (liftData φ b d).a≠0:=fun he=>ha (φ.injective (by simpa [liftData] using he))
  have h2 : (2:L)≠0 := by
    intro he
    apply hTwo
    apply φ.injective
    rw [show (2:K)=1+1 by ring,map_add,map_one,map_zero]
    rw [show (1:L)+1=2 by ring,he]
  have h3 : (3:L)≠0 := by
    intro he
    apply hThree
    apply φ.injective
    rw [show (3:K)=1+1+1 by ring,map_add,map_add,map_one,map_zero]
    rw [show (1:L)+1+1=3 by ring,he]
  have hA' : FourZero (liftData φ b d).A:=lifted_four_zero φ b d.A hA
  have h' : Affine (liftData φ b d).A (liftData φ b d).B
      (liftData φ b d).a (liftData φ b d).ε (φ b1) (φ b0) :=
    lifted_affine φ b d.A d.B d.a d.ε b1 b0 hTwo hThree h
  exact lift_W_flag _ _ (formulaMul_table _) (full_flag _ _ _ _ _ _ hl h2 h3 hA' h')

/-- Original arbitrary finite-dimensional commutative baric algebra,
with the exact rank≤5 monogenic and stable codimension-one square-zero
hypotheses. The algebraic closure is a concrete official type, and an
injective spanning semilinear homomorphism preserves multiplication,
weight, and the chosen ORIGINAL generator. -/
theorem original_after_algebraicClosure {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (m : RankFiveAmbientRank.Mul K V) (ω : V→ₗ[K] K)
    (E N : V) (S : Submodule K V) (h : Conditions m ω E N S)
    (hTwo : (2:K)≠0) (hThree : (3:K)≠0) :
    let L:=AlgebraicClosure K
    let X:=Space L (Fin (Module.finrank K S)→L)
    ∃M : RankFiveAmbientRank.Mul L X,
    ∃j : V→ₛₗ[algebraMap K L]X,
      Function.Injective j ∧ Submodule.span L (Set.range j)=⊤ ∧
      Module.finrank L X=Module.finrank K V ∧
      (∀x y,j (m x y)=M (j x) (j y)) ∧
      (∀x,weight (j x)=algebraMap K L (ω x)) ∧ j E=e ∧ GeneticFlag M weight e := by
  let L:=AlgebraicClosure K
  let φ:=algebraMap K L
  let b:=Module.finBasis K S
  let C:=splitEquiv ω E N S h.split
  let T:=transport m C
  let d:=tableData T
  have he : C e=E:=splitEquiv_e ω E N S h.split
  have hw (x : Space K S) : ω (C x)=weight x:=split_weight ω E N S h.split x
  have ht : Table T d:=transported_table m ω E N S h
  have hg : Generated T:=transport_generated m E C he h.gen
  obtain ⟨r,hr,htrain⟩:=h.rank
  have hr' : RankAtMostFive T weight:=⟨r,hr,transport_train m ω C hw r htrain⟩
  obtain ⟨hA,ha,b1,b0,hrel⟩:=ambient_affine T d ht hg hTwo hr'
  let j : V→ₛₗ[φ]Space L (Fin (Module.finrank K S)→L) :=
    (extendCoord φ b).comp C.symm.toLinearMap
  refine ⟨formulaMul (liftData φ b d),j,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (extendCoord_injective φ b).comp C.symm.injective
  · have heq : Set.range j=Set.range (extendCoord φ b) := by
      ext y
      constructor
      · rintro ⟨v,rfl⟩; exact ⟨C.symm v,rfl⟩
      · rintro ⟨v,rfl⟩; exact ⟨C v,by simp [j]⟩
    rw [heq]
    exact extend_spans φ b
  · have hd:=C.finrank_eq
    simpa [Space,Module.finrank_prod,Module.finrank_fintype_fun_eq_card] using hd
  · intro x y
    have hx : C.symm (m x y)= T (C.symm x) (C.symm y) := by
      apply C.injective
      simp [T,transport_apply]
    change extendCoord φ b (C.symm (m x y))=
      formula (liftData φ b d) (extendCoord φ b (C.symm x)) (extendCoord φ b (C.symm y))
    rw [hx,exact_product T d ht]
    exact extend_formula φ b d _ _
  · intro x
    change φ (weight (C.symm x))=φ (ω x)
    rw [←hw (C.symm x),C.apply_symm_apply]
  · change extendCoord φ b (C.symm E)=e
    rw [←he,C.symm_apply_apply,extend_e]
  · exact lifted_genetic φ b d ha hTwo hThree hA b1 b0 hrel

#print axioms formulaMul_table
#print axioms extendCoord_injective
#print axioms extend_formula
#print axioms extend_spans
#print axioms lifted_genetic
#print axioms original_after_algebraicClosure
end RankFiveExtension
