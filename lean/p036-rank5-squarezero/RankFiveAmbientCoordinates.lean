import RankFiveAmbientRank
import RankFiveAffineRelation
import RankFiveInvariantTransfer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

namespace RankFiveAmbientCoordinates
open RankFiveBlockModel RankFiveRelationBridge RankFiveAmbientRank
open RankFiveAffineRelation RankFiveInvariantTransfer
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

abbrev Space (K W : Type*) := K × (K × W)
def e : Space K W := (1,0,0)
def n : Space K W := (0,1,0)
def wIn (z : W) : Space K W := (0,0,z)
def nIn : (K×W) →ₗ[K] Space K W where
  toFun z := (0,z)
  map_add' _ _ := by ext <;> simp [wIn]
  map_smul' _ _ := by ext <;> simp

def weight : Space K W →ₗ[K] K := LinearMap.fst K K (K×W)

/-- An arbitrary native commutative bilinear multiplication with the
actual split multiplication table, not an associative algebra.
These equalities are obtained from e-stable square-zero W, N²⊆W,
and N/W one-dimensional after choosing n. -/
structure Table (m : RankFiveAmbientRank.Mul K (Space K W)) (d : Data K W) : Prop where
  comm : ∀x y,m x y=m y x
  ee : m e e=(1,d.a,d.d0)
  en : m e n=(0,d.ε,d.v)
  ew : ∀w,m e (wIn w)=wIn (d.B w)
  nn : m n n=wIn d.w0
  nw : ∀w,m n (wIn w)=wIn (d.A w)
  ww : ∀v w,m (wIn v) (wIn w)=0

def formula (d : Data K W) (x y : Space K W) : Space K W :=
  let t:=x.1; let u:=x.2.1; let v:=x.2.2
  let s:=y.1; let b:=y.2.1; let w:=y.2.2
  (t*s,d.a*(t*s)+d.ε*(t*b+s*u),
   (t*s) • d.d0+(t*b+s*u) • d.v+
     t • d.B w+s • d.B v+(u*b) • d.w0+u • d.A w+b • d.A v)

theorem decomposition (x : Space K W) : x=x.1 • e+x.2.1 • n+wIn x.2.2 := by
  rcases x with ⟨t,u,v⟩
  ext <;> simp [e,n,wIn,smul_eq_mul]

theorem exact_product (m : RankFiveAmbientRank.Mul K (Space K W)) (d : Data K W)
    (h : Table m d) (x y : Space K W) : m x y=formula d x y := by
  have hne : m n e=(0,d.ε,d.v) := by rw [h.comm,h.en]
  have hwe (w : W) : m (wIn w) e=wIn (d.B w) := by rw [h.comm,h.ew]
  have hwn (w : W) : m (wIn w) n=wIn (d.A w) := by rw [h.comm,h.nw]
  calc
    _=m (x.1 • e+x.2.1 • n+wIn x.2.2)
         (y.1 • e+y.2.1 • n+wIn y.2.2) := by rw [←decomposition x,←decomposition y]
    _=formula d x y := by
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        h.ee,h.en,h.ew,h.nn,h.nw,h.ww,hne,hwe,hwn]
      rcases x with ⟨t,u,v⟩
      rcases y with ⟨s,b,w⟩
      ext
      · simp [formula,wIn,smul_eq_mul] <;> ring
      · simp [formula,wIn,smul_eq_mul] <;> ring
      · simp [formula,wIn,smul_smul] <;> module

theorem table_baric (m : RankFiveAmbientRank.Mul K (Space K W)) (d : Data K W)
    (h : Table m d) : Baric m weight := by
  intro x y
  rw [exact_product m d h]
  rfl

/-- Actual monogenicity: every vector subspace containing e and closed
under the nonassociative product must be all of the algebra. -/
def Generated (m : RankFiveAmbientRank.Mul K (Space K W)) : Prop :=
  ∀S : Submodule K (Space K W),e∈S →
    (∀x∈S,∀y∈S,m x y∈S) → S=⊤

theorem scalar_a_nonzero (m : RankFiveAmbientRank.Mul K (Space K W)) (d : Data K W)
    (h : Table m d) (hg : Generated m) : d.a≠0 := by
  intro ha
  let f : Space K W →ₗ[K] K :=
    (LinearMap.fst K K W).comp (LinearMap.snd K K (K×W))
  let S:=LinearMap.ker f
  have he : e∈S := by rfl
  have hclosed : ∀x∈S,∀y∈S,m x y∈S := by
    intro x hx y hy
    change x.2.1=0 at hx
    change y.2.1=0 at hy
    change (m x y).2.1=0
    rw [exact_product m d h]
    simp [formula,hx,hy,ha]
  have hs:=hg S he hclosed
  have hn : n∈S := by rw [hs]; exact Submodule.mem_top
  change (1:K)=0 at hn
  exact one_ne_zero hn

def xone (β : K) (w : W) : Space K W := (1,β,w)
def xzero (w : W) : Space K W := (0,1,w)

theorem initial_difference (m : RankFiveAmbientRank.Mul K (Space K W)) (d : Data K W)
    (h : Table m d) (β : K) (w : W) :
    pp m (xone β w) 1-pp m (xone β w) 0=nIn (defect d β w) := by
  rw [pp_succ,pp_zero,exact_product m d h]
  ext
  · simp [formula,xone,nIn]
  · simp [formula,xone,nIn,defect,alpha] <;> ring
  · simp [formula,xone,nIn,defect,defectY,D,baseY,smul_add,smul_smul] <;> module

theorem step_coordinates (m : RankFiveAmbientRank.Mul K (Space K W)) (d : Data K W)
    (h : Table m d) (β : K) (w : W) (z : K×W) :
    m (xone β w) (nIn z)=nIn (step d β w z) := by
  rw [exact_product m d h]
  rcases z with ⟨b,v⟩
  ext
  · simp [formula,xone,nIn]
  · simp [formula,xone,nIn,step]
  · simp [formula,xone,nIn,step,col,D,smul_add,smul_smul] <;> module

def diffIter (d : Data K W) (β : K) (w : W) : ℕ→K×W
  | 0 => defect d β w
  | i+1 => stepL d β w (diffIter d β w i)

theorem difference_coordinates (m : RankFiveAmbientRank.Mul K (Space K W))
    (d : Data K W) (h : Table m d) (β : K) (w : W) (i : ℕ) :
    pp m (xone β w) (i+1)-pp m (xone β w) i=nIn (diffIter d β w i) := by
  induction i with
  | zero => exact initial_difference m d h β w
  | succ i ih =>
    rw [←difference_step m (xone β w) i,ih,step_coordinates m d h]
    rfl

/-- The universal rank-five relation in the ambient algebra really
induces the identical coefficients in the W-affine operator proof. -/
theorem train_cubic_relation (m : RankFiveAmbientRank.Mul K (Space K W))
    (d : Data K W) (h : Table m d) (hr : TrainAt m weight 4) :
    ∃q2 q1 q0 : K,CubicRelation d q2 q1 q0 := by
  obtain ⟨q2,q1,q0,hrel⟩:=difference_relation m weight (table_baric m d h) e (by rfl) hr
  refine ⟨q2,q1,q0,?_⟩
  intro β w
  have hx:=hrel (xone β w) (by rfl)
  rw [difference_coordinates m d h β w 3,difference_coordinates m d h β w 2,
    difference_coordinates m d h β w 1,difference_coordinates m d h β w 0] at hx
  have hh:=congrArg Prod.snd hx
  simpa [diffIter,nIn] using hh

/-- Actual weight-zero fifth-power expansion, with no rank assumption. -/
theorem xzero_fifth (m : RankFiveAmbientRank.Mul K (Space K W))
    (d : Data K W) (h : Table m d) (w : W) :
    pp m (xzero w) 4 =
      wIn (d.A (d.A (d.A d.w0))+(2:K) • d.A (d.A (d.A (d.A w)))) := by
  simp only [pp,exact_product m d h]
  ext
  · simp [formula,xzero,wIn]
  · simp [formula,xzero,wIn]
  · simp [formula,xzero,wIn,map_add,map_smul] <;> module

theorem train_four_zero (m : RankFiveAmbientRank.Mul K (Space K W))
    (d : Data K W) (h : Table m d) (hTwo : (2:K)≠0) (hr : TrainAt m weight 4) :
    FourZero d.A := by
  apply four_zero_of_weight_zero d.A d.w0 hTwo
  intro w
  have hh:=fifth_zero m weight hr (x:=xzero w) (by rfl)
  rw [xzero_fifth m d h] at hh
  exact congrArg (fun z : Space K W => z.2.2) hh

theorem ambient_affine (m : RankFiveAmbientRank.Mul K (Space K W))
    (d : Data K W) (h : Table m d) (hg : Generated m)
    (hTwo : (2:K)≠0) (hr : RankAtMostFive m weight) :
    FourZero d.A ∧ d.a≠0 ∧ ∃b1 b0 : K,Affine d.A d.B d.a d.ε b1 b0 := by
  have hp:=rank_pad m weight hr
  have ha:=scalar_a_nonzero m d h hg
  obtain ⟨q2,q1,q0,hc⟩:=train_cubic_relation m d h hp
  exact ⟨train_four_zero m d h hTwo hp,ha,q2+d.ε,q1+d.ε*(q2+d.ε),
    affine_of_coordinates d q2 q1 q0 ha hc⟩

#print axioms exact_product
#print axioms table_baric
#print axioms scalar_a_nonzero
#print axioms initial_difference
#print axioms step_coordinates
#print axioms difference_coordinates
#print axioms train_cubic_relation
#print axioms xzero_fifth
#print axioms train_four_zero
#print axioms ambient_affine
end RankFiveAmbientCoordinates
