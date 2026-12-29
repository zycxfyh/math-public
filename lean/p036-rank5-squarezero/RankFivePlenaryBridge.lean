import RankFivePlenaryDegree
import RankFiveDimThreeFlag
import RankFiveCanonical
import Mathlib.LinearAlgebra.Basis.Bilinear

noncomputable section
namespace RankFivePlenaryBridge
open RankFiveGeneralBlock RankFiveFamilyFlag RankFiveAmbientRank
open scoped BigOperators
variable {K U W:Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W]

/-- An actual native flag produces a basis, with triangular support
certified by the coordinate projections on its earlier spans. -/
theorem coord_zero_earlier {n:ℕ} (b:Module.Basis (Fin n) K W)
    (i:ℕ) (k:Fin n) (hi:i≤k.val) (x:W)
    (hx:x∈RankFiveCanonical.earlier (K:=K) (fun j=>b j) i) : b.repr x k=0 := by
  have hle:RankFiveCanonical.earlier (K:=K) (fun j=>b j) i≤LinearMap.ker (b.coord k) := by
    unfold RankFiveCanonical.earlier
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change b.repr (b j) k=0
    have hne:j≠k:=by intro h; subst j; omega
    simp [Module.Basis.repr_self_apply,hne]
  exact hle hx

theorem flag_basis [FiniteDimensional K W] (A:U→ₗ[K] Module.End K W) (B:Module.End K W)
    (h:HasFamilyFlag A B) :
    ∃n:ℕ,∃b:Module.Basis (Fin n) K W,
      Module.finrank K W=n ∧
      (∀i j,j < i → b.repr (B (b j)) i=0) ∧
      (∀u i j,j ≤ i → b.repr (A u (b j)) i=0) := by
  classical
  obtain ⟨n,F,hzero,htop,hstep,hstable,hlower⟩:=h
  let v:Fin n→W:=fun i=>Classical.choose (hstep i.val i.isLt)
  have hv(i:Fin n):v i∉F i.val ∧ F (i.val+1)=F i.val⊔Submodule.span K {v i}:=
    Classical.choose_spec (hstep i.val i.isLt)
  have hEq(i:ℕ)(hi:i≤n):F i=RankFiveCanonical.earlier (K:=K) v i := by
    induction i with
    | zero => rw [hzero,RankFiveCanonical.earlier_zero]
    | succ i ih =>
      have hik:i<n:=by omega
      rw [(hv ⟨i,hik⟩).2,ih (by omega),RankFiveCanonical.earlier_succ v i hik]
  have hli:LinearIndependent K v:=RankFiveCanonical.earlier_independent v (fun i=>by
    rw [←hEq i.val (by omega)]
    exact (hv i).1)
  have hspan:Submodule.span K (Set.range v)=⊤ := by
    rw [←RankFiveCanonical.earlier_full v,←hEq n le_rfl,htop]
  let b:Module.Basis (Fin n) K W:=Module.Basis.mk hli (by rw [hspan])
  have hb:∀i,b i=v i:=by intro i; simp [b]
  have hF(i:ℕ)(hi:i≤n):F i=RankFiveCanonical.earlier (K:=K) (fun j=>b j) i := by
    have he:(fun j=>b j)=v:=funext hb
    rw [he,hEq i hi]
  have hmem(i:Fin n):b i∈F (i.val+1) := by
    rw [hb,(hv i).2]
    exact (show Submodule.span K {v i} ≤ F i.val ⊔ Submodule.span K {v i} from le_sup_right) (Submodule.mem_span_singleton_self _)
  refine ⟨n,b,by simpa using Module.finrank_eq_card_basis b,?_,?_⟩
  · intro i j hji
    apply coord_zero_earlier b (j.val+1) i (by omega)
    rw [←hF (j.val+1) (by omega)]
    exact hstable (j.val+1) (by omega) _ (hmem j)
  · intro u i j hji
    apply coord_zero_earlier b j.val i hji
    rw [←hF j.val (by omega)]
    exact hlower u j.val j.isLt _ (hmem j)

variable {I J V Z:Type*} [Fintype I] [Fintype J] [AddCommGroup V] [Module K V]
  [AddCommGroup Z] [Module K Z]

theorem lin_coord (b:Module.Basis I K V) (c:Module.Basis J K Z)
    (f:V→ₗ[K] Z) (x:V) (k:J) :
    c.repr (f x) k=∑i,c.repr (f (b i)) k*b.repr x i := by
  change c.coord k (f x)=_
  conv_lhs => rw [←b.sum_repr x]
  simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {H Y:Type*} [Fintype H] [AddCommGroup Y] [Module K Y]
theorem bilin_coord (b:Module.Basis I K V) (b':Module.Basis H K Y)
    (c:Module.Basis J K Z) (f:V→ₗ[K]Y→ₗ[K]Z) (x:V) (y:Y) (k:J) :
    c.repr (f x y) k=∑i,∑j,c.repr (f (b i) (b' j)) k*b.repr x i*b'.repr y j := by
  have hh:f x y=∑i,∑j,b.repr x i • b'.repr y j • f (b i) (b' j) := by
    symm
    simpa [Finsupp.sum_fintype] using (LinearMap.sum_repr_mul_repr_mul b b' (B:=f) x y)
  change c.coord k (f x y)=_
  rw [hh]
  simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

variable {m n:ℕ}
def system (d:RankFiveGeneralBlock.Data K U W)
    (bU:Module.Basis (Fin m) K U) (bW:Module.Basis (Fin n) K W)
    (hB:∀i j,j < i → bW.repr (d.B (bW j)) i=0)
    (hA:∀u i j,j ≤ i → bW.repr (d.A u (bW j)) i=0) :
    RankFivePlenaryDegree.Data K m n where
  ua i:=bU.repr d.a i
  uE i j:=2*bU.repr (d.E (bU j)) i
  wd i:=bW.repr d.d i
  wC i j:=2*bW.repr (d.C (bU j)) i
  wμ i j k:=bW.repr (d.μ (bU j) (bU k)) i
  wB i j:=2*bW.repr (d.B (bW j)) i
  wA i u j:=2*bW.repr (d.A (bU u) (bW j)) i
  Bguard i j h:=by simp [hB i j h]
  Aguard i u j h:=by simp [hA (bU u) i j h]

def encode (bU:Module.Basis (Fin m) K U) (bW:Module.Basis (Fin n) K W)
    (x:U×W) : (Fin m→K)×(Fin n→K) :=
  (bU.equivFun x.1,bW.equivFun x.2)

def actualStep (d:RankFiveGeneralBlock.Data K U W) (x:U×W) : U×W :=
  (d.a+(2:K) • d.E x.1,
    d.d+(2:K) • d.C x.1+d.μ x.1 x.1+(2:K) • d.B x.2+(2:K) • d.A x.1 x.2)

theorem step_encode (d:RankFiveGeneralBlock.Data K U W)
    (bU:Module.Basis (Fin m) K U) (bW:Module.Basis (Fin n) K W)
    (hB:∀i j,j < i → bW.repr (d.B (bW j)) i=0)
    (hA:∀u i j,j ≤ i → bW.repr (d.A u (bW j)) i=0) (x:U×W) :
    encode bU bW (actualStep d x)=RankFivePlenaryDegree.stepVal (system d bU bW hB hA) (encode bU bW x) := by
  ext i
  · change bU.repr (d.a+(2:K) • d.E x.1) i=_
    simp only [encode,RankFivePlenaryDegree.stepVal,system,map_add,map_smul,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Module.Basis.equivFun_apply]
    rw [lin_coord bU bU d.E x.1 i,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro j _; ring
  · change bW.repr (d.d+(2:K) • d.C x.1+d.μ x.1 x.1+(2:K) • d.B x.2+(2:K) • d.A x.1 x.2) i=_
    simp only [encode,RankFivePlenaryDegree.stepVal,system,map_add,map_smul,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Module.Basis.equivFun_apply]
    rw [lin_coord bU bW d.C x.1 i,lin_coord bW bW d.B x.2 i,
      bilin_coord bU bU bW d.μ x.1 x.1 i,bilin_coord bU bW bW d.A x.1 x.2 i]
    simp only [Finset.mul_sum,mul_assoc]

def plenary (m:Mul K (Space K U W)) (x:Space K U W) : ℕ→Space K U W
  | 0=>x
  | k+1=>m (plenary m x k) (plenary m x k)

theorem square_actual (m:Mul K (Space K U W)) (d:RankFiveGeneralBlock.Data K U W)
    (h:∀x y,m x y=RankFiveGeneralBlock.formula d x y) (x:U×W) :
    m (xone x.1 x.2) (xone x.1 x.2)=xone (actualStep d x).1 (actualStep d x).2 := by
  rw [h]
  ext <;> simp [RankFiveGeneralBlock.formula,xone,actualStep] <;> module

theorem plenary_actual (m:Mul K (Space K U W)) (d:RankFiveGeneralBlock.Data K U W)
    (h:∀x y,m x y=RankFiveGeneralBlock.formula d x y) (x:U×W) (k:ℕ) :
    plenary m (xone x.1 x.2) k=xone ((actualStep d)^[k] x).1 ((actualStep d)^[k] x).2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [plenary,ih,square_actual m d h,Function.iterate_succ_apply']

theorem encode_iterate (d:RankFiveGeneralBlock.Data K U W)
    (bU:Module.Basis (Fin m) K U) (bW:Module.Basis (Fin n) K W)
    (hB:∀i j,j < i → bW.repr (d.B (bW j)) i=0)
    (hA:∀u i j,j ≤ i → bW.repr (d.A u (bW j)) i=0)
    (x:U×W) (k:ℕ) :
    encode bU bW ((actualStep d)^[k] x)=
      (RankFivePlenaryDegree.stepVal (system d bU bW hB hA))^[k] (encode bU bW x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',step_encode d bU bW hB hA,ih,Function.iterate_succ_apply']

/-- Every plenary iterate admits actual polynomial coordinates of degree
at most dim W+1, in native coordinates constructed from the W flag.
The source recurrence is tied to literal repeated nonassociative squaring. -/
theorem flag_plenary_degree [FiniteDimensional K U] [FiniteDimensional K W]
    (m:Mul K (Space K U W)) (d:RankFiveGeneralBlock.Data K U W)
    (h:∀x y,m x y=RankFiveGeneralBlock.formula d x y)
    (hf:HasFamilyFlag d.A d.B) :
    ∃n:ℕ,∃bU:Module.Basis (Fin (Module.finrank K U)) K U,
      ∃bW:Module.Basis (Fin n) K W,∃s:RankFivePlenaryDegree.Data K (Module.finrank K U) n,
        Module.finrank K W=n ∧
        (∀k, (∀i,((RankFivePlenaryDegree.iterate s k).1 i).totalDegree≤n+1) ∧
             (∀j,((RankFivePlenaryDegree.iterate s k).2 j).totalDegree≤n+1)) ∧
        (∀u w k,RankFivePlenaryDegree.evalState (bU.equivFun u) (bW.equivFun w)
            (RankFivePlenaryDegree.iterate s k) =
            encode bU bW (plenary m (xone u w) k).2) := by
  obtain ⟨n,bW,hn,hB,hA⟩:=flag_basis d.A d.B hf
  let bU:=Module.finBasis K U
  let s:=system d bU bW hB hA
  refine ⟨n,bU,bW,s,hn,RankFivePlenaryDegree.iterate_global_bound s,?_⟩
  intro u w k
  rw [RankFivePlenaryDegree.eval_iterate,plenary_actual m d h (u,w) k]
  exact (encode_iterate d bU bW hB hA (u,w) k).symm

#print axioms flag_basis
#print axioms step_encode
#print axioms plenary_actual
#print axioms flag_plenary_degree
end RankFivePlenaryBridge
