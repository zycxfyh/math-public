import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
Definition-only native semantic projection of the original model.
The types below are the same literal pp/train/Conditions recursions and
fields as the user-owned preceding 4.38 source. No prior .olean is used.
This file is a 4.35-pinned candidate until separately compiled.
-/
noncomputable section
namespace Q0Native
open scoped BigOperators
variable {K V:Type*}[Field K][AddCommGroup V][Module K V]

abbrev Mul(K V:Type*)[Field K][AddCommGroup V][Module K V]:=V→ₗ[K]V→ₗ[K]V

def pp(m:Mul K V)(x:V):ℕ→V
  | 0=>x
  | i+1=>m x (pp m x i)

@[simp] theorem pp_zero(m:Mul K V)(x:V):pp m x 0=x:=rfl
theorem pp_succ(m:Mul K V)(x:V)(i:ℕ):pp m x (i+1)=m x (pp m x i):=rfl

def plenary(m:Mul K V)(x:V):ℕ→V
  | 0=>x
  | i+1=>m (plenary m x i) (plenary m x i)

def Baric(m:Mul K V)(ω:V→ₗ[K]K):Prop:=∀x y,ω (m x y)=ω x*ω y

def TrainAt(m:Mul K V)(ω:V→ₗ[K]K)(r:ℕ):Prop:=
  ∃c:ℕ→K,∀x:V,pp m x r+∑i∈Finset.range r,(c i*(ω x)^(r-i)) • pp m x i=0

def RankAtMostFive(m:Mul K V)(ω:V→ₗ[K]K):Prop:=∃r≤4,TrainAt m ω r

def PlenaryAt(m:Mul K V)(ω:V→ₗ[K]K)(r:ℕ):Prop:=
  ∃c:ℕ→K,∀x:V,ω x=1→plenary m x r+∑i∈Finset.range r,c i • plenary m x i=0

structure Split(ω:V→ₗ[K]K)(E N:V)(W:Submodule K V):Prop where
  weightE:ω E=1
  weightN:ω N=0
  Wker:W≤LinearMap.ker ω
  n_not:N∉W
  spanN:Submodule.span K {N}⊔W=LinearMap.ker ω

def OriginalGenerated(m:Mul K V)(E:V):Prop:=
  ∀S:Submodule K V,E∈S→(∀x∈S,∀y∈S,m x y∈S)→S=⊤

structure Conditions(m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V):Prop where
  split:Split ω E N S
  comm:∀x y,m x y=m y x
  baric:Baric m ω
  eStable:∀x∈S,m E x∈S
  Nsquare:∀x∈LinearMap.ker ω,∀y∈LinearMap.ker ω,m x y∈S
  Wsquare:∀x∈S,∀y∈S,m x y=0
  gen:OriginalGenerated m E
  rank:RankAtMostFive m ω

/-- Elementary padding of a literal homogeneous train identity. -/
theorem train_succ(m:Mul K V)(ω:V→ₗ[K]K){r:ℕ}(h:TrainAt m ω r):TrainAt m ω (r+1):=by
  obtain ⟨c,hc⟩:=h
  let c':ℕ→K:=fun i=>if i=0 then 0 else c (i-1)
  refine ⟨c',?_⟩
  intro x
  have hh:=congrArg (m x) (hc x)
  simp only [map_add,map_sum,map_smul,map_zero,←pp_succ] at hh
  rw [Finset.sum_range_succ']
  simpa [c',Nat.succ_sub_succ_eq_sub] using hh

theorem rank_pad(m:Mul K V)(ω:V→ₗ[K]K)(h:RankAtMostFive m ω):TrainAt m ω 4:=by
  obtain ⟨r,hr,ht⟩:=h
  obtain ⟨n,hn⟩:=Nat.exists_eq_add_of_le hr
  rw [hn]
  clear hn
  induction n with
  | zero=>simpa using ht
  | succ n ih=>exact train_succ m ω ih

/-- Obtain the single cubic relation on consecutive principal defects
directly using a true weight-one idempotent to eliminate c0. -/
theorem cubic_differences(m:Mul K V)(ω:V→ₗ[K]K)
    (p:V)(hp:ω p=1)(hpp:m p p=p)(h:TrainAt m ω 4):
    ∃q2 q1 q0:K,∀x:V,ω x=1→
      (pp m x 4-pp m x 3)+q2 • (pp m x 3-pp m x 2)+
      q1 • (pp m x 2-pp m x 1)+q0 • (pp m x 1-pp m x 0)=0:=by
  obtain ⟨c,hc⟩:=h
  have hppp(i:ℕ):pp m p i=p:=by
    induction i with
    | zero=>rfl
    | succ i ih=>rw [pp,ih,hpp]
  have hh:=congrArg ω (hc p)
  have hsum:(1:K)+c 0+c 1+c 2+c 3=0:=by
    simpa [hppp,hp,Finset.sum_range_succ,map_add,map_smul,smul_eq_mul,
      add_assoc,add_comm,add_left_comm] using hh
  have h0:c 0=-(1+c 3+c 2+c 1):=by linear_combination hsum
  refine ⟨1+c 3,1+c 3+c 2,1+c 3+c 2+c 1,?_⟩
  intro x hx
  have hv:pp m x 4+c 3 • pp m x 3+c 2 • pp m x 2+c 1 • pp m x 1+c 0 • pp m x 0=0:=by
    calc
      _=pp m x 4+∑i∈Finset.range 4,(c i*(ω x)^(4-i)) • pp m x i:=by
        norm_num [Finset.sum_range_succ,hx] <;> abel
      _=0:=hc x
  rw [h0] at hv
  linear_combination (norm:=module) hv

/-- Intrinsic zero action on N/W: E*N∈S implies E·kerω⊆S. -/
theorem allN_E(m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Conditions m ω E N S)(hzero:m E N∈S)(y:V)(hy:y∈LinearMap.ker ω):m E y∈S:=by
  rw [←h.split.spanN] at hy
  obtain ⟨u,hu,w,hw,hadd⟩:=Submodule.mem_sup.mp hy
  obtain ⟨t,rfl⟩:=Submodule.mem_span_singleton.mp hu
  rw [←hadd,map_add,map_smul]
  exact S.add_mem (S.smul_mem _ hzero) (h.eStable w hw)

/-- Recenter at actual p. All p·kerω belongs to the original S. -/
theorem allN_p(m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Conditions m ω E N S)(hzero:m E N∈S)(p:V)(hp:ω p=1)
    (y:V)(hy:y∈LinearMap.ker ω):m p y∈S:=by
  have hPE:p-E∈LinearMap.ker ω:=by
    change ω (p-E)=0
    rw [map_sub,hp,h.split.weightE,sub_self]
  have ha:=allN_E m ω E N S h hzero y hy
  have hb:=h.Nsquare (p-E) hPE y hy
  have he:m p y=m E y+m (p-E) y:=by
    simp [map_sub,LinearMap.sub_apply] <;> abel
  rw [he]
  exact S.add_mem ha hb

theorem square_tail(m:Mul K V)(S:Submodule K V)(p:V)
    (hcomm:∀x y,m x y=m y x)(hWW:∀x∈S,∀y∈S,m x y=0)
    (hpp:m p p=p)(w:V)(hw:w∈S):
    m (p+w) (p+w)=p+(2:K) • m p w:=by
  simp [map_add,LinearMap.add_apply,hpp,hcomm w p,hWW w hw w hw] <;> module

theorem first_tail(m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Conditions m ω E N S)(hzero:m E N∈S)(p:V)(hp:ω p=1)(hpp:m p p=p)
    (x:V)(hx:ω x=1):m x x-p∈S:=by
  let n':=x-p
  have hn:n'∈LinearMap.ker ω:=by
    change ω (x-p)=0
    rw [map_sub,hx,hp,sub_self]
  have hn1:=allN_p m ω E N S h hzero p hp n' hn
  have hn2:=h.Nsquare n' hn n' hn
  have he:x=p+n':=by unfold n';abel
  have hf:m x x-p=(2:K) • m p n'+m n' n':=by
    rw [he]
    simp [map_add,LinearMap.add_apply,hpp,h.comm n' p] <;> module
  rw [hf]
  exact S.add_mem (S.smul_mem _ hn1) hn2

/-- Principal defects at p+w propagate by the fixed T=m p, because
the whole square-zero subspace is invariant. -/
theorem principal_tail_diff(m:Mul K V)(S:Submodule K V)(p:V)
    (hcomm:∀x y,m x y=m y x)(hWW:∀x∈S,∀y∈S,m x y=0)
    (hStable:∀y∈S,m p y∈S)(hpp:m p p=p)(w:V)(hw:w∈S)(i:ℕ):
    let d:=m (p+w) (p+w)-(p+w)
    pp m (p+w) (i+1)-pp m (p+w) i=((m p)^i) d:=by
  let d:=m (p+w) (p+w)-(p+w)
  have hd:d∈S:=by
    have he:d=(2:K) • m p w-w:=by
      unfold d
      rw [square_tail m S p hcomm hWW hpp w hw]
      abel
    rw [he]
    exact S.sub_mem (S.smul_mem _ (hStable w hw)) hw
  have hmem(k:ℕ):((m p)^k) d∈S:=by
    induction k with
    | zero=>simpa using hd
    | succ k ih=>rw [pow_succ',Module.End.mul_apply];exact hStable _ ih
  induction i with
  | zero=>change pp m (p+w) 1-pp m (p+w) 0=((m p)^0) d;rw [pow_zero,Module.End.one_apply];rfl
  | succ i ih=>
    change pp m (p+w) (i+1)-pp m (p+w) i=((m p)^i) d at ih
    change m (p+w) (pp m (p+w) (i+1)) - m (p+w) (pp m (p+w) i)=((m p)^(i+1)) d
    rw [←map_sub,ih,pow_succ',Module.End.mul_apply]
    rw [map_add,LinearMap.add_apply,hWW w hw _ (hmem i),add_zero]

theorem plenary_tail(m:Mul K V)(S:Submodule K V)(p:V)
    (hcomm:∀x y,m x y=m y x)(hWW:∀x∈S,∀y∈S,m x y=0)
    (hStable:∀y∈S,m p y∈S)(hpp:m p p=p)(w:V)(hw:w∈S)(i:ℕ):
    plenary m (p+w) i=p+(((2:K) • m p)^i) w:=by
  let C:= (2:K) • m p
  have hMem(k:ℕ):(C^k) w∈S:=by
    induction k with
    | zero=>simpa using hw
    | succ k ih=>
      rw [pow_succ',Module.End.mul_apply]
      exact S.smul_mem _ (hStable _ ih)
  induction i with
  | zero=>change p+w=p+(C^0) w;rw [pow_zero,Module.End.one_apply]
  | succ i ih=>
    rw [plenary,ih,square_tail m S p hcomm hWW hpp _ (hMem i),pow_succ',
      Module.End.mul_apply]
    rfl

theorem plenary_tail_diff(m:Mul K V)(S:Submodule K V)(p:V)
    (hcomm:∀x y,m x y=m y x)(hWW:∀x∈S,∀y∈S,m x y=0)
    (hStable:∀y∈S,m p y∈S)(hpp:m p p=p)(w:V)(hw:w∈S)(i:ℕ):
    let d:=m (p+w) (p+w)-(p+w)
    plenary m (p+w) (i+1)-plenary m (p+w) i=(((2:K) • m p)^i) d:=by
  let C:=(2:K) • m p
  let d:=m (p+w) (p+w)-(p+w)
  have he:d=C w-w:=by
    unfold d C
    rw [square_tail m S p hcomm hWW hpp w hw,LinearMap.smul_apply]
    abel
  change plenary m (p+w) (i+1)-plenary m (p+w) i=(C^i) d
  rw [plenary_tail m S p hcomm hWW hStable hpp w hw,
    plenary_tail m S p hcomm hWW hStable hpp w hw,he,map_sub]
  change p+(C^(i+1)) w-(p+(C^i) w)=(C^i) (C w)-(C^i) w
  rw [pow_succ,Module.End.mul_apply]
  abel

theorem plenary_shift(m:Mul K V)(x:V)(i:ℕ):
    plenary m (m x x) i=plenary m x (i+1):=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change m (plenary m (m x x) i) (plenary m (m x x) i)=m (plenary m x (i+1)) (plenary m x (i+1))
    rw [ih]

/-- Complete q=0 upper under the literal original structural conditions.
No 4.38 objects, polynomial or feature-state implementation required. -/
theorem q0_upper(m:Mul K V)(ω:V→ₗ[K]K)(E N:V)(S:Submodule K V)
    (h:Conditions m ω E N S)
    (hzero:m E N∈S)(hi:∃p:V,ω p=1∧m p p=p):PlenaryAt m ω 5:=by
  obtain ⟨p,hp,hpp⟩:=hi
  obtain ⟨q2,q1,q0,hCubic⟩:=cubic_differences m ω p hp hpp (rank_pad m ω h.rank)
  have hStable(y:V)(hy:y∈S):m p y∈S:=allN_p m ω E N S h hzero p hp y (h.split.Wker hy)
  let c:ℕ→K:=fun i=>if i=4 then 2*q2-1 else if i=3 then 4*q1-2*q2 else
    if i=2 then 8*q0-4*q1 else if i=1 then -8*q0 else 0
  refine ⟨c,?_⟩
  intro x hx
  let w:=m x x-p
  have hw:w∈S:=first_tail m ω E N S h hzero p hp hpp x hx
  have hY:ω (p+w)=1:=by
    have hz:ω w=0:=h.split.Wker hw
    simp [map_add,hp,hz]
  let d:=m (p+w) (p+w)-(p+w)
  let T:=m p
  let C:=(2:K) • T
  have hcp:=hCubic (p+w) hY
  rw [principal_tail_diff m S p h.comm h.Wsquare hStable hpp w hw 3,
      principal_tail_diff m S p h.comm h.Wsquare hStable hpp w hw 2,
      principal_tail_diff m S p h.comm h.Wsquare hStable hpp w hw 1,
      principal_tail_diff m S p h.comm h.Wsquare hStable hpp w hw 0] at hcp
  have hcd:(C^3) d+(2*q2) • (C^2) d+(4*q1) • C d+(8*q0) • d=0:=by
    simp [C,T,d,pow_succ,Module.End.mul_apply,Module.End.one_apply,
      LinearMap.smul_apply,map_smul,smul_smul] at hcp ⊢
    linear_combination (norm:=module) (8:K) • hcp
  have htail:(plenary m (p+w) 4-plenary m (p+w) 3)+
      (2*q2) • (plenary m (p+w) 3-plenary m (p+w) 2)+
      (4*q1) • (plenary m (p+w) 2-plenary m (p+w) 1)+
      (8*q0) • (plenary m (p+w) 1-plenary m (p+w) 0)=0:=by
    simp only [plenary_tail_diff m S p h.comm h.Wsquare hStable hpp w hw]
    simpa [C,T,d] using hcd
  have he:p+w=m x x:=by unfold w;abel
  rw [he] at htail
  simp only [plenary_shift] at htail
  norm_num [c,Finset.sum_range_succ] <;> linear_combination (norm:=module) htail

/-- Literal shift padding for universal weight-one plenary recurrences. -/
theorem plenary_succ(m:Mul K V)(ω:V→ₗ[K]K)(hb:Baric m ω){r:ℕ}
    (h:PlenaryAt m ω r):PlenaryAt m ω (r+1):=by
  obtain ⟨c,hc⟩:=h
  let c':ℕ→K:=fun i=>if i=0 then 0 else c (i-1)
  refine ⟨c',?_⟩
  intro x hx
  have hxx:ω (m x x)=1:=by rw [hb,hx,mul_one]
  have hh:=hc (m x x) hxx
  simp only [plenary_shift] at hh
  rw [Finset.sum_range_succ']
  simpa [c',Nat.succ_sub_succ_eq_sub] using hh

#print axioms cubic_differences
#print axioms q0_upper
#print axioms plenary_succ
end Q0Native
