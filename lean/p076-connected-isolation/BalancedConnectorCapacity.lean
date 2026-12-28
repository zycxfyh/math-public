/- P076 general variable-size optimum: uncompiled candidate.
Depends on the actual verified block graph/cut theorem. This file proves
the mathematical connector capacity reduction only. -/
import VariableIndependentAudit
namespace BlockIsolation.Variable
open Finset
open scoped BigOperators ENat

def balancedCapacity (q T:ℕ):ℕ := (T/q)*(T-T/q)
def feasibleTotal (q l T:ℕ):Prop := q≤T ∧ l≤balancedCapacity q T

/-- Any total T has some group at most floor(T/q). The product of that
group and its complement cannot exceed the balanced capacity. -/
theorem capacity_bound {q l:ℕ}(hq:2≤q)(t:Fin q→ℕ)
    (h:∀ i,l≤t i*((∑ j,t j)-t i)):
    l≤balancedCapacity q (∑ j,t j):=by
  classical
  let T:ℕ:=∑ i,t i
  let a:=T/q
  have hqp:0<q:=by omega
  have hlt:T<(a+1)*q:=(Nat.div_lt_iff_lt_mul hqp).mp (by change a<a+1;omega)
  have hex:∃ i,t i≤a:=by
    by_contra! hh
    have hsum:(∑ i:Fin q,(a+1))≤T:=Finset.sum_le_sum (fun i _=>by have:=hh i;omega)
    have hmul:q*(a+1)≤T:=by simpa using hsum
    rw [Nat.mul_comm q (a+1)] at hmul
    omega
  obtain ⟨i,hi⟩:=hex
  have h2:2*a≤T:=by
    have hp:a*2≤a*q:=Nat.mul_le_mul_left _ hq
    have ht:a*q≤T:=Nat.div_mul_le_self T q
    rw [Nat.mul_comm a 2] at hp
    omega
  have hcomp:a≤T-a:=by omega
  have hs:a+(T-a)=T:=by omega
  have hmono:=BlockIsolation.cross_product_lower a (T-a) (t i) hi (hi.trans hcomp)
  rw [hs] at hmono
  change l≤a*(T-a)
  exact (h i).trans hmono

/-- Monotonicity under adding total connector vertices. -/
theorem balancedCapacity_mono {q T U:ℕ}(hq:2≤q)(hTU:T≤U):
    balancedCapacity q T≤balancedCapacity q U:=by
  let a:=T/q
  let b:=U/q
  let d:=U-T
  have hqp:0<q:=by omega
  have hab:a≤b:=Nat.div_le_div_right hTU
  have hdU:T+d=U:=by dsimp [d];omega
  have hdq:d≤d*q:=by
    have h:d*1≤d*q:=Nat.mul_le_mul_left _ (by omega)
    simpa using h
  have hlt:T<(a+1)*q:=(Nat.div_lt_iff_lt_mul hqp).mp (by change a<a+1;omega)
  have hU:U<(a+d+1)*q:=by
    rw [show (a+d+1)*q=(a+1)*q+d*q by ring]
    omega
  have hb:b<a+d+1:=(Nat.div_lt_iff_lt_mul hqp).mpr hU
  have hcomp:T-a≤U-b:=by omega
  exact Nat.mul_le_mul hab hcomp

/-- All positive q-labeled group sizes with total T can attain this
capacity exactly by taking floor(T/q) or its successor. -/
def balancedConnectors (q T:ℕ)(i:Fin q):ℕ :=
  T/q + if i.val<T%q then 1 else 0

theorem balanced_sum {q T:ℕ}(hq:0<q):
    (∑ i,balancedConnectors q T i)=T:=by
  classical
  have hmod:T%q<q:=Nat.mod_lt T hq
  have hfilter:(Finset.range q).filter (fun i=>i<T%q)=Finset.range (T%q):=by
    ext i; simp only [Finset.mem_filter,Finset.mem_range]; omega
  have hones:(∑ i:Fin q,(if i.val<T%q then (1:ℕ) else 0))=T%q:=by
    rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>if i<T%q then (1:ℕ) else 0)]
    rw [←Finset.sum_filter,hfilter]
    simp
  unfold balancedConnectors
  rw [Finset.sum_add_distrib,hones]
  simp [Nat.div_add_mod]

theorem balanced_each_ge (q T:ℕ)(i:Fin q):T/q≤balancedConnectors q T i:=by
  unfold balancedConnectors
  omega

theorem balanced_min_attained {q T:ℕ}(hq:0<q):
    ∃ i:Fin q,balancedConnectors q T i=T/q:=by
  let i:Fin q:=⟨T%q,Nat.mod_lt T hq⟩
  refine ⟨i,?_⟩
  simp [balancedConnectors,i]

theorem balanced_each_capacity {q T:ℕ}(hq:2≤q)(i:Fin q):
    balancedCapacity q T≤balancedConnectors q T i*(T-balancedConnectors q T i):=by
  let a:=T/q
  let d:=T%q
  have hdecomp:q*a+d=T:=Nat.div_add_mod T q
  have hquad:2*a≤q*a:=Nat.mul_le_mul_right _ hq
  have hi:a≤balancedConnectors q T i:=balanced_each_ge q T i
  have hcomp:a≤T-balancedConnectors q T i:=by
    unfold balancedConnectors
    change a≤T-(a+if i.val<d then 1 else 0)
    by_cases h:i.val<d
    · simp only [if_pos h]
      omega
    · simp only [if_neg h,Nat.add_zero]
      omega
  have hsize:balancedConnectors q T i≤T:=by
    unfold balancedConnectors
    change a+(if i.val<d then 1 else 0)≤T
    by_cases h:i.val<d
    · simp only [if_pos h]; omega
    · simp only [if_neg h,Nat.add_zero]; omega
  have he:balancedConnectors q T i+(T-balancedConnectors q T i)=T:=by omega
  have hh:=BlockIsolation.cross_product_lower (balancedConnectors q T i)
    (T-balancedConnectors q T i) a hi hcomp
  rw [he] at hh
  exact hh

theorem feasibleTotal_exists {q:ℕ}(hq:2≤q)(l:ℕ):∃ T,feasibleTotal q l T:=by
  let a:=l+1
  let T:=q*a
  have hqp:0<q:=by omega
  have hT:q≤T:=by
    change q≤q*a
    have h:q*1≤q*a:=Nat.mul_le_mul_left _ (by dsimp [a];omega)
    simpa using h
  have hdiv:T/q=a:=Nat.mul_div_cancel_left _ hqp
  have ht:2*a≤T:=Nat.mul_le_mul_right _ hq
  have hc:a≤T-a:=by omega
  have hp:1*a≤a*(T-a):=Nat.mul_le_mul (by dsimp [a];omega) hc
  refine ⟨T,hT,?_⟩
  unfold balancedCapacity
  rw [hdiv]
  simp only [one_mul] at hp
  have ha:l+1=a:=rfl
  change l≤a*(T-a)
  omega

noncomputable def connectorMinimum (q l:ℕ)(hq:2≤q):ℕ:=by
  classical
  exact Nat.find (feasibleTotal_exists hq l)

theorem connectorMinimum_spec (q l:ℕ)(hq:2≤q):
    IsLeast {T|feasibleTotal q l T} (connectorMinimum q l hq):=by
  classical
  unfold connectorMinimum
  exact ⟨Nat.find_spec (feasibleTotal_exists hq l),
    fun _ h=>Nat.find_min' (feasibleTotal_exists hq l) h⟩

theorem connectorMinimum_from_adjacent {q l T:ℕ}(hq:2≤q)
    (hT:feasibleTotal q l T)(hprev:balancedCapacity q (T-1)<l):
    connectorMinimum q l hq=T:=by
  have hs:=connectorMinimum_spec q l hq
  have hle:=hs.2 hT
  apply le_antisymm hle
  by_contra! hn
  have hcap:=balancedCapacity_mono hq (show connectorMinimum q l hq≤T-1 by omega)
  have hm:feasibleTotal q l (connectorMinimum q l hq):=hs.1
  have hh:=hm.2
  omega

#print axioms capacity_bound
#print axioms balancedCapacity_mono
#print axioms balanced_sum
#print axioms balanced_each_capacity
#print axioms connectorMinimum_spec
end BlockIsolation.Variable

