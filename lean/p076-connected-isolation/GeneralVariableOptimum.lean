/- P076 general large-edge-threshold optimum in the actual block family.
Uncompiled source candidate; no claim about universal graph upper bounds. -/
import BalancedConnectorCapacity
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat

/-- Explicit order set with a variable clique isolation parameter r. -/
def variableOrdersWith (q r l:ℕ):Set ℕ:={n|∃ t s k:Fin q→ℕ,
  (∀ x,0<t x∧0<s x∧r≤k x)∧(graph t s k).IsEdgeConnected (l:ℕ∞)∧
  Fintype.card (V t s k)=n}

noncomputable def optimumTotal (q r l:ℕ)(hq:2≤q):ℕ :=
  max (connectorMinimum q l hq) (max (2*q) r)

theorem general_order_lower {q r l:ℕ}(hq:2≤q)(hr:2≤r)
    (t s k:Fin q→ℕ)(hp:∀ x,0<t x∧0<s x∧r≤k x)
    (he:(graph t s k).IsEdgeConnected (l:ℕ∞)):
    q*(l+1)+optimumTotal q r l hq≤Fintype.card (V t s k):=by
  classical
  let T:ℕ:=∑ i,t i
  let U:ℕ:=∑ i,(s i+k i)
  have hT:q≤T:=by
    have hh:(∑ i:Fin q,(1:ℕ))≤T:=Finset.sum_le_sum (fun i _=>by have h:=(hp i).1;omega)
    simpa using hh
  have hk:∀ i,0<k i:=fun i=>by have h:=(hp i).2.2;omega
  have hcap:CutConstraints t s k l:=(edge_iff hq (fun i=>(hp i).1) (fun i=>(hp i).2.1) hk).mp he
  have hbal:l≤balancedCapacity q T :=
    capacity_bound hq t (fun i=>(hcap i).2.2.2)
  have hM:connectorMinimum q l hq≤T:=(connectorMinimum_spec q l hq).2 ⟨hT,hbal⟩
  have hlocal:∀ i,l+1≤s i+k i:=by
    intro i
    have h:=(hcap i).2.1
    have hk':=hk i
    omega
  have hU:q*(l+1)≤U:=by
    have hh:(∑ i:Fin q,(l+1))≤U:=Finset.sum_le_sum (fun i _=>hlocal i)
    simpa using hh
  have hfirst:q*(l+1)+connectorMinimum q l hq≤T+U:=by omega
  -- Even if a tiny total T passes the cut product, t_i=1 forces a
  -- larger support clique. Each whole block has at least l+3 vertices.
  have hblock:∀ i,l+3≤t i+(s i+k i):=by
    intro i; have hpos:=(hp i).1
    by_cases ht:2≤t i
    · have hx:=hlocal i; omega
    · have ht':t i=1:=by omega
      have hb:=(hcap i).1
      rw [ht',one_mul] at hb
      have hkr:=(hp i).2.2
      omega
  have hsumblock:(∑ i:Fin q,(l+3))≤∑ i:Fin q,(t i+(s i+k i)):=
    Finset.sum_le_sum (fun i _=>hblock i)
  have htwice:q*(l+1)+2*q≤T+U:=by
    have hh:q*(l+3)≤T+U:=by simpa [Finset.sum_add_distrib,T,U] using hsumblock
    rw [show q*(l+3)=q*(l+1)+2*q by ring] at hh
    exact hh
  -- If T<r, connector degree forces additional supports in every block.
  have hthird:q*(l+1)+r≤T+U:=by
    by_cases hR:r≤T
    · omega
    · have htr:T<r:=by omega
      have hlarge:∀ i,l+1+(r-T)≤s i+k i:=by
        intro i
        have hh:=(hcap i).2.2.1
        have hkr:=(hp i).2.2
        change l≤T-1+s i at hh
        omega
      have hsum:(∑ i:Fin q,(l+1+(r-T)))≤U:=Finset.sum_le_sum (fun i _=>hlarge i)
      have hmul:q*(l+1+(r-T))≤U:=by simpa using hsum
      rw [Nat.mul_add] at hmul
      have hdiff:r-T≤q*(r-T):=by
        have hh:1*(r-T)≤q*(r-T):=Nat.mul_le_mul_right _ (by omega)
        simpa using hh
      omega
  rw [order_eq]
  change q*(l+1)+optimumTotal q r l hq≤T+U
  unfold optimumTotal
  omega

/-- Attainment, with true edge threshold l (and not l+1), native total
r-clique isolation 2q, and an exact vertex threshold. -/
theorem general_actual_attained {q r l:ℕ}(hq:2≤q)(hr:2≤r)(hl:2*r-2≤l):
    let M:=optimumTotal q r l hq
    let t:=balancedConnectors q M
    let s:Fin q→ℕ:=fun _=>l+1-r
    let k:Fin q→ℕ:=fun _=>r
    (∀ x,0<t x∧0<s x∧r≤k x) ∧
    (graph t s k).IsEdgeConnected (l:ℕ∞) ∧
    ¬(graph t s k).IsEdgeConnected ((l+1:ℕ):ℕ∞) ∧
    NativeIsolationExactly (graph t s k) r (2*q) ∧
    (∀ z:ℕ,VertexConnectedAtLeast (graph t s k) z ↔ z≤min (M/q) (l+1-r)) ∧
    Fintype.card (V t s k)=q*(l+1)+M:=by
  classical
  let M:=optimumTotal q r l hq
  let t:=balancedConnectors q M
  let s:Fin q→ℕ:=fun _=>l+1-r
  let k:Fin q→ℕ:=fun _=>r
  have hM:connectorMinimum q l hq≤M:=by unfold M optimumTotal;omega
  have h2q:2*q≤M:=by unfold M optimumTotal;omega
  have hrM:r≤M:=by unfold M optimumTotal;omega
  have hqp:0<q:=by omega
  have hsum:∑ i,t i=M:=balanced_sum hqp
  have ha:2≤M/q:=(Nat.le_div_iff_mul_le hqp).mpr h2q
  have ht:∀ i,2≤t i:=fun i=>ha.trans (balanced_each_ge q M i)
  have hs:∀ i,0<s i:=fun i=>by change 0<l+1-r;omega
  have hk:∀ i,0<k i:=fun i=>by change 0<r;omega
  obtain ⟨i0,hmin⟩:=balanced_min_attained (T:=M) hqp
  have hcapM:l≤balancedCapacity q M:=by
    have hspec:feasibleTotal q l (connectorMinimum q l hq):=(connectorMinimum_spec q l hq).1
    exact hspec.2.trans (balancedCapacity_mono hq hM)
  have hcap:CutConstraints t s k l:=by
    intro i
    rw [hsum]
    have hbridge:2*(l+1-r)≤t i*(l+1-r):=Nat.mul_le_mul_right _ (ht i)
    refine ⟨?_,?_,?_,?_⟩
    · change l≤t i*(l+1-r); omega
    · change l≤r+(l+1-r)-1; omega
    · change l≤M-1+(l+1-r); omega
    · exact hcapM.trans (balanced_each_capacity hq i)
  have hpos:∀ i,0<t i∧0<s i∧r≤k i:=fun i=>⟨by have h:=ht i;omega,hs i,le_rfl⟩
  have ht0:∀ i,0<t i:=fun i=>(hpos i).1
  have he:=(edge_iff (l:=l) hq ht0 hs hk).mpr hcap
  refine ⟨hpos,he,?_,exact_isolation ht0 hs (by omega) (fun i=>(hpos i).2.2),?_,?_⟩
  · intro hn
    have hh:=((edge_iff (l:=l+1) hq ht0 hs hk).mp hn i0).2.1
    change l+1≤r+(l+1-r)-1 at hh
    omega
  · intro z
    rw [vertex_iff hq ht0 hk]
    constructor
    · intro hh
      have h:=hh i0
      change z≤balancedConnectors q M i0∧z≤l+1-r at h
      rw [hmin] at h
      exact le_min h.1 h.2
    · intro hh i
      have h:=balanced_each_ge q M i
      change z≤balancedConnectors q M i∧z≤l+1-r
      exact ⟨(hh.trans (min_le_left _ _)).trans h,hh.trans (min_le_right _ _)⟩
  · rw [order_eq]
    unfold variableGraphOrder
    rw [hsum]
    have hlocal:(∑ i:Fin q,(l+1-r+r))=q*(l+1):=by
      rw [show l+1-r+r=l+1 by omega]
      simp
    change M+(∑ i:Fin q,(l+1-r+r))=q*(l+1)+M
    rw [hlocal]; omega

/-- Exact least order of actual edge-connected block-family graphs,
for every q≥2, r≥3, l≥2r-2. The max accounts for both t_i=1 and T<r. -/
theorem general_actual_minimum (q r l:ℕ)(hq:2≤q)(hr:2≤r)(hl:2*r-2≤l):
    IsLeast (variableOrdersWith q r l) (q*(l+1)+optimumTotal q r l hq):=by
  let M:=optimumTotal q r l hq
  let t:=balancedConnectors q M
  let s:Fin q→ℕ:=fun _=>l+1-r
  let k:Fin q→ℕ:=fun _=>r
  have h:=general_actual_attained hq hr hl
  refine ⟨⟨t,s,k,h.1,h.2.1,h.2.2.2.2.2⟩,?_⟩
  intro n hn
  obtain ⟨t',s',k',hp',he',hcard'⟩:=hn
  rw [←hcard']
  exact general_order_lower hq hr t' s' k' hp' he'

#print axioms general_order_lower
#print axioms general_actual_attained
#print axioms general_actual_minimum
end BlockIsolation.Variable

