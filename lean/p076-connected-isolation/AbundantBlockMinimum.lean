/- Exact native block-family order when the number of blocks is
large enough that the local pair optimum meets global cuts.
This is an UNCOMPILED candidate, not a universal graph bound. -/
import LocalHyperbolaOptimum
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat

theorem local_order_lower {q r l:ℕ}(hq:2≤q)(hr:2≤r)(hl:2≤l)
    (t s k:Fin q→ℕ)(hp:∀ i,0<t i∧0<s i∧r≤k i)
    (he:(graph t s k).IsEdgeConnected (l:ℕ∞)):
    q*(r+localPairSum l (supportFloor r l))≤Fintype.card (V t s k):=by
  classical
  let d:=supportFloor r l
  have hd:0<d:=by unfold d supportFloor;omega
  have ht:∀ i,0<t i:=fun i=>(hp i).1
  have hs:∀ i,0<s i:=fun i=>(hp i).2.1
  have hk:∀ i,0<k i:=fun i=>by have h:=(hp i).2.2;omega
  have hcap:CutConstraints t s k l:=(edge_iff hq ht hs hk).mp he
  have hlocal:∀ i,r+localPairSum l d≤t i+(s i+k i):=by
    intro i
    have hkr:=(hp i).2.2
    have hdeg:=(hcap i).2.1
    have hspos:=hs i
    let b:=max d (s i)
    have hbpos:0<b:=by unfold b;omega
    have hbd:d≤b:=le_max_left _ _
    have hbs:s i≤b:=le_max_right _ _
    have hprod:l≤t i*b:=(hcap i).1.trans (Nat.mul_le_mul_left _ hbs)
    have hloc:r+b≤s i+k i:=by unfold b d supportFloor;omega
    have hmin:localPairSum l d≤t i+b:=
      (local_pair_minimum (l:=l) (d:=d) (by omega) hd).2.2.2.2.2 (t i) b (ht i) hbpos hbd hprod
    omega
  have hsum:(∑ i:Fin q,(r+localPairSum l d))≤∑ i:Fin q,(t i+(s i+k i)):=
    Finset.sum_le_sum (fun i _=>hlocal i)
  rw [order_eq]
  simpa [variableGraphOrder,Finset.sum_add_distrib,d] using hsum

/-- More sharply, attainment only needs the two remaining actual cuts
at the canonical local pair. This includes q>=l+1 as a clean regime. -/
theorem local_actual_attains {q r l:ℕ}(hq:2≤q)(hr:2≤r)(hl:2≤l)
    (hgate:
      let a:=localPairC l (supportFloor r l)
      let b:=localPairS l (supportFloor r l)
      l≤q*a-1+b ∧ l≤a*(q*a-a)):
    let a:=localPairC l (supportFloor r l)
    let b:=localPairS l (supportFloor r l)
    let t:Fin q→ℕ:=fun _=>a
    let s:Fin q→ℕ:=fun _=>b
    let k:Fin q→ℕ:=fun _=>r
    (∀ i,0<t i∧0<s i∧r≤k i) ∧
    (graph t s k).IsEdgeConnected (l:ℕ∞) ∧
    NativeIsolationExactly (graph t s k) r (2*q) ∧
    (∀ z:ℕ,VertexConnectedAtLeast (graph t s k) z↔z≤min a b) ∧
    Fintype.card (V t s k)=q*(r+localPairSum l (supportFloor r l)):=by
  classical
  let d:=supportFloor r l
  let a:=localPairC l d
  let b:=localPairS l d
  let t:Fin q→ℕ:=fun _=>a
  let s:Fin q→ℕ:=fun _=>b
  let k:Fin q→ℕ:=fun _=>r
  have hd:0<d:=by unfold d supportFloor;omega
  have ho:=local_pair_minimum (l:=l) (d:=d) (by omega) hd
  obtain ⟨ha,hb,hbd,hprod,hsum,hmin⟩:=ho
  have hpos:∀ i,0<t i∧0<s i∧r≤k i:=fun _=>⟨ha,hb,le_rfl⟩
  have ht:∀ i,0<t i:=fun _=>ha
  have hs:∀ i,0<s i:=fun _=>hb
  have hk:∀ i,0<k i:=fun _=>by change 0<r;omega
  have hpriv:l≤r+b-1:=by
    have hdb:d≤b:=hbd
    have h1:l+1-r≤d:=le_max_right _ _
    have h2:l+1-r≤b:=h1.trans hdb
    omega
  have hT:∑ i,t i=q*a:=by simp [t]
  have hcap:CutConstraints t s k l:=fun i=>by
    rw [hT]
    exact ⟨hprod,hpriv,hgate.1,hgate.2⟩
  refine ⟨hpos,(edge_iff hq ht hs hk).mpr hcap,
    exact_isolation ht hs (by omega) (fun _=>le_rfl),?_,?_⟩
  · intro z
    rw [vertex_iff hq ht hk]
    constructor
    · intro hh
      let i:Fin q:=⟨0,by omega⟩
      have hi:=hh i
      exact le_min hi.1 hi.2
    · intro hh i
      exact ⟨hh.trans (min_le_left _ _),hh.trans (min_le_right _ _)⟩
  · rw [order_eq]
    unfold variableGraphOrder
    rw [hT]
    have hloc:∑ i:Fin q,(b+r)=q*(b+r):=by simp
    change q*a+(∑ i:Fin q,(b+r))=q*(r+localPairSum l d)
    rw [hloc,←hsum]
    ring

theorem local_actual_minimum (q r l:ℕ)(hq:2≤q)(hr:2≤r)(hl:2≤l)
    (hgate:
      let a:=localPairC l (supportFloor r l)
      let b:=localPairS l (supportFloor r l)
      l≤q*a-1+b ∧ l≤a*(q*a-a)):
    IsLeast (variableOrdersWith q r l) (q*(r+localPairSum l (supportFloor r l))):=by
  let a:=localPairC l (supportFloor r l)
  let b:=localPairS l (supportFloor r l)
  have h:=local_actual_attains hq hr hl hgate
  refine ⟨⟨(fun _=>a),(fun _=>b),(fun _=>r),h.1,h.2.1,h.2.2.2.2⟩,?_⟩
  intro n hn
  obtain ⟨t,s,k,hp,he,hcard⟩:=hn
  rw [←hcard]
  exact local_order_lower hq hr hl t s k hp he

/-- Closed two-branch formula for all r>=2,l>=2 in the many-block regime
q>=l+1, including the previously uncovered low-l regime. -/
theorem abundant_blocks_minimum (q r l:ℕ)(hq:2≤q)(hr:2≤r)(hl:2≤l)(hql:l+1≤q):
    IsLeast (variableOrdersWith q r l) (q*(r+localPairSum l (supportFloor r l))):=by
  apply local_actual_minimum q r l hq hr hl
  let d:=supportFloor r l
  have hd:0<d:=by unfold d supportFloor;omega
  let a:=localPairC l d
  let b:=localPairS l d
  have ho:=local_pair_minimum (l:=l) (d:=d) (by omega) hd
  obtain ⟨ha,hb,hbd,hprod,hsum,hmin⟩:=ho
  have hqa:q≤q*a:=by
    have hh:q*1≤q*a:=Nat.mul_le_mul_left _ (by omega)
    simpa using hh
  have hqamin:q-1≤(q-1)*a:=by
    have hh:(q-1)*1≤(q-1)*a:=Nat.mul_le_mul_left _ (by omega)
    simpa using hh
  have hcut:(q-1)*a≤a*((q-1)*a):=by
    have hh:1*((q-1)*a)≤a*((q-1)*a):=Nat.mul_le_mul_right _ (by omega)
    simpa using hh
  change l≤q*a-1+b∧l≤a*(q*a-a)
  rw [mul_sub_one q a (by omega)]
  omega

#print axioms local_order_lower
#print axioms local_actual_attains
#print axioms local_actual_minimum
#print axioms abundant_blocks_minimum
end BlockIsolation.Variable

