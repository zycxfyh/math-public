/- Fixed total connector optimization, original native graph semantics.
For l=2 or 3, the ceiling step is discrete convex in the precise
sense used here: ceil(l/t)=max(1,l+1-t). All proofs are uncompiled. -/
import AbundantBlockMinimum
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat

def fixedTotalOrders (q r l T:ℕ):Set ℕ:={n|∃ t s k:Fin q→ℕ,
  (∀ i,0<t i∧0<s i∧r≤k i)∧
  (∑ i,t i)=T ∧ (graph t s k).IsEdgeConnected (l:ℕ∞)∧Fintype.card (V t s k)=n}

theorem ceil_small {l t:ℕ}(hl:l=2∨l=3)(ht:0<t):
    ceilPos l t=max 1 (l+1-t):=by
  rcases hl with rfl|rfl
  · by_cases h:t=1
    · subst t;decide
    · have h2:2≤t:=by omega
      have he:ceilPos 2 t≤1:=(ceilPos_le_iff ht).mpr (by simpa using h2)
      have hp:=ceilPos_positive (l:=2) (by decide) ht
      omega
  · by_cases h:t=1
    · subst t;decide
    · by_cases h':t=2
      · subst t;decide
      · have h3:3≤t:=by omega
        have he:ceilPos 3 t≤1:=(ceilPos_le_iff ht).mpr (by simpa using h3)
        have hp:=ceilPos_positive (l:=3) (by decide) ht
        omega

theorem fixed_support_small_eq {r l T t:ℕ}(hl:l=2∨l=3)(ht:0<t):
    fixedSupport r l T t=max (fixedSupportFloor r l T) (l+1-t):=by
  have hD:1≤fixedSupportFloor r l T:=by unfold fixedSupportFloor supportFloor;omega
  unfold fixedSupport
  rw [ceil_small hl ht]
  omega

theorem small_support_sum_lower {q r l T:ℕ}(hl:l=2∨l=3)(t:Fin q→ℕ)
    (ht:∀ i,0<t i)(hT:(∑ i,t i)=T):
    max (q*fixedSupportFloor r l T) (q*(l+1)-T)≤∑ i,fixedSupport r l T (t i):=by
  classical
  let D:=fixedSupportFloor r l T
  let F:=fun i:Fin q=>fixedSupport r l T (t i)
  have hF(i:Fin q):F i=max D (l+1-t i):=fixed_support_small_eq hl (ht i)
  have h1:(∑ i:Fin q,D)≤∑ i,F i:=Finset.sum_le_sum (fun i _=>by rw [hF];exact le_max_left _ _)
  have hqD:q*D≤∑ i,F i:=by simpa using h1
  have h2:(∑ i:Fin q,(l+1))≤∑ i:Fin q,(F i+t i):=Finset.sum_le_sum (fun i _=>by rw [hF];omega)
  have he:q*(l+1)≤(∑ i,F i)+T:=by
    simpa [Finset.sum_add_distrib,hT] using h2
  change max (q*D) (q*(l+1)-T)≤∑ i,F i
  omega

theorem small_balanced_support_sum {q r l T:ℕ}(hq:2≤q)(hl:l=2∨l=3)(hT:q≤T):
    (∑ i,fixedSupport r l T (balancedConnectors q T i)) =
      max (q*fixedSupportFloor r l T) (q*(l+1)-T):=by
  classical
  let a:=T/q
  let D:=fixedSupportFloor r l T
  let t:=balancedConnectors q T
  let F:=fun i:Fin q=>fixedSupport r l T (t i)
  have haq:1≤a:=(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hT)
  have ht:∀ i,0<t i:=fun i=>haq.trans (balanced_each_ge q T i)
  have hsum:∑ i,t i=T:=balanced_sum (by omega)
  have hF(i:Fin q):F i=max D (l+1-t i):=fixed_support_small_eq hl (ht i)
  have hlow:max (q*D) (q*(l+1)-T)≤∑ i,F i:=small_support_sum_lower hl t ht hsum
  have hti(i:Fin q):a≤t i ∧ t i≤a+1:=by
    change a≤a+(if i.val<T%q then 1 else 0)∧a+(if i.val<T%q then 1 else 0)≤a+1
    by_cases h:i.val<T%q <;> simp [h]
  by_cases h:l+1≤a+D
  · have he:∀ i,F i=D:=by intro i; rw [hF]; apply max_eq_left; have ht' := (hti i).1;omega
    have hh:(∑ i,F i)=q*D:=by simp [he]
    change (∑ i,F i)=max (q*D) (q*(l+1)-T)
    omega
  · have he:∀ i,F i+t i=l+1:=by
      intro i; rw [hF]; have hh:=(hti i).2
      have hd:1≤D:=by unfold D fixedSupportFloor supportFloor;omega
      omega
    have hsadd:(∑ i,F i)+T=q*(l+1):=by
      rw [←hsum,←Finset.sum_add_distrib]
      simp [he]
    change (∑ i,F i)=max (q*D) (q*(l+1)-T)
    omega

theorem balanced_fixed_attains {q r l T:ℕ}(hq:2≤q)(hr:2≤r)(hfeas:feasibleTotal q l T):
    let t:=balancedConnectors q T
    let s:=fun i=>fixedSupport r l T (t i)
    let k:Fin q→ℕ:=fun _=>r
    (∀ i,0<t i∧0<s i∧r≤k i) ∧
    (∑ i,t i)=T ∧
    (graph t s k).IsEdgeConnected (l:ℕ∞) ∧
    NativeIsolationExactly (graph t s k) r (2*q) ∧
    Fintype.card (V t s k)=T+q*r+∑ i,s i:=by
  classical
  let t:=balancedConnectors q T
  let s:=fun i=>fixedSupport r l T (t i)
  let k:Fin q→ℕ:=fun _=>r
  have hT:0<T:=by have hh:=hfeas.1;omega
  have ha:1≤T/q:=(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hfeas.1)
  have ht:∀ i,0<t i:=fun i=>ha.trans (balanced_each_ge q T i)
  have hsum:∑ i,t i=T:=balanced_sum (by omega)
  have hs:∀ i,0<s i:=fun i=>(fixed_support_attains (r:=r) (l:=l) (T:=T) (ht i) hT (by omega)).1
  have hk:∀ i,0<k i:=fun _=>by change 0<r;omega
  have hpos:∀ i,0<t i∧0<s i∧r≤k i:=fun i=>⟨ht i,hs i,le_rfl⟩
  have hcap:CutConstraints t s k l:=by
    intro i
    rw [hsum]
    have hh:=fixed_support_attains (r:=r) (l:=l) (T:=T) (ht i) hT (by omega)
    exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2,hfeas.2.trans (balanced_each_capacity hq i)⟩
  refine ⟨hpos,hsum,(edge_iff hq ht hs hk).mpr hcap,exact_isolation ht hs (by omega) (fun _=>le_rfl),?_⟩
  rw [order_eq]
  unfold variableGraphOrder
  rw [hsum,Finset.sum_add_distrib]
  simp [k,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Exact least order with prescribed connector total for l=2,3. -/
theorem small_fixed_total_minimum (q r l T:ℕ)(hq:2≤q)(hr:2≤r)(hl:l=2∨l=3)(hf:feasibleTotal q l T):
    IsLeast (fixedTotalOrders q r l T)
      (T+q*r+max (q*fixedSupportFloor r l T) (q*(l+1)-T)):=by
  classical
  have h:=balanced_fixed_attains hq hr hf
  have hS:=small_balanced_support_sum (r:=r) hq hl hf.1
  refine ⟨⟨_,_,_,h.1,h.2.1,h.2.2.1,?_⟩,?_⟩
  · rw [←hS]
    exact h.2.2.2.2
  · intro n hn
    obtain ⟨t,s,k,hp,hT,he,hN⟩:=hn
    have hTpos:0<T:=by have hh:=hf.1;omega
    have ht:∀ i,0<t i:=fun i=>(hp i).1
    have hs:∀ i,0<s i:=fun i=>(hp i).2.1
    have hk:∀ i,0<k i:=fun i=>by have hh:=(hp i).2.2;omega
    have hc:CutConstraints t s k l:=(edge_iff hq ht hs hk).mp he
    have hlocal:∀ i,r+fixedSupport r l T (t i)≤s i+k i:=by
      intro i
      have hh:=(hc i).2.2.1
      rw [hT] at hh
      exact fixed_support_lower (ht i) (hs i) hTpos (hp i).2.2 (hc i).1 (hc i).2.1 hh (by omega)
    have hsum:(∑ i:Fin q,(r+fixedSupport r l T (t i)))≤∑ i,(s i+k i):=
      Finset.sum_le_sum (fun i _=>hlocal i)
    have hsum':q*r+(∑ i,fixedSupport r l T (t i))≤∑ i,(s i+k i):=by
      simpa [Finset.sum_add_distrib] using hsum
    have hlow:=small_support_sum_lower (r:=r) hl t ht hT
    rw [←hN,order_eq]
    unfold variableGraphOrder
    rw [hT]
    omega

#print axioms ceil_small
#print axioms small_balanced_support_sum
#print axioms balanced_fixed_attains
#print axioms small_fixed_total_minimum
end BlockIsolation.Variable

