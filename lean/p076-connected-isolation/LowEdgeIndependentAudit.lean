import FixedTotalBalanceCounter
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat

/-- Any actual fixed-total graph satisfies the balanced capacity
criterion, and conversely a balanced witness always attains the
required threshold, using the exact local support requirement. -/
theorem fixed_total_nonempty_iff (q r l T:ℕ)(hq:2≤q)(hr:2≤r):
    (fixedTotalOrders q r l T).Nonempty↔feasibleTotal q l T:=by
  constructor
  · rintro ⟨n,t,s,k,hpos,hT,he,hn⟩
    have ht:∀ i,0<t i:=fun i=>(hpos i).1
    have hs:∀ i,0<s i:=fun i=>(hpos i).2.1
    have hk:∀ i,0<k i:=fun i=>by have h:=(hpos i).2.2;omega
    have hc:CutConstraints t s k l:=(edge_iff hq ht hs hk).mp he
    have hbal:=capacity_bound hq t (fun i=>(hc i).2.2.2)
    have hsum:(∑ i:Fin q,(1:ℕ))≤∑ i,t i:=Finset.sum_le_sum (fun i _=>ht i)
    rw [hT] at hbal hsum
    exact ⟨by simpa using hsum,hbal⟩
  · intro hf
    have h:=balanced_fixed_attains hq hr hf
    exact ⟨_,_,_,_,h.1,h.2.1,h.2.2.1,rfl⟩

theorem fixed_balanced_subset (q r l T:ℕ)(hq:0<q):
    fixedBalancedOrders q r l T⊆fixedTotalOrders q r l T:=by
  rintro n ⟨s,k,hp,he,hn⟩
  exact ⟨balancedConnectors q T,s,k,hp,balanced_sum hq,he,hn⟩

/-- No balancing penalty at the two lowest nontrivial edge thresholds.
Both least-order statements refer to actual graphs, at the same T. -/
theorem small_fixed_balanced_minima (q r l T:ℕ)(hq:2≤q)(hr:2≤r)(hl:l=2∨l=3)(hf:feasibleTotal q l T):
    let n:=T+q*r+max (q*fixedSupportFloor r l T) (q*(l+1)-T)
    IsLeast (fixedTotalOrders q r l T) n∧IsLeast (fixedBalancedOrders q r l T) n:=by
  have hmin:=small_fixed_total_minimum q r l T hq hr hl hf
  have h:=balanced_fixed_attains hq hr hf
  have hsum:=small_balanced_support_sum (r:=r) hq hl hf.1
  refine ⟨hmin,⟨⟨_,_,h.1,h.2.2.1,?_⟩,?_⟩⟩
  · rw [←hsum]
    exact h.2.2.2.2
  · intro n hn
    exact hmin.2 (fixed_balanced_subset q r l T (by omega) hn)

theorem fixed_total_under4_empty (T:ℕ)(hT:T<4):
    ¬(fixedTotalOrders 2 4 4 T).Nonempty:=by
  intro hn
  have h:feasibleTotal 2 4 T:=(fixed_total_nonempty_iff 2 4 4 T (by decide) (by decide)).mp hn
  have hh:=balancedCapacity_mono (q:=2) (T:=T) (U:=3) (by decide) (by omega)
  have h3:balancedCapacity 2 3=2:=by decide
  rw [h3] at hh
  have hf:=h.2
  omega

theorem fixed_total_4_minima :
    IsLeast (fixedTotalOrders 2 4 4 4) 16∧IsLeast (fixedBalancedOrders 2 4 4 4) 16:=by
  have hf:feasibleTotal 2 4 4:=by unfold feasibleTotal balancedCapacity;decide
  have h:=balanced_fixed_attains (r:=4) (q:=2) (l:=4) (T:=4) (by decide) (by decide) hf
  have hN:4+2*4+(∑ i:Fin 2,fixedSupport 4 4 4 (balancedConnectors 2 4 i))=16:=by
    norm_num [Fin.sum_univ_two,fixedSupport,fixedSupportFloor,supportFloor,ceilPos,balancedConnectors]
  have hcard:=h.2.2.2.2
  rw [hN] at hcard
  have hb:16∈fixedBalancedOrders 2 4 4 4:=⟨_,_,h.1,h.2.2.1,hcard⟩
  refine ⟨⟨fixed_balanced_subset 2 4 4 4 (by decide) hb,?_⟩,⟨hb,?_⟩⟩
  · rintro n ⟨t,s,k,hp,hT,he,hn⟩
    exact global_counter_parameters_minimum.2 ⟨t,s,k,hp,he,hn⟩
  · rintro n ⟨s,k,hp,he,hn⟩
    exact global_counter_parameters_minimum.2 ⟨_,s,k,hp,he,hn⟩

theorem fixed_total_5_minima :
    IsLeast (fixedTotalOrders 2 4 4 5) 17∧IsLeast (fixedBalancedOrders 2 4 4 5) 17:=by
  have hf:feasibleTotal 2 4 5:=by unfold feasibleTotal balancedCapacity;decide
  have h:=balanced_fixed_attains (r:=4) (q:=2) (l:=4) (T:=5) (by decide) (by decide) hf
  have hN:5+2*4+(∑ i:Fin 2,fixedSupport 4 4 5 (balancedConnectors 2 5 i))=17:=by
    norm_num [Fin.sum_univ_two,fixedSupport,fixedSupportFloor,supportFloor,ceilPos,balancedConnectors]
  have hcard:=h.2.2.2.2
  rw [hN] at hcard
  have hb:17∈fixedBalancedOrders 2 4 4 5:=⟨_,_,h.1,h.2.2.1,hcard⟩
  have hlow:∀ n∈fixedTotalOrders 2 4 4 5,17≤n:=by
    rintro n ⟨t,s,k,hp,hT,he,hn⟩
    have ht:∀ i,0<t i:=fun i=>(hp i).1
    have hs:∀ i,0<s i:=fun i=>(hp i).2.1
    have hk:∀ i,0<k i:=fun i=>by have h:=(hp i).2.2;omega
    have hc:CutConstraints t s k 4:=(edge_iff (by decide) ht hs hk).mp he
    have hT':t 0+t 1=5:=by simpa [Fin.sum_univ_two] using hT
    have hN':n=5+(s 0+k 0)+(s 1+k 1):=by
      rw [←hn,order_eq]
      unfold variableGraphOrder
      rw [hT,Fin.sum_univ_two];omega
    have hl0:5≤s 0+k 0:=by have h:=(hc 0).2.1;omega
    have hl1:5≤s 1+k 1:=by have h:=(hc 1).2.1;omega
    have hk0:4≤k 0:=(hp 0).2.2
    have hk1:4≤k 1:=(hp 1).2.2
    have ht0:=ht 0
    have ht1:=ht 1
    by_cases h0:t 0=1
    · have h:=(hc 0).1;rw [h0,one_mul] at h;omega
    · by_cases h1:t 1=1
      · have h:=(hc 1).1;rw [h1,one_mul] at h;omega
      · have h0le:t 0≤3:=by omega
        have h1le:t 1≤3:=by omega
        have hs0:2≤s 0:=by
          by_contra! hh
          have he:s 0=1:=by have h:=hs 0;omega
          have h:=(hc 0).1;rw [he,mul_one] at h;omega
        have hs1:2≤s 1:=by
          by_contra! hh
          have he:s 1=1:=by have h:=hs 1;omega
          have h:=(hc 1).1;rw [he,mul_one] at h;omega
        omega
  exact ⟨⟨fixed_balanced_subset 2 4 4 5 (by decide) hb,hlow⟩,
    ⟨hb,fun _ h=>hlow _ (fixed_balanced_subset 2 4 4 5 (by decide) h)⟩⟩

theorem abundant_low_example24 : IsLeast (variableOrdersWith 3 5 2) 24:=by
  have hp:twoPartMinimum 2=3:=by
    unfold twoPartMinimum
    exact connectorMinimum_from_adjacent (q:=2) (l:=2) (T:=3) (by decide)
      (by unfold feasibleTotal balancedCapacity;decide) (by unfold balancedCapacity;decide)
  simpa [localPairSum,supportFloor,hp] using abundant_blocks_minimum 3 5 2 (by decide) (by decide) (by decide) (by decide)

theorem abundant_active_floor_example340 : IsLeast (variableOrdersWith 17 10 16) 340:=by
  have hp:twoPartMinimum 16=8:=by
    unfold twoPartMinimum
    exact connectorMinimum_from_adjacent (q:=2) (l:=16) (T:=8) (by decide)
      (by unfold feasibleTotal balancedCapacity;decide) (by unfold balancedCapacity;decide)
  simpa [localPairSum,supportFloor,hp,ceilPos] using abundant_blocks_minimum 17 10 16 (by decide) (by decide) (by decide) (by decide)

#check local_pair_minimum
#check local_actual_minimum
#check abundant_blocks_minimum
#check small_fixed_balanced_minima
#check fixed_total_balance_failure
#check global_counter_parameters_minimum
#print axioms local_pair_minimum
#print axioms fixed_support_lower
#print axioms fixed_support_attains
#print axioms local_actual_minimum
#print axioms abundant_blocks_minimum
#print axioms fixed_total_nonempty_iff
#print axioms small_fixed_balanced_minima
#print axioms fixed_total_under4_empty
#print axioms fixed_total_4_minima
#print axioms fixed_total_5_minima
#print axioms fixed_counter_witness
#print axioms fixed_total_balance_failure
#print axioms global_counter_parameters_minimum
#print axioms abundant_low_example24
#print axioms abundant_active_floor_example340
end BlockIsolation.Variable

