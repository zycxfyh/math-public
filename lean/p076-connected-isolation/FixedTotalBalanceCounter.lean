/- Fixed-total balanced connectors fail in the low-edge regime:
q=2, r=4, l=4, T=6. Actual native graph order comparison.
Uncompiled candidate, independent of probabilistic/solver claims. -/
import FixedTotalSmallEdge
namespace BlockIsolation.Variable
open Finset SimpleGraph
open scoped BigOperators ENat

def fixedBalancedOrders(q r l T:ℕ):Set ℕ:={n|∃ s k:Fin q→ℕ,
  (∀ i,0<balancedConnectors q T i∧0<s i∧r≤k i)∧
  (graph (balancedConnectors q T) s k).IsEdgeConnected (l:ℕ∞)∧
  Fintype.card (V (balancedConnectors q T) s k)=n}

def counterConnectors(i:Fin 2):ℕ:=if i.val=0 then 2 else 4
def counterSupports(i:Fin 2):ℕ:=if i.val=0 then 2 else 1
def counterPrivates(_i:Fin 2):ℕ:=4

theorem fixed_counter_witness :
    (∀ i,0<counterConnectors i∧0<counterSupports i∧4≤counterPrivates i)∧
    (∑ i,counterConnectors i)=6∧
    (graph counterConnectors counterSupports counterPrivates).IsEdgeConnected (4:ℕ∞)∧
    ¬(graph counterConnectors counterSupports counterPrivates).IsEdgeConnected (5:ℕ∞)∧
    NativeIsolationExactly (graph counterConnectors counterSupports counterPrivates) 4 4∧
    (∀ z:ℕ,VertexConnectedAtLeast (graph counterConnectors counterSupports counterPrivates) z↔z≤1)∧
    Fintype.card (V counterConnectors counterSupports counterPrivates)=17:=by
  have hp:∀ i,0<counterConnectors i∧0<counterSupports i∧4≤counterPrivates i:=by
    intro i;fin_cases i <;> decide
  have ht:∀ i,0<counterConnectors i:=fun i=>(hp i).1
  have hs:∀ i,0<counterSupports i:=fun i=>(hp i).2.1
  have hk:∀ i,0<counterPrivates i:=fun i=>by have h:=(hp i).2.2;omega
  have hT:(∑ i,counterConnectors i)=6:=by norm_num [Fin.sum_univ_two,counterConnectors]
  have hc:CutConstraints counterConnectors counterSupports counterPrivates 4:=by
    intro i;rw [hT];fin_cases i <;> decide
  refine ⟨hp,hT,(edge_iff (by decide) ht hs hk).mpr hc,?_,
    exact_isolation ht hs (by decide) (fun i=>(hp i).2.2),?_,?_⟩
  · intro h
    have hh:=((edge_iff (l:=5) (by decide) ht hs hk).mp h (0:Fin 2)).1
    change 5≤2*2 at hh;omega
  · intro z
    rw [vertex_iff (by decide) ht hk]
    constructor
    · intro h;exact (h (1:Fin 2)).2
    · intro h i;fin_cases i <;> (simp [counterConnectors,counterSupports];omega)
  · rw [order_eq]
    norm_num [variableGraphOrder,Fin.sum_univ_two,counterConnectors,counterSupports,counterPrivates]

theorem fixed_total_6_least17 : IsLeast (fixedTotalOrders 2 4 4 6) 17:=by
  have h:=fixed_counter_witness
  refine ⟨⟨counterConnectors,counterSupports,counterPrivates,h.1,h.2.1,h.2.2.1,h.2.2.2.2.2.2⟩,?_⟩
  intro n hn
  obtain ⟨t,s,k,hp,hT,he,hN⟩:=hn
  have ht:∀ i,0<t i:=fun i=>(hp i).1
  have hs:∀ i,0<s i:=fun i=>(hp i).2.1
  have hk:∀ i,0<k i:=fun i=>by have hh:=(hp i).2.2;omega
  have hc:CutConstraints t s k 4:=(edge_iff (by decide) ht hs hk).mp he
  have hT':t 0+t 1=6:=by simpa [Fin.sum_univ_two] using hT
  have hN':n=6+(s 0+k 0)+(s 1+k 1):=by
    rw [←hN,order_eq]
    unfold variableGraphOrder
    rw [hT,Fin.sum_univ_two]
    omega
  have hl0:5≤s 0+k 0:=by have hh:=(hc 0).2.1;omega
  have hl1:5≤s 1+k 1:=by have hh:=(hc 1).2.1;omega
  by_contra! hsmall
  have hk0:4≤k 0:=(hp 0).2.2
  have hk1:4≤k 1:=(hp 1).2.2
  have hs0:s 0=1:=by have hh:=hs 0;omega
  have hs1:s 1=1:=by have hh:=hs 1;omega
  have hh0:=(hc 0).1
  have hh1:=(hc 1).1
  rw [hs0,mul_one] at hh0
  rw [hs1,mul_one] at hh1
  omega

theorem balanced_total_6_least18 : IsLeast (fixedBalancedOrders 2 4 4 6) 18:=by
  classical
  let t:=balancedConnectors 2 6
  have ht3(i:Fin 2):t i=3:=by simp [t,balancedConnectors]
  have ht:∀ i,0<t i:=fun i=>by rw [ht3];decide
  have hT:(∑ i,t i)=6:=balanced_sum (by decide)
  let s:Fin 2→ℕ:=fun _=>2
  let k:Fin 2→ℕ:=fun _=>4
  have hcap:CutConstraints t s k 4:=by
    intro i;rw [hT,ht3];decide
  have he:=(edge_iff (by decide) ht (fun _=>by decide : ∀ i,0<s i)
    (fun _=>by decide : ∀ i,0<k i)).mpr hcap
  refine ⟨⟨s,k,fun i=>⟨ht i,by decide,by decide⟩,he,?_⟩,?_⟩
  · rw [order_eq]
    unfold variableGraphOrder
    rw [hT];norm_num [Fin.sum_univ_two,s,k]
  · intro n hn
    obtain ⟨s',k',hp',he',hN⟩:=hn
    have hs':∀ i,0<s' i:=fun i=>(hp' i).2.1
    have hk':∀ i,0<k' i:=fun i=>by have hh:=(hp' i).2.2;omega
    have hc':CutConstraints t s' k' 4:=(edge_iff (by decide) ht hs' hk').mp he'
    have hs2:∀ i,2≤s' i:=by
      intro i;have hh:=(hc' i).1;rw [ht3] at hh;omega
    have hloc:∀ i,6≤s' i+k' i:=fun i=>by have h1:=hs2 i;have h2:=(hp' i).2.2;omega
    have hsum:(∑ i:Fin 2,(6:ℕ))≤∑ i,(s' i+k' i):=Finset.sum_le_sum (fun i _=>hloc i)
    have hsum':12≤∑ i,(s' i+k' i):=by simpa using hsum
    rw [←hN,order_eq]
    unfold variableGraphOrder
    change 18≤(∑ i,t i)+∑ i,(s' i+k' i)
    rw [hT];omega

theorem fixed_total_balance_failure :
    IsLeast (fixedTotalOrders 2 4 4 6) 17∧
    IsLeast (fixedBalancedOrders 2 4 4 6) 18 ∧
    17∉fixedBalancedOrders 2 4 4 6 := by
  refine ⟨fixed_total_6_least17,balanced_total_6_least18,?_⟩
  intro h
  have hh:=balanced_total_6_least18.2 h;omega

/-- The fixed T=6 failure is not a global failure: T=4 yields the
true least order 16 in this same q=2,r=4,l=4 family. -/
theorem global_counter_parameters_minimum : IsLeast (variableOrdersWith 2 4 4) 16:=by
  have hp:twoPartMinimum 4=4:=by
    unfold twoPartMinimum
    exact connectorMinimum_from_adjacent (by decide)
      (by unfold feasibleTotal balancedCapacity;decide)
      (by unfold balancedCapacity;decide)
  have ha:localPairC 4 (supportFloor 4 4)=2:=by simp [localPairC,localPairS,supportFloor,hp]
  have hb:localPairS 4 (supportFloor 4 4)=2:=by simp [localPairS,supportFloor,hp]
  have hgate:
      let a:=localPairC 4 (supportFloor 4 4)
      let b:=localPairS 4 (supportFloor 4 4)
      4≤2*a-1+b∧4≤a*(2*a-a):=by rw [ha,hb];decide
  simpa [localPairSum,supportFloor,hp] using
    local_actual_minimum 2 4 4 (by decide) (by decide) (by decide) hgate

#print axioms fixed_counter_witness
#print axioms fixed_total_6_least17
#print axioms balanced_total_6_least18
#print axioms fixed_total_balance_failure
#print axioms global_counter_parameters_minimum
end BlockIsolation.Variable

