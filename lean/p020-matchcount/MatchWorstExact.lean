import MatchEndpointEpsilon
namespace MatchingCount.SelectionLift
open FullPair

theorem exact_exists {m:Nat} (k:Key m) (ann:Option Nat)
    (hfeas:∃ p:Order m,Legal k ann p) : ∃ C,PathExact k ann C := by
  classical
  let r:=k.val+1
  have hr:0<r:=by dsimp [r];omega
  have hm:r≤2*m:=by dsimp [r];have H:=k.isLt;omega
  obtain ⟨t,hc,hcost⟩:=bound_to_original hr hm (linear_select_100 (2*m) r hr hm)
  have hk:repTarget hr hm=k:=by
    apply Fin.ext
    change r-1=k.val
    dsimp [r]
  let Good:=fun C:Nat=>∃ t:Tree m,Correct k ann [] t ∧ ∀ p,Legal k ann p→actualCost p t≤C
  have hExists:∃ C,Good C:=by
    refine ⟨100*(2*m),t,?_ ,?_⟩
    · intro p hp hs
      rw [←hk]
      exact hc p ⟨hp.1,True.intro⟩ hs
    · intro p hp
      exact hcost p ⟨hp.1,True.intro⟩
  let C:=Nat.find hExists
  refine ⟨C,Nat.find_spec hExists,?_⟩
  intro s hs hsc
  by_cases hz:C=0
  · obtain ⟨p,hp⟩:=hfeas
    have H:=hs p hp
    omega
  · have H:Good (C-1):=⟨s,hsc,fun p hp=>by have hh:=hs p hp;omega⟩
    have hh:=Nat.find_min' hExists H
    change C≤C-1 at hh
    omega

theorem announced_le_ordinary {m C A:Nat} (k:Key m) (ann:Option Nat)
    (hC:PathExact k none C) (hA:PathExact k ann A) : A≤C := by
  by_contra hn
  obtain ⟨t,ht,hcost⟩:=hC.1
  apply hA.2 t
  · intro p hp
    exact lt_of_le_of_lt (hcost p ⟨hp.1,True.intro⟩) (lt_of_not_ge hn)
  · intro p hp hs
    exact ht p ⟨hp.1,True.intro⟩ hs

def WorstExact {m:Nat} (k:Key m) (W:Nat) : Prop :=
  (∃ r, (∃ p:Order m,Legal k (some r) p) ∧ PathExact k (some r) W) ∧
    ∀ r A,(∃ p:Order m,Legal k (some r) p) → PathExact k (some r) A → A≤W

theorem worst_exact_exists {m:Nat} (k:Key m) :
    ∃ C W,PathExact k none C ∧ WorstExact k W ∧ W≤C := by
  classical
  let p:Order m:=fun x=>x
  have hi:Function.Injective p:=fun _ _ h=>h
  obtain ⟨C,hC⟩:=exact_exists k none ⟨p,hi,True.intro⟩
  let Good:=fun A:Nat=>∃ r,(∃ q:Order m,Legal k (some r) q) ∧ PathExact k (some r) A
  let D:Finset Nat:=(Finset.range (C+1)).filter Good
  let r:=pairCount p k
  have hfeas:∃ q:Order m,Legal k (some r) q:=⟨p,hi,rfl⟩
  obtain ⟨A,hA⟩:=exact_exists k (some r) hfeas
  have hAC:=announced_le_ordinary k (some r) hC hA
  have hD:D.Nonempty:=⟨A,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),r,hfeas,hA⟩⟩
  let W:=D.max' hD
  have hW:W∈D:=Finset.max'_mem D hD
  refine ⟨C,W,hC,⟨(Finset.mem_filter.mp hW).2,?_⟩,?_⟩
  · intro r' A' hf hA'
    have hA'C:=announced_le_ordinary k (some r') hC hA'
    have hmem:A'∈D:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),r',hf,hA'⟩
    exact Finset.le_max' D A' hmem
  · have HH:W<C+1:=Finset.mem_range.mp (Finset.mem_filter.mp hW).1
    omega

theorem endpoint_worst_modulus {m M:Nat} (k:Key m) (hk:k.val+1<2*m) (hM:0<M)
    (hsmall:160000*M*M*endpointRank k≤2*m) {C W:Nat}
    (hC:PathExact k none C) (hW:WorstExact k W) :
    W≤C ∧ M*(C-W)≤2*m := by
  obtain ⟨r,hfeas,hgap⟩:=endpoint_epsilon k hk hM hsmall
  obtain ⟨A,hA⟩:=exact_exists k (some r) hfeas
  have HA:=hgap C A hC hA
  have hAW:=hW.2 r A hfeas hA
  obtain ⟨r',_,hWr⟩:=hW.1
  exact ⟨announced_le_ordinary k (some r') hC hWr,
    (Nat.mul_le_mul_left M (Nat.sub_le_sub_left hAW C)).trans HA.2⟩

theorem endpoint_modulus_exists {m M:Nat} (k:Key m) (hk:k.val+1<2*m) (hM:0<M)
    (hsmall:160000*M*M*endpointRank k≤2*m) :
    ∃ C W,PathExact k none C ∧ WorstExact k W ∧ W≤C ∧ M*(C-W)≤2*m := by
  obtain ⟨C,W,hC,hW,_⟩:=worst_exact_exists k
  exact ⟨C,W,hC,hW, endpoint_worst_modulus k hk hM hsmall hC hW⟩

#print axioms exact_exists
#print axioms worst_exact_exists
#print axioms endpoint_worst_modulus
#print axioms endpoint_modulus_exists
end MatchingCount.SelectionLift

