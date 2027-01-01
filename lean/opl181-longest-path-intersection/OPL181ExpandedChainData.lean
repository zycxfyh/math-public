import OPL181ExpandedSlots
import OPL181ConcreteEdges
import Mathlib.Data.Fintype.Sum

namespace OPL181

abbrev ChainIndex := Fin 29
abbrev ExpandedVertex := Vertex ⊕ Fin 174

structure ChainSpec where
  first : Vertex
  last : Option Vertex
  steps : Nat
deriving DecidableEq

theorem coreEdgeCount : certificateEdges.length=26 := by decide

def coreRow (i : Fin 26) : BudgetEdge :=
  certificateEdges[i.val]'(by rw [coreEdgeCount]; exact i.isLt)

def terminalAt (i : Fin 3) : Vertex :=
  terminals.get ⟨i.val,by change i.val<3; exact i.isLt⟩

def chainSpec (c : ChainIndex) : ChainSpec :=
  if h : c.val<26 then
    let e := coreRow ⟨c.val,h⟩
    ⟨e.left,some e.right,e.cost⟩
  else
    let t := terminalAt ⟨c.val-26,by have hc:=c.isLt; omega⟩
    ⟨t,none,arm t⟩

def chainLen (c : ChainIndex) : Nat := (chainSpec c).steps

def interiorCount (c : ChainIndex) : Nat :=
  if (chainSpec c).last.isSome then chainLen c-1 else chainLen c

def chainStepsAt (n : Nat) : Nat :=
  if h : n<29 then chainLen ⟨n,h⟩ else 0

def chainInteriorAt (n : Nat) : Nat :=
  if h : n<29 then interiorCount ⟨n,h⟩ else 0

def interiorOffset (c : ChainIndex) : Nat := prefixSlots chainInteriorAt c.val
def unitOffset (c : ChainIndex) : Nat := prefixSlots chainStepsAt c.val

@[simp] theorem chainStepsAt_val (c : ChainIndex) :
    chainStepsAt c.val=chainLen c := by
  cases c with
  | mk v h => simp [chainStepsAt,h]

@[simp] theorem chainInteriorAt_val (c : ChainIndex) :
    chainInteriorAt c.val=interiorCount c := by
  cases c with
  | mk v h => simp [chainInteriorAt,h]

theorem chain_core_spec (c : ChainIndex) (h : c.val<26) :
    chainSpec c =
      ⟨(coreRow ⟨c.val,h⟩).left,some (coreRow ⟨c.val,h⟩).right,
        (coreRow ⟨c.val,h⟩).cost⟩ := by
  simp [chainSpec,h]

theorem chain_arm_spec (c : ChainIndex) (h : ¬c.val<26) :
    chainSpec c =
      ⟨terminalAt ⟨c.val-26,by have hc:=c.isLt; omega⟩,none,
        arm (terminalAt ⟨c.val-26,by have hc:=c.isLt; omega⟩)⟩ := by
  simp [chainSpec,h]

/-- Small row certificate on the existing 26 rows, not an expanded path search. -/
theorem coreRow_facts (i : Fin 26) :
    0<(coreRow i).cost ∧ (coreRow i).left.val<(coreRow i).right.val ∧
    (coreRow i).right∈neighbors (coreRow i).left ∧
    (coreRow i).left∈neighbors (coreRow i).right ∧
    edgeWeight (coreRow i).left (coreRow i).right=(coreRow i).cost ∧
    edgeWeight (coreRow i).right (coreRow i).left=(coreRow i).cost := by
  have h : ∀ i∈List.finRange 26,
    0<(coreRow i).cost ∧ (coreRow i).left.val<(coreRow i).right.val ∧
    (coreRow i).right∈neighbors (coreRow i).left ∧
    (coreRow i).left∈neighbors (coreRow i).right ∧
    edgeWeight (coreRow i).left (coreRow i).right=(coreRow i).cost ∧
    edgeWeight (coreRow i).right (coreRow i).left=(coreRow i).cost := by decide
  exact h i (List.mem_finRange i)

def coreRowEndpoints : List (Vertex × Vertex) :=
  certificateEdges.map (fun e => (e.left,e.right))

theorem coreRowEndpoints_nodup : coreRowEndpoints.Nodup := by decide

theorem coreRow_endpoints_unique (i j : Fin 26)
    (hl : (coreRow i).left=(coreRow j).left)
    (hr : (coreRow i).right=(coreRow j).right) : i=j := by
  have hi : i.val<coreRowEndpoints.length := by
    simpa [coreRowEndpoints,coreEdgeCount] using i.isLt
  have hj : j.val<coreRowEndpoints.length := by
    simpa [coreRowEndpoints,coreEdgeCount] using j.isLt
  have he : coreRowEndpoints[i.val]'hi = coreRowEndpoints[j.val]'hj := by
    simp only [coreRowEndpoints,List.getElem_map]
    change ((coreRow i).left,(coreRow i).right)=((coreRow j).left,(coreRow j).right)
    rw [hl,hr]
  exact Fin.ext (coreRowEndpoints_nodup.eq_of_getElem_eq hi hj he)

theorem coreChain_endpoints_unique (c d : ChainIndex)
    (hc : c.val<26) (hd : d.val<26)
    (hl : (chainSpec c).first=(chainSpec d).first)
    (hr : (chainSpec c).last=(chainSpec d).last) : c=d := by
  rw [chain_core_spec c hc,chain_core_spec d hd] at hl hr
  have he := coreRow_endpoints_unique ⟨c.val,hc⟩ ⟨d.val,hd⟩ hl (Option.some.inj hr)
  exact Fin.ext (congrArg (fun z : Fin 26 => z.val) he)

theorem coreChain_facts (c : ChainIndex) (hc : c.val<26) (u v : Vertex)
    (hu : (chainSpec c).first=u) (hv : (chainSpec c).last=some v) :
    u.val<v.val ∧ v∈neighbors u ∧ u∈neighbors v ∧
      edgeWeight u v=chainLen c ∧ edgeWeight v u=chainLen c := by
  have hs := chain_core_spec c hc
  rw [hs] at hu hv
  have hu' : (coreRow ⟨c.val,hc⟩).left=u := hu
  have hv' : (coreRow ⟨c.val,hc⟩).right=v := Option.some.inj hv
  simpa [chainLen,hs,hu',hv'] using (coreRow_facts ⟨c.val,hc⟩).2

theorem terminalAt_facts (i : Fin 3) :
    terminalAt i∈terminals ∧ 0<arm (terminalAt i) ∧ arm (terminalAt i)≤32 := by
  have h : ∀ i∈List.finRange 3, terminalAt i∈terminals ∧
      0<arm (terminalAt i) ∧ arm (terminalAt i)≤32 := by decide
  exact h i (List.mem_finRange i)

theorem chain_len_pos (c : ChainIndex) : 0<chainLen c := by
  unfold chainLen
  by_cases h : c.val<26
  · rw [chain_core_spec c h]
    exact (coreRow_facts ⟨c.val,h⟩).1
  · rw [chain_arm_spec c h]
    exact (terminalAt_facts _).2.1

theorem chain_end_ne (c : ChainIndex) (v : Vertex)
    (h : (chainSpec c).last=some v) : (chainSpec c).first≠v := by
  by_cases hc : c.val<26
  · rw [chain_core_spec c hc] at h ⊢
    have hv : (coreRow ⟨c.val,hc⟩).right=v := Option.some.inj h
    rw [← hv]
    intro he
    have hl := (coreRow_facts ⟨c.val,hc⟩).2.1
    change (coreRow ⟨c.val,hc⟩).left=(coreRow ⟨c.val,hc⟩).right at he
    exact (Nat.ne_of_lt hl) (congrArg (fun z : Vertex => z.val) he)
  · rw [chain_arm_spec c hc] at h
    contradiction

theorem chain_core_interior (c : ChainIndex) (hc : c.val<26) :
    interiorCount c=chainLen c-1 := by
  simp [interiorCount,chain_core_spec c hc]

theorem chain_arm_interior (c : ChainIndex) (hc : ¬c.val<26) :
    interiorCount c=chainLen c := by
  simp [interiorCount,chain_arm_spec c hc]

theorem interior_count_le (c : ChainIndex) : interiorCount c≤chainLen c := by
  by_cases h : c.val<26
  · rw [chain_core_interior c h]; omega
  · exact Nat.le_of_eq (chain_arm_interior c h)

theorem coreInterior_total : prefixSlots chainInteriorAt 26=98 := by decide
theorem interior_total : prefixSlots chainInteriorAt 29=174 := by decide
theorem coreUnit_total : prefixSlots chainStepsAt 26=124 := by decide
theorem unit_total : prefixSlots chainStepsAt 29=200 := by decide
theorem armUnit_total : prefixSlots chainStepsAt 29-prefixSlots chainStepsAt 26=76 := by
  rw [unit_total,coreUnit_total]

theorem expanded_card : Fintype.card ExpandedVertex=192 := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

end OPL181
