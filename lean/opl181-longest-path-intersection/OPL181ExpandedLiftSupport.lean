import OPL181ExpandedChainSteps

namespace OPL181

abbrev liftCV (v : Vertex) : ExpandedVertex := Sum.inl v
abbrev liftIV (v : Fin 174) : ExpandedVertex := Sum.inr v

/-- Full valid coordinate sequence, in either orientation. -/
def fullChainVertices (c : ChainIndex) (rev : Bool) : List ExpandedVertex :=
  let p := (List.range' 0 (chainLen c+1)).map (chainVertex c)
  if rev then p.reverse else p

theorem range_unit_steps : ∀ n s : Nat, (List.range' s n).IsChain unitStep
  | 0, _ => List.isChain_nil
  | 1, s => List.isChain_singleton s
  | n+2, s => by
    change (s::(s+1)::List.range' (s+1+1) n).IsChain unitStep
    exact List.isChain_cons_cons.mpr ⟨Or.inl rfl,range_unit_steps (n+1) (s+1)⟩

theorem fullChainVertices_chain (c : ChainIndex) (rev : Bool) :
    (fullChainVertices c rev).IsChain expandedAdj := by
  let q := List.range' 0 (chainLen c+1)
  have hb : ∀ j∈q, j≤chainLen c := by
    intro j hj
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hj
    simp only [Nat.one_mul,Nat.zero_add] at he
    omega
  have hq : q.IsChain unitStep := range_unit_steps (chainLen c+1) 0
  have hf := unit_map_chain c expandedAdj
    (by intro u v h; obtain ⟨j,hj⟩ := h; exact ⟨c,j,hj⟩) q hb hq
  cases rev
  · exact hf
  · exact List.isChain_reverse.mpr (hf.imp (fun a b h => expanded_adj_symm h))

def allExpandedVertices : List ExpandedVertex :=
  (List.finRange 18).map liftCV ++ (List.finRange 174).map liftIV

theorem mem_allExpandedVertices (v : ExpandedVertex) : v∈allExpandedVertices := by
  cases v with
  | inl a =>
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩))
  | inr a =>
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a,List.mem_finRange a,rfl⟩))

def expandedOrdinal (v : ExpandedVertex) : Nat :=
  match v with
  | Sum.inl a => a.val
  | Sum.inr i => 18+i.val

/-- For each literal vertex choose one of the six routes which omits it.
    The data is checked separately against all six literal paths. -/
def omissionTable : List (Fin 6) :=
  [5,5,4,4,1,3,3,3,5,5,4,1,4,1,0,3,0,2,2,2,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,1,1,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,1,1,1,1,1,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,0,0,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def omissionIndex (v : ExpandedVertex) : Fin 6 :=
  (omissionTable[expandedOrdinal v]?).getD 0

def omissionGroup (i : Fin 6) : List ExpandedVertex :=
  allExpandedVertices.filter (fun v => decide (omissionIndex v=i))

theorem omissionTable_length : omissionTable.length=192 := by rfl

theorem omission_group_covers (v : ExpandedVertex) :
    v∈omissionGroup (omissionIndex v) :=
  List.mem_filter.mpr ⟨mem_allExpandedVertices v,by simp⟩

end OPL181
