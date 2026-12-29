import LovaszDenseOriginal

namespace LovaszMin.DenseReductionAudit
open MateEdgeCount Classical
noncomputable section

/-- Synthetic seven-vertex exact test, not a search for a dense
counterexample. Path 0—1—2—3—4—5—6 plus actual chord 0—4. -/
def C7 : Graph 7 where
  adj u v := decide (u.val+1=v.val∨v.val+1=u.val∨(u=0∧v=4)∨(u=4∧v=0))
  symm := by decide +kernel
  loopless := by decide +kernel

def X7 : Finset (Fin 7) := {0,1,6}

def mate7 (r v:Fin 7) : Fin 7 :=
  if r=0 then (if v=0 then 0 else if v=1 then 2 else if v=2 then 1 else if v=3 then 4 else if v=4 then 3 else if v=5 then 6 else 5)
  else if r=6 then (if v=6 then 6 else if v=0 then 1 else if v=1 then 0 else if v=2 then 3 else if v=3 then 2 else if v=4 then 5 else 4)
  else if v=0 then 4 else if v=4 then 0 else if v=1 then 1 else if v=2 then 3 else if v=3 then 2 else if v=5 then 6 else 5

theorem mate7_good : ∀ r∈X7,Matching C7 (some r) (mate7 r) := by
  have h:∀ r:Fin 7,r∈X7→matchingB C7 (some r) (mate7 r)=true:=by decide +kernel
  exact fun r hr=>(matchingB_iff _ _ _).mp (h r hr)

theorem C7_minimal : RootMinimal C7 X7 := by
  have h:∀ a b:Fin 7,C7.adj a b=true→∃ r:Fin 7,r∈X7∧perfectB (removeEdge C7 a b) (some r)=false:=by decide +kernel
  intro a b he
  obtain ⟨r,hr,hf⟩:=h a b he
  exact ⟨r,hr,fun he=>Bool.false_ne_true (hf ▸ (perfectB_iff _ _).mpr he)⟩

theorem C7_unique (r:Fin 7) (hr:r=0∨r=6) : RootUnique C7 r (mate7 r) := by
  have h0:(allMatchingMaps (some (0:Fin 7))).all (fun f=> !matchingB C7 (some 0) f || decide (f=mate7 0))=true:=by decide +kernel
  have h6:(allMatchingMaps (some (6:Fin 7))).all (fun f=> !matchingB C7 (some 6) f || decide (f=mate7 6))=true:=by decide +kernel
  intro f hf
  rcases hr with rfl|rfl
  · have h:=List.all_eq_true.mp h0 f (allMatchingMaps_complete hf)
    rw [(matchingB_iff _ _ _).mpr hf] at h
    simpa using h
  · have h:=List.all_eq_true.mp h6 f (allMatchingMaps_complete hf)
    rw [(matchingB_iff _ _ _).mpr hf] at h
    simpa using h

/-- The actual new graph has two unique endpoint tests and a third
test with a used chord, and satisfies the universal charge bound. -/
example : (decode C7).edgeFinset.card≤6-(mateEdges (mate7 0)∩mateEdges (mate7 6)).card+
    ((mateEdges (mate7 0)∩mateEdges (mate7 6)).card+1) := by
  have h:=two_unique_edge_bound X7 C7_minimal mate7 mate7_good 0 6 (by decide) (by decide) (by decide)
      (C7_unique 0 (Or.inl rfl)) (C7_unique 6 (Or.inr rfl))
  have hc:X7.card=3:=by decide
  dsimp only at h
  rw [hc] at h
  simpa using h

example : C7.adj 0 4=true := rfl
example : mate7 1 0=4 := rfl
/-- Real negative control: a missing mandatory edge destroys a test. -/
example : ¬Perfect (removeEdge C7 0 4) (some 1) := by
  intro h
  have he:= (perfectB_iff _ _).mpr h
  have hf:perfectB (removeEdge C7 0 4) (some 1)=false:=by decide +kernel
  exact Bool.false_ne_true (hf ▸ he)

#print axioms BoundaryComponents.original_reducedMate
#print axioms BoundaryComponents.original_optimal_component_selection
#print axioms efficient_extra_bound
#print axioms two_unique_edge_bound
#print axioms dense13_unique_exact
#print axioms native_dense13_reduces
#print axioms C7_minimal
#print axioms C7_unique
end
end LovaszMin.DenseReductionAudit
