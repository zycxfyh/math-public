import Q810CounterexampleProjectPaths
import Q810CounterexampleCavityPaths
import Q810FullCounterexampleStatement

namespace Q810.Counterexample
open SimpleGraph Finset
open scoped BigOperators

noncomputable def rootCandidates {n : ℕ} (Y : CoverData n) :
    Finset (Σ _ : Arc, List BaseV) := by
  classical
  exact ((Finset.univ : Finset Arc).filter (fun a=>a.val.2=Y.typ Y.root)).sigma
    (fun a=>nodes n a)

def rootWord (q : Σ _ : Arc, List BaseV) : List BaseV := q.1.val.1::q.2

/-- Noninitial vertices of the lifted word, counted as a set. -/
noncomputable def traceSet {n : ℕ} (Y : CoverData n) (x : Fin n) (p : List BaseV) :
    Finset (Fin n) :=
  (Finset.range p.length).image (fun k=>liftEnd Y x (p.take (k+1)))

def rootIndexGood {n : ℕ} (Y : CoverData n) (S : Finset (Fin n))
    (q : Σ _ : Arc, List BaseV) : Prop :=
  (traceSet Y Y.root (rootWord q)).card=(rootWord q).length ∧
  Y.root∉traceSet Y Y.root (rootWord q) ∧
  traceSet Y Y.root (rootWord q)⊆S

noncomputable def rootGoodIndices {n : ℕ} (Y : CoverData n) (S : Finset (Fin n)) :
    Finset (Σ _ : Arc, List BaseV) := by
  classical
  exact (rootCandidates Y).filter (rootIndexGood Y S)

/-- Trace of a projected simple native path contains exactly its noninitial
vertices: no repeated vertex, and the initial root is excluded. -/
theorem traceSet_simple_card {n : ℕ} (Y : CoverData n) {x z : Fin n}
    (P : Y.G.Walk x z) (hP:P.IsPath) :
    (traceSet Y x (walkWord Y P)).card=(walkWord Y P).length := by
  classical
  unfold traceSet
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj he
    change liftEnd Y x ((walkWord Y P).take (i+1)) =
      liftEnd Y x ((walkWord Y P).take (j+1)) at he
    rw [liftEnd_take_walkWord,liftEnd_take_walkWord] at he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [walkWord_length] at hi' hj'
    have hi1:i+1≤P.length:=by omega
    have hj1:j+1≤P.length:=by omega
    have hii: i+1=j+1:=hP.getVert_injOn hi1 hj1 he
    omega

theorem traceSet_simple_not_root {n : ℕ} (Y : CoverData n) {x z : Fin n}
    (P : Y.G.Walk x z) (hP:P.IsPath) :
    x∉traceSet Y x (walkWord Y P) := by
  classical
  intro h
  obtain ⟨i,hi,he⟩:=Finset.mem_image.mp h
  rw [liftEnd_take_walkWord] at he
  have hi':i+1≤P.length:=by
    have ht:=Finset.mem_range.mp hi
    rw [walkWord_length] at ht
    omega
  have he':P.getVert (i+1)=P.getVert 0:=by rwa [SimpleGraph.Walk.getVert_zero]
  have hh:i+1=0:=hP.getVert_injOn hi' (Nat.zero_le _) he'
  omega

theorem traceSet_retained {n : ℕ} (Y : CoverData n) {x z : Fin n}
    (P : Y.G.Walk x z) (S : Finset (Fin n))
    (hret:∀ k≤P.length,P.getVert k∈S) :
    traceSet Y x (walkWord Y P)⊆S := by
  intro v hv
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
  rw [liftEnd_take_walkWord]
  apply hret
  have hh:=Finset.mem_range.mp hi
  rw [walkWord_length] at hh
  omega

/-- Every retained vertex connected to the cover root besides the root itself
has a simple projected path in the finite root index set. -/
theorem root_component_index {n : ℕ} (Y : CoverData n) (S : Finset (Fin n))
    {z : Fin n} (hne:z≠Y.root) (hr:sameComp Y.G S Y.root z) :
    ∃ q∈rootGoodIndices Y S, liftEnd Y Y.root (rootWord q)=z := by
  classical
  obtain ⟨hroot,hz,hr⟩:=hr
  obtain ⟨w,hw⟩:=hr.exists_isPath
  let f : Y.G.induce (S:Set (Fin n)) →g Y.G :=
    {toFun:=Subtype.val,map_rel':=fun h=>h}
  let P:=w.map f
  have hP:P.IsPath:=hw.map Subtype.val_injective
  have hret:∀ k≤P.length,P.getVert k∈S:=by
    intro k _
    rw [SimpleGraph.Walk.getVert_map]
    exact (w.getVert k).property
  have hupper:P.length<n:=by
    have hh:=SimpleGraph.Walk.IsPath.length_lt hP
    simpa using hh
  -- Work on the full native walk after mapping; its endpoints are the root and z.
  generalize hPe:P=p at *
  cases p with
  | nil => exact (hne rfl).elim
  | @cons u v t huv p =>
    let a := arcOf Y huv.symm
    obtain ⟨hp,hnot⟩:=(SimpleGraph.Walk.cons_isPath_iff huv p).mp hP
    have hfirst:p.getVert 1≠f ⟨Y.root,hroot⟩:=by
      intro he
      apply hnot
      rw [←he]
      exact p.getVert_mem_support 1
    have hv:=walkWord_valid Y huv.symm p hp hfirst
    have hplen:(walkWord Y p).length≤n:=by
      rw [walkWord_length]
      rw [SimpleGraph.Walk.length_cons] at hupper
      omega
    let q:Σ _ : Arc,List BaseV:=⟨a,walkWord Y p⟩
    have hq:rootWord q=walkWord Y (SimpleGraph.Walk.cons huv p):=by
      rw [walkWord_cons]
      rfl
    have hqin:q∈rootCandidates Y:=by
      unfold rootCandidates
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,?_⟩
      exact (nodes_valid_iff n a (walkWord Y p)).mpr ⟨hplen,hv⟩
    have hg:rootIndexGood Y S q:=by
      unfold rootIndexGood
      rw [hq]
      exact ⟨traceSet_simple_card Y (SimpleGraph.Walk.cons huv p) hP,
        traceSet_simple_not_root Y (SimpleGraph.Walk.cons huv p) hP,
        traceSet_retained Y (SimpleGraph.Walk.cons huv p) S hret⟩
    refine ⟨q,Finset.mem_filter.mpr ⟨hqin,hg⟩,?_⟩
    rw [hq,liftEnd_walkWord]
    rfl

/-- Component cardinality bounded by the initial root and the finite set of
retained simple-path indices. No double counting concern for this upper bound. -/
theorem compSize_le_rootGoodIndices {n : ℕ} (Y : CoverData n) (S : Finset (Fin n)) :
    compSize Y.G S Y.root ≤ 1+(rootGoodIndices Y S).card := by
  classical
  have hsub:S.filter (fun z=>sameComp Y.G S Y.root z) ⊆
      insert Y.root ((rootGoodIndices Y S).image (fun q=>liftEnd Y Y.root (rootWord q))):=by
    intro z hz
    by_cases he:z=Y.root
    · exact Finset.mem_insert.mpr (Or.inl he)
    · obtain ⟨q,hq,heq⟩:=root_component_index Y S he (Finset.mem_filter.mp hz).2
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨q,hq,heq⟩))
  have hc:=Finset.card_le_card hsub
  have hi:=Finset.card_insert_le Y.root ((rootGoodIndices Y S).image
    (fun q=>liftEnd Y Y.root (rootWord q)))
  have hm:=Finset.card_image_le (s:=rootGoodIndices Y S)
    (f:=fun q=>liftEnd Y Y.root (rootWord q))
  unfold compSize
  omega

#print axioms traceSet_simple_card
#print axioms traceSet_simple_not_root
#print axioms traceSet_retained
#print axioms root_component_index
#print axioms compSize_le_rootGoodIndices
end Q810.Counterexample
