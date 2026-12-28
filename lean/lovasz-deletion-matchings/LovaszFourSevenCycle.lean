import LovaszFourSevenSemantics

/- A two/three-pair alternating cycle gives a genuine other base
matching, contradicting its uniqueness. No general cycle
decomposition or external solver is assumed. Uncompiled candidate. -/
namespace LovaszMin.FourSevenCycle
open FourSevenPaths FourSevenFlip FourSevenSemantics

def cycle2 (x y : Vertex) : List Edge := [edge x (mate y),edge y (mate x)]
def cycle3 (x y z : Vertex) : List Edge :=
  [edge x (mate y),edge y (mate z),edge z (mate x)]

def cycleMate2 (x y : Vertex) : W → W :=
  fromPairs ([(emb x,emb (mate y)),(emb y,emb (mate x))] ++ basePairs)
def cycleMate3 (x y z : Vertex) : W → W :=
  fromPairs ([(emb x,emb (mate y)),(emb y,emb (mate z)),(emb z,emb (mate x))] ++ basePairs)

def CycleShape (m : W→W) (E : List Edge) (x : Vertex) : Prop :=
  m root=root ∧ m (emb x)≠baseMate (emb x) ∧
  ∀ u : W, u≠root →
    m u≠root ∧ m (m u)=u ∧ m u≠u ∧
    (baseMate u=m u ∨ edge (lower u) (lower (m u))∈E)
instance (m : W→W) (E : List Edge) (x : Vertex) : Decidable (CycleShape m E x) := by
  unfold CycleShape
  infer_instance

set_option maxHeartbeats 1000000 in
theorem cycle2_shape : ∀ x y : Vertex, pairIndex y≠pairIndex x →
    CycleShape (cycleMate2 x y) (cycle2 x y) x := by decide +kernel
set_option maxHeartbeats 2500000 in
theorem cycle3_shape : ∀ x y z : Vertex,
    pairIndex y≠pairIndex x ∧ pairIndex z≠pairIndex x ∧ pairIndex z≠pairIndex y →
    CycleShape (cycleMate3 x y z) (cycle3 x y z) x := by decide +kernel

theorem cycle_matching {g : Graph 7} {m : W→W} {E : List Edge} {x : Vertex}
    (hb : Matching g (some root) baseMate) (hs : CycleShape m E x)
    (hE : ∀ e∈E,g.adj (emb e.1) (emb e.2)=true) :
    Matching g (some root) m := by
  constructor
  · intro v hv
    have h : root=v := Option.some.inj hv
    rw [←h]
    exact hs.1
  · intro v hv
    have hnr : v≠root := fun h=>hv (congrArg some h.symm)
    rcases hs.2.2 v hnr with ⟨hn,hi,_,he⟩
    refine ⟨(fun h=>hn (Option.some.inj h).symm),hi,?_⟩
    rcases he with hbase|hextra
    · rw [←hbase]
      exact (hb.2 v hv).2.2
    · have h := adj_edge_normalize g _ _ (hE _ hextra)
      rwa [emb_lower _ hnr,emb_lower _ hn] at h

theorem cycle_impossible {g : Graph 7} {m : W→W} {E : List Edge} {x : Vertex}
    (hb : Matching g (some root) baseMate)
    (hunique : ∀ q, Matching g (some root) q→q=baseMate)
    (hs : CycleShape m E x)
    (hE : ∀ e∈E,g.adj (emb e.1) (emb e.2)=true) : False := by
  have he := hunique m (cycle_matching hb hs hE)
  exact hs.2.1 (congrArg (fun f=>f (emb x)) he)

theorem allowed_pair_ne {x y : Vertex} (h : y∈allowed x) : pairIndex y≠pairIndex x := by
  unfold allowed at h
  have hh := (List.mem_filter.mp h).2
  simpa using hh

theorem cycle_mem_cases {q : List Edge} (h : q∈cycleCandidates) :
    (∃ x y : Vertex, pairIndex y≠pairIndex x ∧ q=cycle2 x y) ∨
    (∃ x y z : Vertex,
      pairIndex y≠pairIndex x ∧ pairIndex z≠pairIndex x ∧
        pairIndex z≠pairIndex y ∧ q=cycle3 x y z) := by
  unfold cycleCandidates at h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,hq⟩ := List.mem_map.mp hx
    exact Or.inl ⟨x,y,allowed_pair_ne hy,hq.symm⟩
  · obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,hy'⟩ := List.mem_flatMap.mp hx
    obtain ⟨z,hz,hq⟩ := List.mem_map.mp hy'
    have hz' := List.mem_filter.mp hz
    exact Or.inr ⟨x,y,z,allowed_pair_ne hy,allowed_pair_ne hz'.1,
      by simpa using hz'.2,hq.symm⟩

theorem no_cycles_from_uniqueness {g : Graph 7} {E : List Edge}
    (hb : Matching g (some root) baseMate)
    (hunique : ∀ q, Matching g (some root) q→q=baseMate)
    (hE : ∀ e∈E,g.adj (emb e.1) (emb e.2)=true) :
    noCycles E=true := by
  unfold noCycles
  apply List.all_eq_true.mpr
  intro q hq
  cases h : q.all (fun e=>E.contains e) with
  | false => rfl
  | true =>
    exfalso
    have hqg : ∀ e∈q,g.adj (emb e.1) (emb e.2)=true := by
      intro e he
      apply hE e
      have hh := List.all_eq_true.mp h e he
      simpa using hh
    rcases cycle_mem_cases hq with ⟨x,y,hn,rfl⟩|⟨x,y,z,hn1,hn2,hn3,rfl⟩
    · exact cycle_impossible hb hunique (cycle2_shape _ _ hn) hqg
    · exact cycle_impossible hb hunique (cycle3_shape _ _ _ ⟨hn1,hn2,hn3⟩) hqg

#print axioms cycle2_shape
#print axioms cycle3_shape
#print axioms cycle_impossible
#print axioms no_cycles_from_uniqueness
end LovaszMin.FourSevenCycle
