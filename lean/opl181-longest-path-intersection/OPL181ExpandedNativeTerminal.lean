import OPL181ExpandedConnected
import OPL181ExpandedNativeWalk
import OPL181ExpandedCardinal

namespace OPL181

/-- A finite, pairwise distinct family of native longest-path supports
    with no shared vertex. This is the exact original obstruction,
    represented by actual support lists of native SimpleGraph paths. -/
def NativeLongestObstruction (k : Nat) : Prop :=
  ∃ ps : List (List ExpandedVertex),
    ps.length=k ∧ ps.Nodup ∧
    (∀ p∈ps, NativeLongestSupport p) ∧
    ∀ v : ExpandedVertex, ∃ p∈ps, v∉p

theorem concrete_six_native_obstruction : NativeLongestObstruction 6 :=
  ⟨concreteSixRoutes,concrete_six_count,concrete_six_distinct,
    native_six_longest,concrete_six_empty⟩

/-- Sharp minimum six: existence of the actual six expanded native
    longest paths, and no family of at most five native longest paths
    with empty total intersection. -/
theorem native_obstruction_minimum :
    IsLeast {k : Nat | NativeLongestObstruction k} 6 := by
  refine ⟨concrete_six_native_obstruction,?_⟩
  intro k hk
  obtain ⟨ps,hlen,_,hlong,hempty⟩ := hk
  by_contra h
  have hcount : ps.length≤5 := by omega
  obtain ⟨v,hv,hall⟩ := native_five_longest_common ps hcount hlong
  obtain ⟨p,hp,hn⟩ := hempty (Sum.inl v)
  exact hn (hall p hp)

/-- The fully concrete connected native graph, with exact vertex and
    edge cardinalities, and sharp minimum longest-path obstruction. -/
theorem expanded_native_counterexample :
    expandedGraph.Connected ∧ Fintype.card ExpandedVertex=192 ∧
      @Fintype.card ↥expandedGraph.edgeSet expandedEdgeFintype=200 ∧
      IsLeast {k : Nat | NativeLongestObstruction k} 6 :=
  ⟨expanded_connected,expanded_card,expanded_edge_card,native_obstruction_minimum⟩

end OPL181
