import OPL181PendantRoutes
import PendantOPL181

namespace OPL181

open PendantExtension

theorem pendant_walk_upper (t : Nat) {a b : PendantVertex t} (w : (pendantGraph t).Walk a b)
    (hw : w.IsPath) : w.length≤138+2*t := by
  have h := native_list_upper expandedGraph tipEmbedding t 138
    (fun q hn hc => concrete_path_upper q hn hc) w.support hw.support_nodup w.isChain_adj_support
  rw [w.length_support] at h
  omega

theorem pendant_longest_attained (t : Nat) :
    ∃ a b : PendantVertex t, ∃ w : (pendantGraph t).Walk a b,
      w.IsPath ∧ w.length=138+2*t := by
  obtain ⟨a,b,w,hw,_,hl⟩ := pendant_route_native t 0
  exact ⟨a,b,w,hw,hl⟩

/-- Same native largest-length semantics as the certified old graph. -/
def PendantLongestSupport (t : Nat) (p : List (PendantVertex t)) : Prop :=
  ∃ a b : PendantVertex t, ∃ w : (pendantGraph t).Walk a b,
    w.IsPath ∧ w.support=p ∧
      ∀ (x y : PendantVertex t) (q : (pendantGraph t).Walk x y), q.IsPath → q.length≤w.length

theorem pendant_native_longest_valid (t : Nat) (p : List (PendantVertex t))
    (h : PendantLongestSupport t p) :
    p.Nodup ∧ p.IsChain (pendantGraph t).Adj ∧ p.length-1=138+2*t := by
  obtain ⟨a,b,w,hw,hs,hmax⟩ := h
  have hupper := pendant_walk_upper t w hw
  obtain ⟨x,y,q,hq,hql⟩ := pendant_longest_attained t
  have hlower := hmax x y q hq
  have hl : w.length=138+2*t := by omega
  refine ⟨?_,?_,?_⟩
  · rw [←hs]
    exact hw.support_nodup
  · rw [←hs]
    exact w.isChain_adj_support
  · rw [←hs,w.length_support]
    omega

theorem pendant_six_longest (t : Nat) :
    ∀ p∈pendantSixRoutes t, PendantLongestSupport t p := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨a,b,w,hw,hs,hl⟩ := pendant_route_native t i
  refine ⟨a,b,w,hw,hs,?_⟩
  intro x y q hq
  rw [hl]
  exact pendant_walk_upper t q hq

theorem pendant_five_longest_common (t : Nat) (ps : List (List (PendantVertex t)))
    (hcount : ps.length≤5) (h : ∀ p∈ps, PendantLongestSupport t p) :
    ∃ a : PendantVertex t, ∀ p∈ps, a∈p := by
  obtain ⟨a,ha⟩ := extended_uniform_five_ties_common (tagOwner tipEmbedding t) (tagDepth t) t
    (tag_inj tipEmbedding t) (tag_depth_lt t) ps hcount
      (fun p hp => pendant_native_longest_valid t p (h p hp))
  exact ⟨Sum.inl a,ha⟩

def PendantLongestObstruction (t k : Nat) : Prop :=
  ∃ ps : List (List (PendantVertex t)),
    ps.length=k ∧ ps.Nodup ∧
    (∀ p∈ps, PendantLongestSupport t p) ∧
    ∀ v : PendantVertex t, ∃ p∈ps, v∉p

theorem pendant_six_obstruction (t : Nat) : PendantLongestObstruction t 6 :=
  ⟨pendantSixRoutes t,pendant_six_count t,pendant_six_distinct t,
    pendant_six_longest t,pendant_six_empty t⟩

theorem pendant_obstruction_minimum (t : Nat) :
    IsLeast {k : Nat | PendantLongestObstruction t k} 6 := by
  refine ⟨pendant_six_obstruction t,?_⟩
  intro k hk
  obtain ⟨ps,hlen,_,hlong,hempty⟩ := hk
  by_contra h
  have hcount : ps.length≤5 := by omega
  obtain ⟨v,hall⟩ := pendant_five_longest_common t ps hcount hlong
  obtain ⟨p,hp,hn⟩ := hempty v
  exact hn (hall p hp)

/-- A genuinely unbounded native finite connected family extending
    the same previously verified k=6 counterexample. No claim for k3–5
    or for minimal vertex count. -/
theorem pendant_native_counterexample (t : Nat) :
    (pendantGraph t).Connected ∧ Fintype.card (PendantVertex t)=192+3*t ∧
      @Fintype.card ↥(pendantGraph t).edgeSet (pendantEdgeFintype t)=200+3*t ∧
      (∀ (a b : PendantVertex t) (w : (pendantGraph t).Walk a b), w.IsPath → w.length≤138+2*t) ∧
      (∃ a b : PendantVertex t, ∃ w : (pendantGraph t).Walk a b, w.IsPath ∧ w.length=138+2*t) ∧
      IsLeast {k : Nat | PendantLongestObstruction t k} 6 :=
  ⟨pendant_connected t,pendant_vertex_card t,pendant_edge_card t,
    fun _ _ w hw => pendant_walk_upper t w hw,pendant_longest_attained t,
    pendant_obstruction_minimum t⟩

end OPL181
