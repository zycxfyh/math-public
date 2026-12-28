import LovaszFourSevenNormalized
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Apply the edge-cover consequence of original minimality to bound
total degree by the three base pairs, three root edges, and the
derived at-most-two extra edges. No assumption about edge count or
degree sum is hidden in the normalized family premises. Candidate. -/
namespace LovaszMin.FourSevenCount
open FourSevenPaths FourSevenFlip FourSevenSemantics FourSevenNormalized
open scoped BigOperators

def allEdges (s : Bool) (P : Family) : List (W×W) :=
  (basePairs ++ (indices.map (fun i=>(root,emb (seed s i))))) ++
    ((extraEdges s P).map (fun e=>(emb e.1,emb e.2)))

theorem base_pair_cover : ∀ u v : W, u≠v → baseMate u=v →
    (u,v)∈basePairs ∨ (v,u)∈basePairs := by decide +kernel

theorem root_pair_mem (s : Bool) (P : Family) (i : Fin 3) :
    (root,emb (seed s i))∈allEdges s P := by
  unfold allEdges
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr ⟨i,by simp [indices],rfl⟩

theorem base_pair_mem {u v : W} {s : Bool} {P : Family}
    (h : (u,v)∈basePairs) : (u,v)∈allEdges s P := by
  simp only [allEdges,List.mem_append]
  exact Or.inl (Or.inl h)

theorem extra_pair_mem {e : Edge} {s : Bool} {P : Family}
    (h : e∈extraEdges s P) :
    (emb e.1,emb e.2)∈allEdges s P := by
  unfold allEdges
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,h,rfl⟩))

theorem support_covers {u v : W} {s : Bool} {P : Family} {i : Fin 3}
    (hne : u≠v) (h : Support (seed s i) (P.tail i) u v) :
    (u,v)∈allEdges s P ∨ (v,u)∈allEdges s P := by
  rcases h with ⟨hu,hv⟩|⟨hv,hu⟩|⟨hu,hv,hb|he⟩
  · rw [hu,hv]
    exact Or.inl (root_pair_mem s P i)
  · rw [hu,hv]
    exact Or.inr (root_pair_mem s P i)
  · exact (base_pair_cover _ _ hne hb).elim
      (fun h=>Or.inl (base_pair_mem h)) (fun h=>Or.inr (base_pair_mem h))
  · have hE := (extra_mem s P _).mpr ⟨i,he⟩
    have hp := extra_pair_mem hE
    unfold edge at hp
    split at hp
    · left
      rwa [emb_lower _ hu,emb_lower _ hv] at hp
    · right
      rwa [emb_lower _ hv,emb_lower _ hu] at hp

theorem all_edges_cover {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate)
    (hmin : MinimalT g (deletions s P))
    (ht : GoodTails s P) (hm : TruePaths g s P)
    (u v : W) (he : g.adj u v=true) :
    (u,v)∈allEdges s P ∨ (v,u)∈allEdges s P := by
  have hne : u≠v := by
    intro h
    rw [h,g.loopless] at he
    contradiction
  obtain ⟨k,hk⟩ := matched_partner_coverT hmin (chosen s P)
    (chosen_matching hb hm) u v he
  revert hk
  refine Fin.cases ?_ (fun i=>?_) k
  · intro hh
    exact (base_pair_cover _ _ hne hh).elim
      (fun h=>Or.inl (base_pair_mem h)) (fun h=>Or.inr (base_pair_mem h))
  · intro hh
    change pathMate (seed s i) (P.tail i) u=v at hh
    have hs := pathShape_of_mem (seed s i) (P.tail i) (ht i)
    have hret : u≠endpoint (seed s i) (P.tail i) := by
      intro h
      rw [h,hs.1] at hh
      exact hne (h.trans hh)
    have hsp := (hs.2.2.1 _ hret).2.2.2
    rw [hh] at hsp
    exact support_covers hne hsp

def incident (v : W) (e : W×W) : Bool := e.1==v || e.2==v
def incidentCount (L : List (W×W)) (v : W) : Nat := L.countP (incident v)

theorem degree_le_incident {g : Graph 7} (L : List (W×W))
    (hcover : ∀ u v : W, g.adj u v=true → (u,v)∈L ∨ (v,u)∈L)
    (u : W) : degree g u ≤ incidentCount L u := by
  let neighbors := (L.filter (incident u)).map fun e=>if e.1=u then e.2 else e.1
  have hsubset : (List.finRange 7).filter (g.adj u) ⊆ neighbors := by
    intro v hv
    have he := (List.mem_filter.mp hv).2
    rcases hcover u v he with h|h
    · apply List.mem_map.mpr
      exact ⟨(u,v),List.mem_filter.mpr ⟨h,by simp [incident]⟩,by simp⟩
    · apply List.mem_map.mpr
      exact ⟨(v,u),List.mem_filter.mpr ⟨h,by simp [incident]⟩,by
        by_cases hh : v=u <;> simp [hh]⟩
  have hn := (finRange_nodup 7).filter (g.adj u)
  have h := List.Nodup.length_le_of_subset hn hsubset
  simpa [degree,incidentCount,List.countP_eq_length_filter,neighbors] using h

/-- An edge has at most two endpoints. Closed calculation only
over seven labels and one ordered pair, independent of any graph. -/
theorem one_incident_sum : ∀ e : W×W,
    (∑ u : W, if incident u e then (1 : Nat) else 0)≤2 := by decide +kernel

theorem sum_incident_bound (L : List (W×W)) :
    (∑ u : W,incidentCount L u)≤2*L.length := by
  induction L with
  | nil => simp [incidentCount]
  | cons e es ih =>
    have h (u : W) : incidentCount (e::es) u =
        (if incident u e then 1 else 0)+incidentCount es u := by
      cases hh : incident u e <;> simp [incidentCount,List.countP_cons,hh,Nat.add_comm]
    simp_rw [h,Finset.sum_add_distrib]
    have he := one_incident_sum e
    simp only [List.length_cons]
    omega

theorem total_degree_le_twice_length {g : Graph 7} (L : List (W×W))
    (hcover : ∀ u v : W, g.adj u v=true → (u,v)∈L ∨ (v,u)∈L) :
    (∑ v : W,degree g v)≤2*L.length := by
  have hh : (∑ v : W,degree g v)≤∑ v : W,incidentCount L v :=
    Finset.sum_le_sum (fun v _=>degree_le_incident L hcover v)
  exact hh.trans (sum_incident_bound L)

theorem degree_pos_of_adj {g : Graph 7} {u v : W} (h : g.adj u v=true) :
    1≤degree g u := by
  rw [FourSmall.degree_eq_filter_card]
  have hv : v∈Finset.univ.filter (fun b=>g.adj u b=true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v,h⟩
  exact Finset.card_pos.mpr ⟨v,hv⟩

theorem every_vertex_degree_pos {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate)
    (hm : TruePaths g s P) (v : W) : 1≤degree g v := by
  by_cases h : v=root
  · subst v
    have hr : some (hole s P 0)≠some root := fun x=>emb_ne_root _ (Option.some.inj x)
    exact degree_pos_of_adj ((hm 0).2 root hr).2.2
  · exact degree_pos_of_adj (hb.2 v (fun x=>h (Option.some.inj x).symm)).2.2

theorem high_degree_sum_lower (g : Graph 7) (hp : ∀ v,1≤degree g v) :
    7+2*(Finset.univ.filter (fun v=>3≤degree g v)).card ≤ ∑ v : W,degree g v := by
  have h : (∑ v : W, (1+2*(if 3≤degree g v then 1 else 0))) ≤
      ∑ v : W,degree g v := by
    apply Finset.sum_le_sum
    intro v hv
    by_cases h' : 3≤degree g v
    · simpa [h'] using h'
    · simpa [h'] using hp v
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole] at h
  simpa using h

/-- Complete normalized exclusion; no graph enumeration. It remains
to derive this normalization from arbitrary original four deletions
with at least five high vertices. -/
theorem normalized_high_count_le_four {g : Graph 7} {s : Bool} {P : Family}
    (hb : Matching g (some root) baseMate)
    (hunique : ∀ q, Matching g (some root) q→q=baseMate)
    (hmin : MinimalT g (deletions s P))
    (ht : GoodTails s P) (hm : TruePaths g s P)
    (hd : Function.Injective (target s P)) :
    (Finset.univ.filter (fun v=>3≤degree g v)).card≤4 := by
  have he := normalized_extra_bound hb hunique hmin ht hm hd
  have hlen : (allEdges s P).length≤8 := by
    have h : (allEdges s P).length = 6+(extraEdges s P).length := by
      simp [allEdges,basePairs,indices,Nat.add_assoc] <;> omega
    omega
  have hsum := total_degree_le_twice_length (allEdges s P)
    (all_edges_cover hb hmin ht hm)
  have hlower := high_degree_sum_lower g (every_vertex_degree_pos hb hm)
  omega

#print axioms all_edges_cover
#print axioms total_degree_le_twice_length
#print axioms high_degree_sum_lower
#print axioms normalized_high_count_le_four
end LovaszMin.FourSevenCount
