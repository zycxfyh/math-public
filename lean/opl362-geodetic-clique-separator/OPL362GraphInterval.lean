-- UNCOMPILED: exact simple-graph shortest-walk consumer.
import OPL362CliqueMetric
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

namespace GeodeticClique
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

-- On a connected simple graph, shortest walks are paths (native Mathlib).
def Geodetic : Prop :=
  G.Connected ∧ ∀ (x y : V) (p q : G.Walk x y),
    p.length = G.dist x y → q.length = G.dist x y → p = q

theorem shortest_support_chain {x z a b : V}
    (p : G.Walk x z) (hp : p.length = G.dist x z)
    (ha : a ∈ p.support) (hb : b ∈ p.support) :
    InInterval G.dist x b a ∨ InInterval G.dist x a b := by
  obtain ⟨xa, az, rfl⟩ := Walk.mem_support_iff_exists_append.mp ha
  rw [Walk.mem_support_append_iff] at hb
  rcases hb with hb | hb
  · obtain ⟨xb, ba, rfl⟩ := Walk.mem_support_iff_exists_append.mp hb
    have hpre : (xb.append ba).length = G.dist x a :=
      length_eq_dist_of_subwalk hp ⟨Walk.nil, az, by simp⟩
    have hxb : xb.length = G.dist x b :=
      length_eq_dist_of_subwalk hpre ⟨Walk.nil, ba, by simp⟩
    have hba : ba.length = G.dist b a :=
      length_eq_dist_of_subwalk hpre ⟨xb, Walk.nil, by simp⟩
    right
    unfold InInterval
    simpa only [Walk.length_append, hxb, hba] using hpre
  · obtain ⟨ab, bz, rfl⟩ := Walk.mem_support_iff_exists_append.mp hb
    have hpre : (xa.append ab).length = G.dist x b :=
      length_eq_dist_of_subwalk hp ⟨Walk.nil, bz, by simp [Walk.append_assoc]⟩
    have hxa : xa.length = G.dist x a :=
      length_eq_dist_of_subwalk hpre ⟨Walk.nil, ab, by simp⟩
    have hab : ab.length = G.dist a b :=
      length_eq_dist_of_subwalk hpre ⟨xa, Walk.nil, by simp⟩
    left
    unfold InInterval
    simpa only [Walk.length_append, hxa, hab] using hpre

theorem graph_interval_chain (hg : Geodetic G) : IntervalChain G.dist := by
  intro x z a b ha hb
  obtain ⟨xa, hxa⟩ := hg.1.exists_walk_length_eq_dist x a
  obtain ⟨az, haz⟩ := hg.1.exists_walk_length_eq_dist a z
  obtain ⟨xb, hxb⟩ := hg.1.exists_walk_length_eq_dist x b
  obtain ⟨bz, hbz⟩ := hg.1.exists_walk_length_eq_dist b z
  have hpa : (xa.append az).length = G.dist x z := by
    simpa only [InInterval, Walk.length_append, hxa, haz] using ha
  have hpb : (xb.append bz).length = G.dist x z := by
    simpa only [InInterval, Walk.length_append, hxb, hbz] using hb
  have he := hg.2 x z (xa.append az) (xb.append bz) hpa hpb
  apply shortest_support_chain G (xa.append az) hpa
  · exact Walk.mem_support_iff_exists_append.mpr ⟨xa, az, rfl⟩
  · exact Walk.mem_support_iff_exists_append.mpr ⟨xb, bz, he⟩

end GeodeticClique
