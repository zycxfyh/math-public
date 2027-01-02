/-
  Literal corner consumers of the original-facing candidate. UNCOMPILED.
-/
import ConnectedSixRawExtraction

namespace ConnectedSix

/-- The old native K3,3 consumer transports to every raw orientation. -/
theorem raw_k33_bipartite : k33.IsBipartite := by
  refine ⟨fun v => if c33 v then (0:Fin 2) else 1,?_⟩
  intro a b h
  change c33 a≠c33 b at h
  cases ha : c33 a <;> cases hb : c33 b <;> simp_all

theorem raw_k33_partition (O : EdgeOrder k33) :
    HasConnectedSixPartition (rawInflation k33 O) :=
  (raw_cubic_partition_iff O k33_cubic).mpr raw_k33_bipartite

/-- K4 is the original Section 6 negative instance. The proof uses the
    arbitrary-partition necessity, not a search of its 132-edge inflation. -/
theorem raw_k4_no_partition (O : EdgeOrder (⊤ : SimpleGraph (Fin 4))) :
    ¬ HasConnectedSixPartition (rawInflation (⊤ : SimpleGraph (Fin 4)) O) := by
  have hd : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v=3 := by decide
  have hno : ¬ ∃ c : Fin 4→Fin 2, ∀ a b : Fin 4, a≠b → c a≠c b := by decide
  intro hp
  obtain ⟨c,hc⟩ := (raw_cubic_partition_iff O hd).mp hp
  exact hno ⟨c,fun _ _ h => hc h⟩

/-- A noncubic bipartite skeleton with one edge has 22 inflated edges.
    This proves why dropping cubicity from the iff would be false. -/
theorem raw_k2_no_partition (O : EdgeOrder (⊤ : SimpleGraph (Fin 2))) :
    ¬ HasConnectedSixPartition (rawInflation (⊤ : SimpleGraph (Fin 2)) O) := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hc : Fintype.card G.edgeSet=1 := by decide
  classical
  let e := rawEdgeEquiv G O
  letI : Fintype (rawInflation G O).edgeSet := Fintype.ofEquiv _ e
  have ht := Fintype.card_congr e
  simp only [Fintype.card_prod,Fintype.card_fin,hc,Nat.one_mul] at ht
  intro hp
  have h := partition_divisibility (rawInflation G O) hp
  rw [← ht] at h
  exact (by decide : ¬ 6∣22) h

/-- Different orders define equivalent partition existence even when the
    skeleton is not bipartite or cubic. -/
theorem orientation_partition_iff {V : Type} (S : SimpleGraph V) (O Q : EdgeOrder S) :
    HasConnectedSixPartition (rawInflation S O) ↔
      HasConnectedSixPartition (rawInflation S Q) :=
  ⟨partition_iso (rawOrientationIso S O Q),partition_iso (rawOrientationIso S Q O)⟩

-- #print axioms raw_k33_partition
-- #print axioms raw_k4_no_partition
-- #print axioms raw_k2_no_partition
-- #print axioms orientation_partition_iff

end ConnectedSix
