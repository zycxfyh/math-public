import AuditAllRankWeighted
namespace MatchingCount.PairPrefix
open DenseLeaf WeightedLower FullPair DenseMode

-- A realized complete pair-only prefix. The actual path bridge below must
-- account for its m query occurrences, not only its set of constraints.
def CompletePairs {m : Nat} (cs : State m) : Prop :=
  (∀ c∈cs, c.1≠c.2 ∧ pairOf c.1=pairOf c.2) ∧
  (∀ i:Fin m, (left i,right i)∈cs ∨ (right i,left i)∈cs)

def compatible {m : Nat} (cs : State m) (B : Finset (Key m)) : Prop :=
  ∀ c∈cs, c.2∈B → c.1∈B

def placedBy {m : Nat} (p : Order m) (B : Finset (Key m)) (x : Key m) : Nat :=
  if x∈B then (p x).val else 2*m+(p x).val

theorem placedBy_inj {m : Nat} (p : Order m) (hi:Function.Injective p)
    (B : Finset (Key m)) : Function.Injective (placedBy p B) := by
  intro a b h
  apply hi
  apply Fin.ext
  have ha:=(p a).isLt
  have hb:=(p b).isLt
  unfold placedBy at h
  split_ifs at h <;> omega

theorem prefix_feasible_iff {m : Nat} (k : Key m) (r : Nat)
    (cs : State m) (p : Order m) (hi:Function.Injective p) (hs:Respects p cs)
    (B : Finset (Key m)) (hB:B∈legalSets k r) :
    feasible k r B cs ↔ compatible cs B := by
  constructor
  · rintro ⟨q,hq,hqs⟩ c hc hb
    have h2:q c.2≤k:=by simpa [←hq.2,top] using hb
    have h1:q c.1≤k:=(hqs c hc).le.trans h2
    simpa [←hq.2,top] using h1
  · intro hb
    have hcard:B.card=k.val+1:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
    have hfull:(fullPairs B).card=r:=(Finset.mem_filter.mp hB).2
    have htop:top (rankOrder (placedBy p B)) k=B:=by
      apply rank_top_cross B k hcard
      intro x hx y hy
      simp [placedBy,hx,hy]
      have H:=(p x).isLt
      omega
    refine ⟨rankOrder (placedBy p B),⟨⟨rankOrder_inj _ (placedBy_inj p hi B),?_⟩,htop⟩,?_⟩
    · change pairCount (rankOrder (placedBy p B)) k=r
      rw [pairCount_top,htop,hfull]
    · intro c hc
      apply (rankOrder_lt _ _ _).mpr
      have hlt:(p c.1).val<(p c.2).val:=hs c hc
      have h1:=(p c.1).isLt
      have h2:=(p c.2).isLt
      have Hcompat:=hb c hc
      by_cases hx:c.1∈B <;> by_cases hy:c.2∈B <;>
        simp_all [placedBy,compatible] <;> omega

theorem reps_pair {m : Nat} (B : Finset (Key m)) (cs : State m)
    (h:∀ c∈cs, pairOf c.1=pairOf c.2) (x : Key m) :
    pairOf (reps B cs x)=pairOf x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    have ht:∀ d∈cs,pairOf d.1=pairOf d.2:=fun d hd=>h d (by simp [hd])
    have hz:=h c (by simp)
    by_cases hm:c.1∈B ∧ c.2∈B
    · simp only [reps,hm]
      change pairOf (if reps B cs x=reps B cs c.2 then reps B cs c.1 else reps B cs x)=pairOf x
      split_ifs with H
      · rw [ih ht c.1,hz,←ih ht c.2,← H,ih ht x]
      · exact ih ht x
    · simpa [reps,hm] using ih ht x

theorem complete_components {m : Nat} (B : Finset (Key m)) (cs : State m)
    (h:CompletePairs cs) :
    components B cs=(B.image pairOf).card := by
  classical
  have hr:=reps_pair B cs (fun c hc=>(h.1 c hc).2)
  have H : Set.InjOn pairOf (↑(B.image (reps B cs)) : Set (Key m)) := by
    intro a ha b hb he
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
    rw [hr,hr] at he
    rcases pair_same x with hx'|hx' <;> rcases pair_same y with hy'|hy'
    · have E:x=y:=hx'.trans ((congrArg left he).trans hy'.symm)
      rw [E]
    · let i:=pairOf x
      have hx0:x=left i:=hx'
      have hy0:y=right i:=by simpa [i,he] using hy'
      rw [hx0,hy0]
      rcases h.2 i with hc|hc
      · exact reps_edges B cs _ hc (hx0▸hx) (hy0▸hy)
      · exact (reps_edges B cs _ hc (hy0▸hy) (hx0▸hx)).symm
    · let i:=pairOf x
      have hx0:x=right i:=hx'
      have hy0:y=left i:=by simpa [i,he] using hy'
      rw [hx0,hy0]
      rcases h.2 i with hc|hc
      · exact (reps_edges B cs _ hc (hy0▸hy) (hx0▸hx)).symm
      · exact reps_edges B cs _ hc (hx0▸hx) (hy0▸hy)
    · have E:x=y:=by rw [hx',hy',he]
      rw [E]
  have Hmap:(B.image (reps B cs)).image pairOf=B.image pairOf:=by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x hx
    exact hr x
  unfold components
  rw [← Hmap,Finset.card_image_of_injOn H]

#print axioms prefix_feasible_iff
#print axioms complete_components
end MatchingCount.PairPrefix
