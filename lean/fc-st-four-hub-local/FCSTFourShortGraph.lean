/- STATIC. Exact short revised-ST hypothesis bridge from an actual
   native simple path and actual external vertices. No bound on |T|,
   no need to assume inducedness or independence of external vertices. -/
import FCSTFourShortMasks
import FCSTFourIndexed

namespace FCSTFour
variable {V : Type*} {G : SimpleGraph V} {x y : V}

def pathMask [DecidableRel G.Adj] (P : G.Walk x y) (t : V) :
    Finset (Fin (P.length+1)) :=
  Finset.univ.filter (fun i => G.Adj (vertexAt P i) t)

theorem mem_pathMask [DecidableRel G.Adj] (P : G.Walk x y) (t : V)
    (i : Fin (P.length+1)) : i∈pathMask P t ↔ G.Adj (vertexAt P i) t := by
  simp [pathMask]

/-- The indexed degree condition is exactly the number of distinct
    actual vertices in the path support adjacent to t. -/
theorem pathMask_card_eq [DecidableEq V] [DecidableRel G.Adj]
    (P : G.Walk x y) (hP : P.IsPath) (t : V) :
    (pathMask P t).card=(P.support.toFinset.filter (fun v => G.Adj v t)).card := by
  have himage : (pathMask P t).image (vertexAt P) =
      P.support.toFinset.filter (fun v => G.Adj v t) := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (vertexAt_mem P i),
        (mem_pathMask P t i).mp hi⟩
    · intro hv
      obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hv
      obtain ⟨i,hi,he⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
      let z : Fin (P.length+1) := ⟨i,by simpa using hi⟩
      have hz : vertexAt P z=v := he
      refine Finset.mem_image.mpr ⟨z,?_ ,hz⟩
      apply (mem_pathMask P t z).mpr
      rw [hz]
      exact ha
  rw [← himage,Finset.card_image_of_injective _ (vertexAt_injective P hP)]

theorem short_cover_hasPair {T : Type*} {n : Nat} (hn : n≤6)
    (m : T → Finset (Fin (n+1))) (hm : ∀ t, Admissible (m t))
    (hcover : ∀ i, ∃ t, i∈m t) : HasPair m := by
  by_cases hsmall : n≤4
  · exact False.elim (no_short_cover hsmall m hm hcover)
  have he : n=5 ∨ n=6 := by omega
  rcases he with rfl|rfl
  · exact short6_pair m hm hcover
  · exact short7_pair m hm hcover

/-- Actual short-path strict improvement under the original neighbor
    degree assumptions. Since edges are used only from P and attachments,
    this proves the short case even without inducedness/independence. -/
theorem revised_ST_short [DecidableEq V] [DecidableRel G.Adj]
    (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length≤6) (T : Set V)
    (hdisj : ∀ t : T, (t : V)∉P.support)
    (hcover : ∀ v∈P.support, ∃ t : T, G.Adj v (t : V))
    (hdegree : ∀ t : T, 3≤(P.support.toFinset.filter (fun v => G.Adj v (t : V))).card) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length<Q.length := by
  classical
  by_contra hno
  let m : T → Finset (Fin (P.length+1)) := fun t => pathMask P (t : V)
  have hsep (t : T) : Separated (m t) := by
    intro i h
    exact hno (indexed_one_hub P hP i t (hdisj t)
      ((mem_pathMask P t i.castSucc).mp h.1)
      ((mem_pathMask P t i.succ).mp h.2))
  have hm : ∀ t, Admissible (m t) := by
    intro t
    refine ⟨?_,hsep t⟩
    change 3≤(pathMask P t).card
    rw [pathMask_card_eq P hP t]
    exact hdegree t
  have hmcover : ∀ i, ∃ t, i∈m t := by
    intro i
    obtain ⟨t,ht⟩ := hcover (vertexAt P i) (vertexAt_mem P i)
    exact ⟨t,(mem_pathMask P t i).mpr ht⟩
  obtain ⟨A,B,hAB,i,j,hij,h₁,h₂,h₃,h₄⟩ :=
    short_cover_hasPair hlen m hm hmcover
  have hAB' : (A : V)≠(B : V) := fun h => hAB (Subtype.ext h)
  exact hno (indexed_two_hubs P hP i j (by omega) A B (hdisj A) (hdisj B) hAB'
    ((mem_pathMask P A i.castSucc).mp h₁) ((mem_pathMask P B i.succ).mp h₂)
    ((mem_pathMask P A j.castSucc).mp h₃) ((mem_pathMask P B j.succ).mp h₄))

#print axioms pathMask_card_eq
#print axioms short_cover_hasPair
#print axioms revised_ST_short
end FCSTFour
