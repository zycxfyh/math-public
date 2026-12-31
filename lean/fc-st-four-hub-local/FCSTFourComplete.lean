/- STATIC whole bounded |T|≤4 variant of revised ST.
   Long case consumes actual eight-window theorem and separate splice;
   short case consumes actual graph two-pair mechanism and small
   one-mask characterizations. Stronger than the original hypotheses:
   neither inducedness nor independence of T is needed. -/
import FCSTFourShortGraph
import Mathlib.Data.Set.Card

namespace FCSTFour
variable {V : Type*} {G : SimpleGraph V} {x y : V}

theorem revised_ST_long_four (P : G.Walk x y) (hP : P.IsPath)
    (hlen : 7≤P.length) (T : Set V) [Fintype T] (hcard : Fintype.card T≤4)
    (hdisj : ∀ t : T, (t : V)∉P.support)
    (hcover : ∀ v∈P.support, ∃ t : T, G.Adj v (t : V)) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length<Q.length := by
  classical
  have hlen' : 8≤P.length+1 := by omega
  let e8 : Fin 8 → Fin (P.length+1) := fun i => ⟨i.val,by
    have hi := i.isLt
    omega⟩
  let p : Fin 8 → V := vertexAt P ∘ e8
  have he8 : Function.Injective e8 := by
    intro i j he
    exact Fin.ext (congrArg (fun z : Fin (P.length+1) => z.val) he)
  have hp : Function.Injective p := (vertexAt_injective P hP).comp he8
  have hmem (i : Fin 8) : p i∈P.support := vertexAt_mem P (e8 i)
  have hpath (i : Fin 7) : G.Adj (p i.castSucc) (p i.succ) := by
    let k : Fin P.length := ⟨i.val,by have hi := i.isLt; omega⟩
    exact vertexAt_adj P k
  let sel : Fin 8 → T := fun i => Classical.choose (hcover (p i) (hmem i))
  have hsel (i : Fin 8) : G.Adj (p i) (sel i : V) :=
    Classical.choose_spec (hcover (p i) (hmem i))
  letI : Nonempty T := ⟨sel 0⟩
  let e := Fintype.equivFin T
  let lab : T → Fin 4 := fun t => ⟨(e t).val,lt_of_lt_of_le (e t).isLt hcard⟩
  have hLab : Function.Injective lab := by
    intro t t' h
    apply e.injective
    exact Fin.ext (congrArg (fun z : Fin 4 => z.val) h)
  let hubs : Fin 4 → V := fun k => (Function.invFun lab k : T)
  let w : Fin 8 → Fin 4 := lab ∘ sel
  have hhub (i : Fin 8) : hubs (w i)=(sel i : V) :=
    congrArg Subtype.val (Function.leftInverse_invFun hLab (sel i))
  have hattach (i : Fin 8) : G.Adj (p i) (hubs (w i)) := by
    rw [hhub]
    exact hsel i
  have hdisj' : ∀ i, hubs (w i)∉P.support := by
    intro i
    rw [hhub]
    exact hdisj (sel i)
  have hident : ∀ i j, hubs (w i)=hubs (w j) → w i=w j := by
    intro i j h
    rw [hhub i,hhub j] at h
    exact congrArg lab (Subtype.ext h)
  by_cases hne : AdjacentNE w
  · have htake : List.ofFn p=P.support.take 8 := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i<8
      · rw [List.getElem?_ofFn,dif_pos hi,List.getElem?_take_of_lt hi]
        exact (vertexAt_some P (e8 ⟨i,hi⟩)).symm
      · rw [List.getElem?_ofFn,dif_neg hi,List.getElem?_eq_none (by simp; omega)]
    have hdecomp : P.support=([]++List.ofFn p)++P.support.drop 8 := by
      rw [htake,List.nil_append,List.take_append_drop]
    exact arbitrary_path_window_detour G P hP [] (P.support.drop 8)
      p hubs w hdecomp hp hdisj' hident hpath hattach hne
  · unfold AdjacentNE at hne
    obtain ⟨i,hi⟩ := not_forall.mp hne
    have he : w i.castSucc=w i.succ := not_not.mp hi
    let k : Fin P.length := ⟨i.val,by have h := i.isLt; omega⟩
    apply indexed_one_hub P hP k (hubs (w i.castSucc)) (hdisj' i.castSucc)
    · exact hattach i.castSucc
    · rw [he]
      exact hattach i.succ

/-- Actual complete bounded-hub revised-ST criterion, with exact degree
    counts on distinct original path vertices and finite T. -/
theorem revised_ST_four [DecidableEq V] [DecidableRel G.Adj]
    (P : G.Walk x y) (hP : P.IsPath) (T : Set V) [Fintype T]
    (hcard : Fintype.card T≤4)
    (hdisj : ∀ t : T, (t : V)∉P.support)
    (hcover : ∀ v∈P.support, ∃ t : T, G.Adj v (t : V))
    (hdegree : ∀ t : T, 3≤(P.support.toFinset.filter (fun v => G.Adj v (t : V))).card) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length<Q.length := by
  by_cases hlen : P.length≤6
  · exact revised_ST_short P hP hlen T hdisj hcover hdegree
  · exact revised_ST_long_four P hP (by omega) T hcard hdisj hcover

/-- Literal finite S,T neighborhood statement corresponding to the
    bounded-|T| subclass of Du–Zhan §3 Conjecture 4. Inducedness,
    independence and coverage of the rest of V are unnecessary:
    this stronger premise set is implied by the original conditions. -/
theorem literal_revised_ST_four [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : G.Walk x y) (hP : P.IsPath) (S T : Set V) (hST : Disjoint S T)
    (hS : ∀ v, v∈S ↔ v∈P.support) (hcard : T.ncard≤4)
    (hcover : ∀ v∈S, ∃ t∈T, G.Adj v t)
    (hdegree : ∀ t∈T, 3≤({v | v∈S ∧ G.Adj v t} : Set V).ncard) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length<Q.length := by
  classical
  letI : Fintype T := T.toFinite.fintype
  have hc : Fintype.card T≤4 := by simpa only [Set.fintypeCard_eq_ncard] using hcard
  have hout : ∀ t : T, (t : V)∉P.support := by
    intro t ht
    exact Set.disjoint_left.mp hST ((hS _).mpr ht) t.property
  have hcov : ∀ v∈P.support, ∃ t : T, G.Adj v (t : V) := by
    intro v hv
    obtain ⟨t,ht,ha⟩ := hcover v ((hS v).mpr hv)
    exact ⟨⟨t,ht⟩,ha⟩
  have hd : ∀ t : T, 3≤(P.support.toFinset.filter (fun v => G.Adj v (t : V))).card := by
    intro t
    have he : ({v | v∈S ∧ G.Adj v (t : V)} : Set V) =
        (P.support.toFinset.filter (fun v => G.Adj v (t : V)) : Set V) := by
      ext v
      simp [hS]
    have hd' := hdegree t t.property
    rwa [he,Set.ncard_coe_finset] at hd'
  exact revised_ST_four P hP T hc hout hcov hd

#print axioms revised_ST_long_four
#print axioms revised_ST_four
#print axioms literal_revised_ST_four
end FCSTFour
