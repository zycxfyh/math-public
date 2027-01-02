import Q810CounterexampleCavityImage
import Q810CounterexampleAverage

namespace Q810.Counterexample
open Finset

noncomputable def pathDomain (a : Arc) : Finset (List BaseV) := (nodes R a).erase []

/-- The finite cavity good mass with retained variables reindexed by
an arbitrary native vertex injection on nonroot words. -/
noncomputable def goodVia {V : Type*} [DecidableEq V] (a : Arc)
    (f : List BaseV → V) (S : Finset V) : ℚ := by
  classical
  let T:=(pathDomain a).filter (fun p=>f p∈S)
  exact if avoidsFrontier R a T then ((cluster R a T).card:ℚ) else 0

theorem goodVia_agree {V : Type*} [DecidableEq V] (a : Arc)
    (f : List BaseV→V) (S T : Finset V)
    (h : ∀ p∈pathDomain a, f p∈S ↔ f p∈T) :
    goodVia a f S=goodVia a f T := by
  classical
  have he:(pathDomain a).filter (fun p=>f p∈S)=
      (pathDomain a).filter (fun p=>f p∈T):=by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (h p)
  unfold goodVia
  rw [he]

theorem goodVia_word {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) (S : Finset (Fin n)) :
    goodVia (arcOf Y hxy) (liftEnd Y x) S=(wordGoodCount Y hxy S:ℚ) := by
  classical
  unfold goodVia wordGoodCount pathDomain wordRetained wordDomain
  split <;> simp_all

theorem avg_goodVia_image {V : Type*} [DecidableEq V] (a : Arc)
    (f : List BaseV→V) (hf : Set.InjOn f (pathDomain a:Set (List BaseV))) :
    avg ((pathDomain a).image f) (goodVia a f)=cleanMass a := by
  classical
  let g : Finset (List BaseV)→ℚ := fun T=>
    if avoidsFrontier R a T then ((cluster R a T).card:ℚ) else 0
  have hh:=avg_image_reindex (pathDomain a) f hf g
  exact hh

/-- Conditional retention preserves the uniform cavity variables whenever
the entire reindexed nonroot domain is free. -/
theorem condAvg_goodVia {V : Type*} [Fintype V] [DecidableEq V] (a : Arc)
    (f : List BaseV→V) (hf : Set.InjOn f (pathDomain a:Set (List BaseV)))
    (present absent : Finset V)
    (hfree : (pathDomain a).image f ⊆ Finset.univ \ (present ∪ absent)) :
    condAvg present absent (goodVia a f)=cleanMass a := by
  classical
  let W:=(pathDomain a).image f
  let U:Finset V:=Finset.univ \ (present ∪ absent)
  have he : ∀ S : Finset V, goodVia a f (present ∪ S)=goodVia a f (S ∩ W):=by
    intro S
    apply goodVia_agree
    intro p hp
    have hw:f p∈W:=Finset.mem_image.mpr ⟨p,hp,rfl⟩
    have hnot:f p∉present:=by
      have h: f p∈U:=hfree hw
      exact fun hmem=>(Finset.mem_sdiff.mp h).2 (Finset.mem_union.mpr (Or.inl hmem))
    simp [Finset.mem_union,Finset.mem_inter,hnot,hw]
  unfold condAvg
  change avg U (fun S=>goodVia a f (present ∪ S))=cleanMass a
  calc
    _ = avg U (fun S=>goodVia a f (S∩W)) := by
      apply avg_congr
      intro S _
      exact he S
    _ = avg W (goodVia a f) := avg_marginal W U hfree _
    _ = cleanMass a := avg_goodVia_image a f hf

/-- Exact independence of two clean cavities on disjoint free variables,
even if they are embedded in different attachments of the same graph. -/
theorem condAvg_goodVia_prod {V : Type*} [Fintype V] [DecidableEq V]
    (a b : Arc) (f g : List BaseV→V)
    (hf : Set.InjOn f (pathDomain a:Set (List BaseV)))
    (hg : Set.InjOn g (pathDomain b:Set (List BaseV)))
    (present absent : Finset V)
    (hF : (pathDomain a).image f ⊆ Finset.univ \ (present ∪ absent))
    (hG : (pathDomain b).image g ⊆ Finset.univ \ (present ∪ absent))
    (hd : Disjoint ((pathDomain a).image f) ((pathDomain b).image g)) :
    condAvg present absent (fun S=>goodVia a f S * goodVia b g S)=cleanMass a*cleanMass b := by
  classical
  have hf' (S : Finset V) :
    goodVia a f S=goodVia a f (S∩(pathDomain a).image f):=by
    apply goodVia_agree
    intro p hp
    have hm:f p∈(pathDomain a).image f:=Finset.mem_image.mpr ⟨p,hp,rfl⟩
    simp [Finset.mem_inter,hm]
  have hg' (S : Finset V) :
    goodVia b g S=goodVia b g (S∩(pathDomain b).image g):=by
    apply goodVia_agree
    intro p hp
    have hm:g p∈(pathDomain b).image g:=Finset.mem_image.mpr ⟨p,hp,rfl⟩
    simp [Finset.mem_inter,hm]
  calc
    _ = condAvg present absent (fun S=>
        goodVia a f (S∩(pathDomain a).image f) *
        goodVia b g (S∩(pathDomain b).image g)) := by
      congr 1
      funext S
      exact congrArg₂ (·*·) (hf' S) (hg' S)
    _ = avg ((pathDomain a).image f) (goodVia a f) *
        avg ((pathDomain b).image g) (goodVia b g) :=
      condAvg_separate present absent _ _ hF hG hd _ _
    _ = _ := by rw [avg_goodVia_image a f hf,avg_goodVia_image b g hg]

#print axioms goodVia_agree
#print axioms goodVia_word
#print axioms avg_goodVia_image
#print axioms condAvg_goodVia
#print axioms condAvg_goodVia_prod
end Q810.Counterexample
