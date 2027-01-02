import Q810CounterexampleRootMean
import Q810CounterexampleToggle

namespace Q810.Counterexample
open Finset SimpleGraph

noncomputable def toggleBase {V : Type*} [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) (x y : V) : SimpleGraph V := by
  classical
  exact if G.Adj x y then Q810.edgeToggle G x y else G

noncomputable def toggleWeight {V : Type*} [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) (x y : V) (S : Finset V) : ℚ := by
  classical
  let K:=toggleBase G x y
  exact if sameComp K S x y then 0
    else (compSize K S x:ℚ)*(compSize K S y:ℚ)

theorem toggleWeight_nonneg {V : Type*} [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) (x y : V) (S : Finset V) :
    0≤toggleWeight G x y S := by
  classical
  unfold toggleWeight
  dsimp only
  split
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem norm_toggle_avg (n : ℕ) (G : SimpleGraph (Fin n)) {x y : Fin n} (hne:x≠y) :
    normDistance G (Q810.edgeToggle G x y)=condAvg {x,y} ∅ (toggleWeight G x y) :=
  toggle_identity n G x y hne

theorem condAvg_mono_present {V : Type*} [Fintype V] [DecidableEq V]
    (present absent : Finset V) (f g : Finset V→ℚ)
    (h : ∀ S, present⊆S → f S≤g S) :
    condAvg present absent f≤condAvg present absent g := by
  unfold condAvg
  apply rootAvg_le
  intro S _
  exact h _ Finset.subset_union_left

/-- Joint cavity lower bound on a fixed extra-retention event. This is
the common factorization used for every within/cross attachment toggle. -/
theorem conditional_two_cavity_lower (n : ℕ) (G : SimpleGraph (Fin n))
    {x y : Fin n} (hne:x≠y) (P A : Finset (Fin n))
    (hP:P⊆Finset.univ \ ({x,y}∪∅)) (hA:A⊆Finset.univ \ ({x,y}∪∅))
    (hPA:Disjoint P A)
    (a b : Arc) (f g : List BaseV→Fin n)
    (hf:Set.InjOn f (pathDomain a:Set (List BaseV)))
    (hg:Set.InjOn g (pathDomain b:Set (List BaseV)))
    (hF:(pathDomain a).image f⊆Finset.univ \ (({x,y}∪P)∪(∅∪A)))
    (hG:(pathDomain b).image g⊆Finset.univ \ (({x,y}∪P)∪(∅∪A)))
    (hd:Disjoint ((pathDomain a).image f) ((pathDomain b).image g))
    (hb:∀ S : Finset (Fin n), ({x,y}:Finset _ )⊆S → P⊆S → Disjoint S A →
      goodVia a f S*goodVia b g S≤toggleWeight G x y S) :
    (1/(2:ℚ)^(P.card+A.card))*(25*25)≤normDistance G (Q810.edgeToggle G x y) := by
  classical
  have hle:condAvg {x,y} ∅ (fun S=>if P⊆S ∧ Disjoint S A
      then goodVia a f S*goodVia b g S else 0)≤
      condAvg {x,y} ∅ (toggleWeight G x y):=by
    apply condAvg_mono_present
    intro S hs
    split
    · rename_i he
      exact hb S hs he.1 he.2
    · exact toggleWeight_nonneg G x y S
  rw [condAvg_refine _ _ P A hP hA hPA] at hle
  rw [condAvg_goodVia_prod a b f g hf hg _ _ hF hG hd] at hle
  rw [norm_toggle_avg n G hne]
  have ha:25≤cleanMass a:=cavity_goal.2.2 a
  have hb':25≤cleanMass b:=cavity_goal.2.2 b
  have hp:(25*25:ℚ)≤cleanMass a*cleanMass b:=
    mul_le_mul ha hb' (by decide) ((by decide : (0:ℚ)≤25).trans ha)
  exact (mul_le_mul_of_nonneg_left hp (div_nonneg (by decide) (pow_nonneg (by decide : (0:ℚ)≤2) _))).trans hle

theorem condAvg_goodVia_separate {V : Type*} [Fintype V] [DecidableEq V]
    (a : Arc) (f : List BaseV→V)
    (hf:Set.InjOn f (pathDomain a:Set (List BaseV)))
    (present absent U : Finset V)
    (hF:(pathDomain a).image f⊆Finset.univ \ (present∪absent))
    (hU:U⊆Finset.univ \ (present∪absent))
    (hd:Disjoint ((pathDomain a).image f) U) (g : Finset V→ℚ) :
    condAvg present absent (fun S=>goodVia a f S*g (S∩U))=
      cleanMass a*avg U g := by
  classical
  have he (S : Finset V) :
    goodVia a f S=goodVia a f (S∩(pathDomain a).image f):=by
    apply goodVia_agree
    intro p hp
    have hm:f p∈(pathDomain a).image f:=Finset.mem_image.mpr ⟨p,hp,rfl⟩
    simp [Finset.mem_inter,hm]
  calc
    _ = condAvg present absent (fun S=>goodVia a f (S∩(pathDomain a).image f)*g (S∩U)):=by
      congr 1
      funext S
      rw [←he S]
    _ = avg ((pathDomain a).image f) (goodVia a f)*avg U g :=
      condAvg_separate present absent _ _ hF hU hd _ _
    _ = _ := by rw [avg_goodVia_image a f hf]

/-- Mixed root-average and cavity lower bound on a fixed retention event.
The second factor is an arbitrary component-size function on its own free
vertices; its actual average is supplied by the root component reindexing. -/
theorem conditional_cavity_mean_lower (n : ℕ) (G : SimpleGraph (Fin n))
    {x y : Fin n} (hne:x≠y) (P A : Finset (Fin n))
    (hP:P⊆Finset.univ \ ({x,y}∪∅)) (hA:A⊆Finset.univ \ ({x,y}∪∅))
    (hPA:Disjoint P A)
    (a : Arc) (f : List BaseV→Fin n)
    (hf:Set.InjOn f (pathDomain a:Set (List BaseV)))
    (hF:(pathDomain a).image f⊆Finset.univ \ (({x,y}∪P)∪(∅∪A)))
    (U : Finset (Fin n)) (hU:U⊆Finset.univ \ (({x,y}∪P)∪(∅∪A)))
    (hd:Disjoint ((pathDomain a).image f) U)
    (g : Finset (Fin n)→ℚ) (m:ℚ) (hm:avg U g=m) (hm0:0≤m)
    (hb:∀ S : Finset (Fin n), ({x,y}:Finset _)⊆S → P⊆S → Disjoint S A →
      goodVia a f S*g (S∩U)≤toggleWeight G x y S) :
    (1/(2:ℚ)^(P.card+A.card))*(25*m)≤normDistance G (Q810.edgeToggle G x y) := by
  classical
  have hle:condAvg {x,y} ∅ (fun S=>if P⊆S ∧ Disjoint S A
      then goodVia a f S*g (S∩U) else 0)≤
      condAvg {x,y} ∅ (toggleWeight G x y):=by
    apply condAvg_mono_present
    intro S hs
    split
    · rename_i he
      exact hb S hs he.1 he.2
    · exact toggleWeight_nonneg G x y S
  rw [condAvg_refine _ _ P A hP hA hPA] at hle
  rw [condAvg_goodVia_separate a f hf _ _ U hF hU hd g,hm] at hle
  rw [norm_toggle_avg n G hne]
  have hp:25*m≤cleanMass a*m:=mul_le_mul_of_nonneg_right (cavity_goal.2.2 a) hm0
  exact (mul_le_mul_of_nonneg_left hp (div_nonneg (by decide) (pow_nonneg (by decide : (0:ℚ)≤2) _))).trans hle

#print axioms toggleWeight_nonneg
#print axioms norm_toggle_avg
#print axioms condAvg_mono_present
#print axioms conditional_two_cavity_lower
#print axioms condAvg_goodVia_separate
#print axioms conditional_cavity_mean_lower
end Q810.Counterexample
