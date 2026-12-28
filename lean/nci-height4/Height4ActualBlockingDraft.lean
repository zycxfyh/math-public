/- UNCOMPILED. Concrete algebraic blocking for ALL original da-trees.
   No appeal to the published no-winning-tree assertion. Each allowed leaf
   is checked from the actual finite support, and the residual propagates
   through the guarded operations. -/
import Height4LineMobiusDraft
import Height4IncidenceMomentsDraft
set_option autoImplicit false
open scoped BigOperators

namespace NCIHeight4.Block
open NCIHeight3.Poset
open NCIHeight4
open NCIHeight4.Mobius (P)
open NCIHeight4.Family (point nonempty_ne_top)
noncomputable section
attribute [local instance] Classical.propDecidable
variable {X L : Type} [Fintype X] [DecidableEq X] (G : PlaneSupports X L)

def principalState (v : Closed G) : Closed G → Bool := fun x => (P G).leB x v

theorem principal_bit (v w : Closed G) :
    bit (principalState G v) w = if v.val ⊆ w.val then 1 else 0 := by
  have h : principalState G v w = true ↔ v.val ⊆ w.val :=
    reflectedLe (supportsOrder G) w v
  simp [bit,h]

theorem leaf_projection_small (mu : Closed G → Int) (v : Closed G)
    (h : LeafAllowed (P G) mu v) :
    (project (point G) (principalState G v)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro q hq r hr
  have hv := (nonempty_ne_top G v).mpr h.1
  obtain ⟨x,hx⟩ := hv
  have hq' : (P G).leB (point G q) v = true := (Finset.mem_filter.mp hq).2
  have hr' : (P G).leB (point G r) v = true := (Finset.mem_filter.mp hr).2
  have h1 := (reflectedLe (supportsOrder G) (point G q) v).mp hq'
  have h2 := (reflectedLe (supportsOrder G) (point G r) v).mp hr'
  have hqx : x=q := Finset.mem_singleton.mp (h1 hx)
  have hrx : x=r := Finset.mem_singleton.mp (h2 hx)
  exact hqx.symm.trans hrx

abbrev PairIndex (l : L) := (G.pairs l : Type)
def residual (l : L) (s : Closed G → Bool) :=
  lineResidual (point G) (lineNode G l) (pairNode G l)
    (G.line l) (Finset.univ : Finset (PairIndex G l)) Subtype.val s

theorem residual_bottom (l : L) :
    residual G l (principalState G ⟨Finset.univ,.full⟩) = 0 := by
  classical
  have hp := G.p_large
  have hx := G.plane_large
  have hNo : ∀ S : Finset X, S.card < Fintype.card X →
      ¬ (Finset.univ : Finset X) ⊆ S := by
    intro S hc hs
    have hl := Finset.card_le_card hs
    rw [Finset.card_univ] at hl
    omega
  have hB : bit (principalState G ⟨Finset.univ,.full⟩) (lineNode G l)=0 := by
    rw [principal_bit]
    change (if (Finset.univ : Finset X) ⊆ G.line l then (1:Int) else 0)=0
    exact if_neg (hNo (G.line l) (by rw [G.line_card l]; omega))
  have hA : ∀ q, bit (principalState G ⟨Finset.univ,.full⟩) (point G q)=0 := by
    intro q
    rw [principal_bit]
    change (if (Finset.univ : Finset X) ⊆ {q} then (1:Int) else 0)=0
    exact if_neg (hNo {q} (by simp; omega))
  have hC : ∀ e : PairIndex G l,
      bit (principalState G ⟨Finset.univ,.full⟩) (pairNode G l e)=0 := by
    intro e
    rw [principal_bit]
    change (if (Finset.univ : Finset X) ⊆ e.val then (1:Int) else 0)=0
    exact if_neg (hNo e.val (by rw [G.pair_card l e.val e.property]; omega))
  simp [residual,lineResidual,hA,hB,hC]

theorem residual_point (l : L) (q : X) :
    residual G l (principalState G (point G q)) = 0 := by
  classical
  have hA : ∀ r, bit (principalState G (point G q)) (point G r) =
    if q=r then 1 else 0 := by
    intro r; simp [principal_bit,point,Finset.singleton_subset_iff]
  have hB : bit (principalState G (point G q)) (lineNode G l)=
    if q∈G.line l then 1 else 0 := by
    simp [principal_bit,point,lineNode,Finset.singleton_subset_iff]
  have hC : ∀ e : PairIndex G l, bit (principalState G (point G q)) (pairNode G l e)=
    if q∈e.val then 1 else 0 := by
    intro e
    simp [principal_bit,point,pairNode,Finset.singleton_subset_iff]
  simp [residual,lineResidual,hA,hB,hC]

theorem residual_pair (l k : L) (e : PairIndex G k) :
    residual G l (principalState G (pairNode G k e)) = 0 := by
  classical
  have ec := G.pair_card k e.val e.property
  have hA : ∀ q, bit (principalState G (pairNode G k e)) (point G q)=0 := by
    intro q
    rw [principal_bit]
    apply if_neg
    intro h
    have hc := Finset.card_le_card h
    change e.val.card≤({q}:Finset X).card at hc
    simp [ec] at hc
  by_cases hl : l=k
  · subst k
    have hB : bit (principalState G (pairNode G l e)) (lineNode G l)=1 := by
      rw [principal_bit]
      change (if e.val⊆G.line l then (1:Int) else 0)=1
      exact if_pos (G.pair_on_line l e.val e.property)
    have hC : ∀ f : PairIndex G l, bit (principalState G (pairNode G l e))
        (pairNode G l f) = if e=f then 1 else 0 := by
      intro f
      rw [principal_bit]
      have iff : e.val⊆f.val ↔ e=f := by
        constructor
        · intro h
          apply Subtype.ext
          exact Finset.eq_of_subset_of_card_le h (by rw [ec,G.pair_card l f.val f.property])
        · intro h; subst f; exact fun _ a=>a
      change (if e.val⊆f.val then (1:Int) else 0) = _
      simp [iff]
    simp [residual,lineResidual,hA,hB,hC]
  · have hB : bit (principalState G (pairNode G k e)) (lineNode G l)=0 := by
      rw [principal_bit]
      exact if_neg (fun h => hl (pair_only_own_line G l k e h))
    have hC : ∀ f : PairIndex G l, bit (principalState G (pairNode G k e))
        (pairNode G l f)=0 := by
      intro f
      rw [principal_bit]
      exact if_neg (fun h => hl (pair_only_own_line G l k e
        (Finset.Subset.trans h (G.pair_on_line l f.val f.property))))
    simp [residual,lineResidual,hA,hB,hC]

theorem residual_leaf (mu : Closed G → Int) (hm : Mobius (P G) mu)
    (hcount : ∀ l, (G.pairs l).card=G.p-1) (l : L) (v : Closed G)
    (allowed : LeafAllowed (P G) mu v) :
    residual G l (principalState G v)=0 := by
  obtain ⟨v,hv⟩ := v
  cases hv with
  | empty => exact False.elim (allowed.1 rfl)
  | full => exact residual_bottom G l
  | point q => exact residual_point G l q
  | selected k e he => exact residual_pair G l k ⟨v,he⟩
  | line k => exact False.elim (allowed.2 (mu_line_zero G mu hm k (hcount k)))

theorem residual_all_nodes (mu : Closed G → Int) (hm : Mobius (P G) mu)
    (hcount : ∀ l, (G.pairs l).card=G.p-1)
    {d : DaTree (Closed G)} {s : Closed G → Bool}
    (h : DaEvaluates (P G) mu d s) (l : L) : residual G l s=0 := by
  exact residual_tree (P G) mu (point G) (lineNode G l) (pairNode G l)
    (G.line l) Finset.univ Subtype.val (residual_leaf G mu hm hcount l) h

theorem sum_point_state (T : Finset X) (s : Closed G → Bool) :
    (∑ q ∈ T, bit s (point G q)) =
      ((project (point G) s ∩ T).card : Int) := by
  classical
  have h : project (point G) s ∩ T = T.filter (fun q => s (point G q)=true) := by
    ext q
    simp [project,and_comm]
  rw [h,Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro q _
  cases hq : s (point G q) <;> simp [bit,hq]

/-- Admissibility at every node: a line containing at least two selected
    level-1 points must contain a marked selected point. -/
theorem actual_admissibility (mu : Closed G → Int) (hm : Mobius (P G) mu)
    (hcount : ∀ l, (G.pairs l).card=G.p-1)
    (M : L → Finset X) (onLine : ∀ l, M l ⊆ G.line l)
    (endpoints : ∀ l e, e ∈ G.pairs l → e ⊆ M l)
    {d : DaTree (Closed G)} {s : Closed G → Bool}
    (h : DaEvaluates (P G) mu d s) :
    ∀ l, 2 ≤ (project (point G) s ∩ G.line l).card →
      ∃ q ∈ project (point G) s ∩ G.line l, q∈M l := by
  classical
  intro l hcard
  by_contra hnone
  have absent : ∀ q ∈ M l, s (point G q)=false := by
    intro q hq
    cases hs : s (point G q)
    · rfl
    · apply False.elim
      apply hnone
      refine ⟨q,Finset.mem_inter.mpr ⟨?_,onLine l hq⟩,hq⟩
      simp [project,hs]
  have zero := residual_all_nodes G mu hm hcount h l
  have bound := blocked_count (point G) (lineNode G l) (pairNode G l)
    (G.line l) (M l) Finset.univ Subtype.val
    (fun e _ => endpoints l e.val e.property) s zero absent
  rw [sum_point_state] at bound
  omega

end
end NCIHeight4.Block
