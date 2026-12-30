/- P074 literal oriented-edge bridge, UNCOMPILED. The orientation is fixed
   independently of the boundary; the two signs for an edge cannot both occur. -/
import P074NativeFlow
import Mathlib.Data.Fintype.EquivFin
namespace P074
open Finset SimpleGraph
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

def ExactOrientation (G : SimpleGraph V) (S : Finset V) (A : V → V → Prop) : Prop :=
  (∀ v w,(A v w ∨ A w v) ↔ v∈S ∧ w∈S ∧ G.Adj v w) ∧
  (∀ v w,¬(A v w ∧ A w v))

def OrientedBoundaryConnected (S : Finset V) (A : V → V → Prop) : Prop :=
  ∀ b : V → Three,(∑ v∈S,b v)=0 →
    ∃ g : Assignment V,(∀ v w,g v w≠0 ↔ A v w) ∧
      ∀ v∈S,(∑ w∈S,g v w)-(∑ w∈S,g w v)=b v

theorem orientation_exists (G : SimpleGraph V) (S : Finset V) :
    ∃ A,ExactOrientation G S A := by
  classical
  let e := Fintype.equivFin V
  let A : V→V→Prop := fun v w=>v∈S ∧ w∈S ∧ G.Adj v w ∧ e v<e w
  refine ⟨A,?_,?_⟩
  · intro v w
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.1,h.2.2.1⟩
      · exact ⟨h.2.1,h.1,h.2.2.1.symm⟩
    · intro h
      have hne : e v≠e w := fun he=>h.2.2.ne (e.injective he)
      rcases lt_or_gt_of_ne hne with he|he
      · exact Or.inl ⟨h.1,h.2.1,h.2.2,he⟩
      · exact Or.inr ⟨h.2.1,h.1,h.2.2.symm,he⟩
  · intro v w h
    exact lt_asymm h.1.2.2.2 h.2.2.2.2

theorem boundary_orientation_iff (G : SimpleGraph V) (S : Finset V)
    (A : V→V→Prop) (hA : ExactOrientation G S A) :
    ZThreeConnectedOn G S ↔ OrientedBoundaryConnected S A := by
  classical
  constructor
  · intro h b hb
    obtain ⟨f,hf,hfs,hdiv⟩ := h b hb
    let g : Assignment V := fun v w=>if A v w then f v w else 0
    have hg : ∀ v w,g v w≠0 ↔ A v w := by
      intro v w
      by_cases ha:A v w
      · have hn := (hfs v w).mpr ((hA.1 v w).mp (Or.inl ha))
        simp [g,ha,hn]
      · simp [g,ha]
    have hd : ∀ v w,g v w-g w v=f v w := by
      intro v w
      by_cases h1:A v w
      · have h2 : ¬A w v := fun h=>hA.2 v w ⟨h1,h⟩
        simp [g,h1,h2]
      · by_cases h2:A w v
        · simp [g,h1,h2,hf v w]
        · have hf0 : f v w=0 := by
            by_contra hn
            exact ((hA.1 v w).mpr ((hfs v w).mp hn)).elim h1 h2
          simp [g,h1,h2,hf0]
    refine ⟨g,hg,?_⟩
    intro v hv
    rw [←Finset.sum_sub_distrib]
    simpa only [hd,divOn] using hdiv v hv
  · intro h b hb
    obtain ⟨g,hg,hdiv⟩ := h b hb
    let f : Assignment V := fun v w=>g v w-g w v
    refine ⟨f,?_,?_,?_⟩
    · intro v w; unfold f; ring
    · intro v w
      rw [←hA.1 v w]
      by_cases h1:A v w
      · have h2 : ¬A w v := fun he=>hA.2 v w ⟨h1,he⟩
        have hg0 : g w v=0 := not_ne_iff.mp (fun he=>h2 ((hg w v).mp he))
        simp [f,h1,hg0,(hg v w).mpr h1]
      · by_cases h2:A w v
        · have hg0 : g v w=0 := not_ne_iff.mp (fun he=>h1 ((hg v w).mp he))
          simp [f,h2,hg0,(hg w v).mpr h2]
        · have hg0 : g v w=0 := not_ne_iff.mp (fun he=>h1 ((hg v w).mp he))
          have hg0' : g w v=0 := not_ne_iff.mp (fun he=>h2 ((hg w v).mp he))
          simp [f,h1,h2,hg0,hg0']
    · intro v hv
      unfold divOn f
      rw [Finset.sum_sub_distrib]
      exact hdiv v hv

/-- Original fixed-orientation all-zero-sum-boundary property, not simply
   existence of a single flow or an orientation allowed to depend on b. -/
theorem order_ge55_original_z3_connected (G : SimpleGraph V) (hc : NoClaw G)
    (h2 : NoTwoTriangles G) (hδ : ∀ v,3≤G.degree v) (h55 : 55≤Fintype.card V) :
    ∃ A,ExactOrientation G Finset.univ A ∧ OrientedBoundaryConnected Finset.univ A := by
  obtain ⟨A,hA⟩ := orientation_exists G (Finset.univ : Finset V)
  exact ⟨A,hA,(boundary_orientation_iff G _ A hA).mp
    (order_ge55_boundary_connected G hc h2 hδ h55)⟩

#print axioms orientation_exists
#print axioms boundary_orientation_iff
#print axioms order_ge55_original_z3_connected
end P074
