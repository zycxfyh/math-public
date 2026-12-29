import AuditRung
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.Quiver.Path
open scoped Pointwise
open Finset
namespace AbelianCayleyBound
variable {G V:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

-- Native directed edges of a product; the vertical base orientation is reversed in alternate layers.
def VerticalArrow (O:V→V→Prop) (c:Bool) (v w:V) : Prop :=
  if c then O w v else O v w
def ProductArrow (A:Finset G) (O:V→V→Prop) (col:G→Bool) (x y:G×V) : Prop :=
  (Arrow A x.1 y.1 ∧ x.2=y.2) ∨ (VerticalArrow O (col x.1) x.2 y.2 ∧ x.1=y.1)
def productQuiver (A:Finset G) (O:V→V→Prop) (col:G→Bool) : Quiver (G×V) where
  Hom x y := PLift (ProductArrow A O col x y)
abbrev ProductPath (A:Finset G) (O:V→V→Prop) (col:G→Bool) (x y:G×V) :=
  @Quiver.Path (G×V) (productQuiver A O col) x y

def IsOrientation {W:Type*} (H:SimpleGraph W) (O:W→W→Prop) : Prop :=
  ∀ u v, (H.Adj u v ↔ O u v∨O v u) ∧ ¬(O u v∧O v u)

theorem finite_order_orientation [Fintype V] (H:SimpleGraph V) :
    IsOrientation H (fun u v => H.Adj u v ∧ Fintype.equivFin V u < Fintype.equivFin V v) := by
  intro u v
  constructor
  · constructor
    · intro h
      have hn:u≠v:=H.ne_of_adj h
      have he:Fintype.equivFin V u≠Fintype.equivFin V v:=fun he=>hn ((Fintype.equivFin V).injective he)
      rcases lt_or_gt_of_ne he with hlt|hlt
      · exact Or.inl ⟨h,hlt⟩
      · exact Or.inr ⟨h.symm,hlt⟩
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact h
      · exact h.symm
  · rintro ⟨⟨_,h⟩,⟨_,h'⟩⟩
    exact (not_lt_of_ge h.le) h'

theorem vertical_orientation (H:SimpleGraph V) (O:V→V→Prop) (hO:IsOrientation H O) (c:Bool) :
    IsOrientation H (VerticalArrow O c) := by
  intro u v
  cases c
  · exact hO u v
  · exact ⟨(hO u v).1.trans or_comm,(fun h=>(hO u v).2 ⟨h.2,h.1⟩)⟩

theorem product_orientation (A:Finset G) (X:SimpleGraph G)
    (hX:IsOrientation X (Arrow A)) (Y:SimpleGraph V) (O:V→V→Prop)
    (hO:IsOrientation Y O) (col:G→Bool) :
    IsOrientation (X □ Y) (ProductArrow A O col) := by
  intro x y
  have HX:=hX x.1 y.1
  have HY:=vertical_orientation Y O hO (col x.1) x.2 y.2
  constructor
  · rw [SimpleGraph.boxProd_adj]
    constructor
    · rintro (⟨h,hb⟩|⟨h,hg⟩)
      · rcases HX.1.mp h with h|h
        · exact Or.inl (Or.inl ⟨h,hb⟩)
        · exact Or.inr (Or.inl ⟨h,hb.symm⟩)
      · rcases HY.1.mp h with h|h
        · exact Or.inl (Or.inr ⟨h,hg⟩)
        · exact Or.inr (Or.inr ⟨by simpa only [←hg] using h,hg.symm⟩)
    · rintro ((⟨h,hb⟩|⟨h,hg⟩)|(⟨h,hb⟩|⟨h,hg⟩))
      · exact Or.inl ⟨HX.1.mpr (Or.inl h),hb⟩
      · exact Or.inr ⟨HY.1.mpr (Or.inl h),hg⟩
      · exact Or.inl ⟨HX.1.mpr (Or.inr h),hb.symm⟩
      · exact Or.inr ⟨HY.1.mpr (Or.inr (by simpa only [hg] using h)),hg.symm⟩
  · rintro ⟨⟨ha,hb⟩|⟨ha,hg⟩,⟨hb',hb⟩|⟨hb',hg'⟩⟩
    · exact HX.2 ⟨ha,hb'⟩
    · exact ha.2 hg'
    · exact hb'.2 hg
    · exact HY.2 ⟨ha,by simpa only [←hg] using hb'⟩

theorem product_degree (X:SimpleGraph G) (Y:SimpleGraph V) [Fintype V]
    [DecidableRel X.Adj] [DecidableRel Y.Adj] (x:G×V) :
    (X □ Y).degree x=X.degree x.1+Y.degree x.2 := by
  classical
  exact SimpleGraph.degree_boxProd x

#print axioms finite_order_orientation
#print axioms product_orientation
#print axioms product_degree
end AbelianCayleyBound