import RungColor
import RungArithmetic
open scoped Pointwise
open Finset
namespace AbelianCayleyBound
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def RungAdj (A:Finset G) (x y:G×Bool) : Prop :=
  (x.2=y.2 ∧ Adj A x.1 y.1) ∨ (x.1=y.1 ∧ x.2≠y.2)

def RungArrow (A:Finset G) (color:G→Bool) (x y:G×Bool) : Prop :=
  (x.2=y.2 ∧ Arrow A x.1 y.1) ∨
  (x.1=y.1 ∧ x.2≠y.2 ∧ x.2=color x.1)

theorem rung_orientation (A:Finset G) (hS:A∩(-A)={0}) (color:G→Bool) (x y:G×Bool) :
    (RungAdj A x y↔RungArrow A color x y ∨ RungArrow A color y x) ∧
    ¬(RungArrow A color x y∧RungArrow A color y x) := by
  have H:=arrow_orientation A hS x.1 y.1
  have hrev:=arrow_orientation A hS y.1 x.1
  constructor
  · constructor
    · rintro (⟨h,hxy⟩|⟨h,hn⟩)
      · rcases H.1.mp hxy with ha|ha
        · exact Or.inl (Or.inl ⟨h,ha⟩)
        · exact Or.inr (Or.inl ⟨h.symm,ha⟩)
      · by_cases hc:x.2=color x.1
        · exact Or.inl (Or.inr ⟨h,hn,hc⟩)
        · right;right
          refine ⟨h.symm,Ne.symm hn,?_⟩
          rw [←h]
          cases hx:x.2 <;> cases hy:y.2 <;> cases hz:color x.1 <;> simp_all
    · rintro ((⟨h,ha⟩|⟨h,hn,hc⟩)|(⟨h,ha⟩|⟨h,hn,hc⟩))
      · exact Or.inl ⟨h,H.1.mpr (Or.inl ha)⟩
      · exact Or.inr ⟨h,hn⟩
      · exact Or.inl ⟨h.symm,H.1.mpr (Or.inr ha)⟩
      · exact Or.inr ⟨h.symm,Ne.symm hn⟩
  · rintro ⟨⟨hx,hxy⟩|⟨hx,hxy,hc⟩,⟨hy,hyx⟩|⟨hy,hyx,hd⟩⟩
    · exact H.2 ⟨hxy,hyx⟩
    · exact hyx hx.symm
    · exact hxy hy.symm
    · exact hxy (hc.trans ((congrArg color hx).trans hd.symm))

inductive RWalk (A:Finset G) (color:G→Bool) : (G×Bool)→(G×Bool)→Nat→Prop
  | nil (x:G×Bool) : RWalk A color x x 0
  | snoc {x y z:G×Bool} {l:Nat} :
      RWalk A color x y l→RungArrow A color y z→RWalk A color x z (l+1)

theorem rwalk_append {A:Finset G} {color:G→Bool} {x y z:G×Bool} {l m:Nat}
    (h1:RWalk A color x y l) (h2:RWalk A color y z m) :
    RWalk A color x z (l+m) := by
  induction h2 with
  | nil => simpa using h1
  | snoc _ ha ih =>
    simpa [Nat.add_assoc] using RWalk.snoc ih ha

theorem rwalk_lift (A:Finset G) (color:G→Bool) (b:Bool) {x y:G} {l:Nat}
    (hw:Walk A x y l) : RWalk A color (x,b) (y,b) l := by
  induction hw with
  | nil => exact RWalk.nil _
  | snoc _ ha ih => exact RWalk.snoc ih (Or.inl ⟨rfl,ha⟩)

theorem horizontal_nsmul (A:Finset G) (s:G) (hs:s∈A) (hn:s≠0) (x:G) (i:Nat) :
    Walk A x (x+i•s) i := by
  induction i with
  | zero => simpa using Walk.nil (A:=A) x
  | succ i ih =>
    have H:Arrow A (x+i•s) (x+(i+1)•s):=by
      rw [succ_nsmul,←add_assoc]
      constructor
      · simpa using hs
      · intro H
        exact hn (add_left_cancel (H.trans (add_zero _).symm))
    exact Walk.snoc ih H

theorem rung_product_paths (A:Finset G) (s:G) (hs:s∈A) (hn:s≠0)
    (color:G→Bool) (hc:∀ x b,∃ i≤2,color (x+i•s)=b)
    (D:Nat) (hpath:∀ x y,∃l≤D,Walk A x y l) :
    ∀ x y:G×Bool, ∃l≤D+3,RWalk A color x y l := by
  rintro ⟨x,b⟩ ⟨y,c⟩
  by_cases h:b=c
  · subst c
    obtain ⟨l,hl,hw⟩:=hpath x y
    exact ⟨l,by omega,rwalk_lift A color b hw⟩
  · obtain ⟨i,hi,hc1⟩:=hc x b
    let z:=x+i•s
    have hmove:RWalk A color (x,b) (z,b) i:=rwalk_lift A color b (horizontal_nsmul A s hs hn x i)
    have hrung:RungArrow A color (z,b) (z,c):=Or.inr ⟨rfl,h,hc1.symm⟩
    have hmid:=RWalk.snoc hmove hrung
    obtain ⟨l,hl,hw⟩:=hpath z y
    exact ⟨i+1+l,by omega,rwalk_append hmid (rwalk_lift A color c hw)⟩

-- Explicit original horizontal degree and nonzero generator. Odd order
-- conditions can be discharged from finite odd |G| and generator membership.
theorem rung_product_bound (A:Finset G) (h0:0∈A) (hS:A∩(-A)={0})
    (hgen:AddSubgroup.closure (↑A:Set G)=⊤)
    (s:G) (hs:s∈A) (hn:s≠0) (hq:3≤addOrderOf s)
    (hodd:addOrderOf s%2=1)
    (e:Nat) (he:(A∪(-A)).card=e+1) (he2:2≤e) (hev:e%2=0)
    (hh:5≤Fintype.card G) (hhodd:Fintype.card G%2=1) :
    ∃ color:G→Bool,
      (∀ x y, (RungAdj A x y↔RungArrow A color x y∨RungArrow A color y x) ∧
        ¬(RungArrow A color x y∧RungArrow A color y x)) ∧
      ∀ x y,∃l,RWalk A color x y l ∧ l*(e+2)≤6*Fintype.card G := by
  let H:=Fintype.card G
  let D:=steps H (e+1)
  have hd:e+1≤H:=by rw [←he];exact card_le_univ _
  have hD:D*(e+1)<3*H:=strict_steps _ _ _ (by omega) (by omega) le_rfl
  have hbound:=rung_bound H e D hh he2 hev hhodd hd hD
  have hwalk:∀ x y:G,∃l≤D,Walk A x y l:=by
    simpa [D,H,he] using (cayley_orientation_strict A h0 hS hgen).2
  refine ⟨rungColor s,rung_orientation A hS _,?_⟩
  intro x y
  obtain ⟨l,hl,hw⟩:=rung_product_paths A s hs hn _ (rung_color_reaches s hq hodd) D hwalk x y
  exact ⟨l,hw,(Nat.mul_le_mul_right _ hl).trans hbound⟩

#print axioms rung_orientation
#print axioms rung_product_paths
#print axioms rung_product_bound
end AbelianCayleyBound
