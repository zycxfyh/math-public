import ProductOrientation
open Finset
namespace AbelianCayleyBound
variable {G V:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable (A:Finset G) (O:V→V→Prop) (col:G→Bool)
abbrev productLength {x y:G×V} (p:ProductPath A O col x y) : Nat := @Quiver.Path.length (G×V) (productQuiver A O col) x y p

theorem product_horizontal (v:V) {x y:G} {l:Nat} (h:Walk A x y l) :
    ∃ p:ProductPath A O col (x,v) (y,v),productLength A O col p=l := by
  letI := productQuiver A O col
  induction h with
  | nil => exact ⟨Quiver.Path.nil,rfl⟩
  | snoc _ ha ih =>
    obtain ⟨p,hp⟩:=ih
    exact ⟨p.cons ⟨Or.inl ⟨ha,rfl⟩⟩,congrArg (fun n:Nat=>n+1) hp⟩

theorem product_vertical_step (Y:SimpleGraph V) (hO:IsOrientation Y O)
    (s:G) (hs:s∈A) (hn:s≠0) (hc:∀x b,∃i≤2,col (x+i•s)=b)
    (x:G) {v w:V} (hv:Y.Adj v w) :
    ∃z:G,∃p:ProductPath A O col (x,v) (z,w),productLength A O col p≤3 := by
  letI := productQuiver A O col
  have H:∃b:Bool,VerticalArrow O b v w:=by
    rcases (hO v w).1.mp hv with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b,hb⟩:=H
  obtain ⟨i,hi,hc'⟩:=hc x b
  let z:=x+i•s
  obtain ⟨p,hp⟩:=product_horizontal A O col v (horizontal_nsmul A s hs hn x i)
  have e : (z,v) ⟶ (z,w) := ⟨Or.inr ⟨by change VerticalArrow O (col z) v w; rw [show col z=b from hc']; exact hb,rfl⟩⟩
  exact ⟨z,p.cons e,by unfold productLength at hp ⊢; rw [Quiver.Path.length_cons];omega⟩

theorem product_vertical_walk (Y:SimpleGraph V) (hO:IsOrientation Y O)
    (s:G) (hs:s∈A) (hn:s≠0) (hc:∀x b,∃i≤2,col (x+i•s)=b)
    {v w:V} (q:Y.Walk v w) : ∀ x:G,
    ∃z:G,∃p:ProductPath A O col (x,v) (z,w),productLength A O col p≤3*q.length := by
  letI := productQuiver A O col
  induction q with
  | nil => intro x;exact ⟨x,Quiver.Path.nil,by simp [productLength]⟩
  | cons hv q ih =>
    intro x
    obtain ⟨z,p,hp⟩:=product_vertical_step A O col Y hO s hs hn hc x hv
    obtain ⟨z',p',hp'⟩:=ih z
    exact ⟨z',p.comp p',by unfold productLength at hp hp' ⊢; rw [Quiver.Path.length_comp,SimpleGraph.Walk.length_cons];omega⟩

theorem product_paths (Y:SimpleGraph V) (hO:IsOrientation Y O)
    (s:G) (hs:s∈A) (hn:s≠0) (hc:∀x b,∃i≤2,col (x+i•s)=b)
    (dH dY:Nat) (hH:∀x y:G,∃l≤dH,Walk A x y l)
    (hY:∀v w:V,∃q:Y.Walk v w,q.length≤dY) :
    ∀x y:G×V,∃p:ProductPath A O col x y,productLength A O col p≤dH+3*dY := by
  letI := productQuiver A O col
  rintro ⟨x,v⟩ ⟨y,w⟩
  obtain ⟨q,hq⟩:=hY v w
  obtain ⟨z,p,hp⟩:=product_vertical_walk A O col Y hO s hs hn hc q x
  obtain ⟨l,hl,hw⟩:=hH z y
  obtain ⟨p',hp'⟩:=product_horizontal A O col w hw
  exact ⟨p.comp p',by unfold productLength at hp hp' ⊢; rw [Quiver.Path.length_comp];omega⟩

-- This statement employs existing native Quiver.Path and SimpleGraph.boxProd.
theorem cartesian_general [Fintype V] (X:SimpleGraph G) (hX:IsOrientation X (Arrow A))
    (Y:SimpleGraph V) (s:G) (hs:s∈A) (hn:s≠0)
    (ho:Fintype.card G%2=1) (dH dY:Nat)
    (hH:∀x y:G,∃l≤dH,Walk A x y l)
    (hY:∀v w:V,∃q:Y.Walk v w,q.length≤dY) :
    ∃ O:V→V→Prop,∃col:G→Bool,
      IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀ x y:G×V,∃p:ProductPath A O col x y,productLength A O col p≤dH+3*dY := by
  let O : V→V→Prop := fun u v=>Y.Adj u v ∧ Fintype.equivFin V u < Fintype.equivFin V v
  have hO:IsOrientation Y O:=finite_order_orientation Y
  have H:=odd_order_of_generator s hn ho
  exact ⟨O,rungColor s,product_orientation A X hX Y O hO _, 
    product_paths A O _ Y hO s hs hn (rung_color_reaches s H.1 H.2) dH dY hH hY⟩

#print axioms product_horizontal
#print axioms product_vertical_walk
#print axioms product_paths
#print axioms cartesian_general
end AbelianCayleyBound