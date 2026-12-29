import ProductPaths
import TwoColorShift
open Finset
namespace AbelianCayleyBound
variable {G V:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

-- A property of existing native walks, not a second path representation.
def MonoWalk (R:V→V→Prop) {T:SimpleGraph V} {u v:V} (p:T.Walk u v) : Prop :=
  ∀ d∈p.darts,R d.fst d.snd

theorem mono_nil (R:V→V→Prop) (T:SimpleGraph V) (u:V) :
    MonoWalk R (SimpleGraph.Walk.nil:T.Walk u u) := by
  simp [MonoWalk,SimpleGraph.Walk.darts]

theorem mono_cons (R:V→V→Prop) {T:SimpleGraph V} {u v w:V}
    (h:T.Adj u v) (p:T.Walk v w) :
    MonoWalk R (.cons h p) ↔ R u v ∧ MonoWalk R p := by
  simp [MonoWalk,SimpleGraph.Walk.darts_cons]

theorem lift_mono (A:Finset G) (O:V→V→Prop) (col:G→Bool) (x:G)
    (b:Bool) (hb:col x=b) {T:SimpleGraph V} {v w:V} (p:T.Walk v w)
    (hm:MonoWalk (VerticalArrow O b) p) :
    ∃q:ProductPath A O col (x,v) (x,w),productLength A O col q=p.length := by
  letI := productQuiver A O col
  induction p with
  | nil => exact ⟨Quiver.Path.nil,rfl⟩
  | @cons u v w h p ih =>
    have H:=(mono_cons (VerticalArrow O b) h p).mp hm
    obtain ⟨q,hq⟩:=ih H.2
    have e:ProductArrow A O col (x,u) (x,v):=Or.inr ⟨by rw [hb];exact H.1,rfl⟩
    let f : ((x,u):G×V)⟶((x,v):G×V) := ⟨e⟩
    refine ⟨f.toPath.comp q,?_⟩
    unfold productLength at hq ⊢
    rw [Quiver.Path.length_comp,Quiver.Path.length_toPath,hq,SimpleGraph.Walk.length_cons]
    omega

theorem two_block_product_paths (A:Finset G) (O:V→V→Prop)
    (s:G) (hs:s∈A) (hn:s≠0) (ho:Fintype.card G%2=1)
    (T:SimpleGraph V) (dH dT:Nat)
    (hH:∀x y:G,∃l≤dH,Walk A x y l)
    (hT:∀v w:V,∃z:V,∃p:T.Walk v z,∃q:T.Walk z w,
       p.length+q.length≤dT ∧ MonoWalk (VerticalArrow O false) p ∧
       MonoWalk (VerticalArrow O true) q) :
    ∀x y:G×V,∃p:ProductPath A O (rungColor s) x y,
      productLength A O (rungColor s) p≤dH+dT+3 := by
  let col:=rungColor s
  letI := productQuiver A O col
  rintro ⟨x,v⟩ ⟨y,w⟩
  obtain ⟨z,p,q,hpq,hp,hq⟩:=hT v w
  have H:=odd_order_of_generator s hn ho
  obtain ⟨i,j,hij,hci,hcj⟩:=two_rung_requests s x H.1 H.2 false true
  let x1:=x+i•s
  let x2:=x1+j•s
  obtain ⟨p1,h1⟩:=product_horizontal A O col v (horizontal_nsmul A s hs hn x i)
  obtain ⟨p2,h2⟩:=lift_mono A O col x1 false hci p hp
  obtain ⟨p3,h3⟩:=product_horizontal A O col z (horizontal_nsmul A s hs hn x1 j)
  obtain ⟨p4,h4⟩:=lift_mono A O col x2 true hcj q hq
  obtain ⟨l,hl,hw⟩:=hH x2 y
  obtain ⟨p5,h5⟩:=product_horizontal A O col w hw
  refine ⟨(((p1.comp p2).comp p3).comp p4).comp p5,?_⟩
  unfold productLength at h1 h2 h3 h4 h5 ⊢
  simp only [Quiver.Path.length_comp]
  omega

#print axioms mono_cons
#print axioms lift_mono
#print axioms two_block_product_paths
end AbelianCayleyBound