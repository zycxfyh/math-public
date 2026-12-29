import RemainderPacking
open Finset
namespace AbelianCayleyBound
variable {G V:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

-- Pair consecutive vertical arrows: two checked color requests cost at most three shifts.
theorem paired_vertical_step (A:Finset G) (O:V→V→Prop) (Y:SimpleGraph V)
    (hO:IsOrientation Y O) (s:G) (hs:s∈A) (hn:s≠0)
    (ho:Fintype.card G%2=1) (x:G) {u v w:V} (h1:Y.Adj u v) (h2:Y.Adj v w) :
    ∃z:G,∃p:ProductPath A O (rungColor s) (x,u) (z,w),
      productLength A O (rungColor s) p≤5 := by
  let col:=rungColor s
  letI:=productQuiver A O col
  have chooseColor : ∀{u v:V},Y.Adj u v→∃b:Bool, VerticalArrow O b u v:=by
    intro u v hv
    rcases (hO u v).1.mp hv with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b,hb⟩:=chooseColor h1
  obtain ⟨c,hc⟩:=chooseColor h2
  have H:=odd_order_of_generator s hn ho
  obtain ⟨i,j,hij,hi,hj⟩:=two_rung_requests s x H.1 H.2 b c
  let x1:=x+i•s
  let x2:=x1+j•s
  obtain ⟨p1,hp1⟩:=product_horizontal A O col u (horizontal_nsmul A s hs hn x i)
  have M1:MonoWalk (VerticalArrow O b) h1.toWalk:=
    (mono_cons _ h1 _).mpr ⟨hb,mono_nil _ _ _⟩
  obtain ⟨p2,hp2⟩:=lift_mono A O col x1 b hi h1.toWalk M1
  obtain ⟨p3,hp3⟩:=product_horizontal A O col v (horizontal_nsmul A s hs hn x1 j)
  have M2:MonoWalk (VerticalArrow O c) h2.toWalk:=
    (mono_cons _ h2 _).mpr ⟨hc,mono_nil _ _ _⟩
  obtain ⟨p4,hp4⟩:=lift_mono A O col x2 c hj h2.toWalk M2
  refine ⟨x2,((p1.comp p2).comp p3).comp p4,?_⟩
  unfold productLength at hp1 hp2 hp3 hp4 ⊢
  simp only [Quiver.Path.length_comp]
  rw [SimpleGraph.Adj.length_toWalk] at hp2 hp4
  omega

def pairedCost (n:Nat) : Nat := 5*(n/2)+3*(n%2)

theorem paired_vertical_walk (A:Finset G) (O:V→V→Prop) (Y:SimpleGraph V)
    (hO:IsOrientation Y O) (s:G) (hs:s∈A) (hn:s≠0)
    (ho:Fintype.card G%2=1) {u v:V} (q:Y.Walk u v) (x:G) :
    ∃z:G,∃p:ProductPath A O (rungColor s) (x,u) (z,v),
      productLength A O (rungColor s) p≤pairedCost q.length := by
  let col:=rungColor s
  letI:=productQuiver A O col
  suffices H : ∀n:Nat,∀{u v:V}(q:Y.Walk u v),q.length=n→∀x:G,
      ∃z:G,∃p:ProductPath A O col (x,u) (z,v), productLength A O col p≤pairedCost n by
    exact H q.length q rfl x
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v q hn x
    cases q with
    | nil => subst n;exact ⟨x,Quiver.Path.nil,by simp [productLength,pairedCost]⟩
    | @cons u w v h q =>
      cases q with
      | nil =>
        have H:=odd_order_of_generator s ‹s≠0› ho
        obtain ⟨z,p,hp⟩:=product_vertical_step A O col Y hO s hs ‹s≠0› (rung_color_reaches s H.1 H.2) x h
        refine ⟨z,p,?_⟩
        simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil] at hn
        rw [←hn]
        simpa [pairedCost] using hp
      | @cons w w' v h' q =>
        obtain ⟨z,p,hp⟩:=paired_vertical_step A O Y hO s hs ‹s≠0› ho x h h'
        have hlt:q.length<n:=by simp only [SimpleGraph.Walk.length_cons] at hn;omega
        obtain ⟨z',p',hp'⟩:=ih q.length hlt q rfl z
        refine ⟨z',p.comp p',?_⟩
        unfold productLength at hp hp' ⊢
        rw [Quiver.Path.length_comp]
        simp only [pairedCost] at hp' ⊢
        simp only [SimpleGraph.Walk.length_cons] at hn
        omega

theorem pairedCost_mono {i j:Nat} (h:i≤j) : pairedCost i≤pairedCost j := by
  unfold pairedCost
  omega

theorem cartesian_paired [Fintype V] (A:Finset G) (X:SimpleGraph G) (hX:IsOrientation X (Arrow A))
    (Y:SimpleGraph V) (s:G) (hs:s∈A) (hn:s≠0) (ho:Fintype.card G%2=1)
    (dH dY:Nat) (hH:∀x y:G,∃l≤dH,Walk A x y l) (hY:∀v w:V,∃q:Y.Walk v w,q.length≤dY) :
    ∃O:V→V→Prop,∃col:G→Bool,IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,productLength A O col p≤dH+pairedCost dY := by
  let O:V→V→Prop:=fun u v=>Y.Adj u v ∧ Fintype.equivFin V u < Fintype.equivFin V v
  let col:=rungColor s
  letI:=productQuiver A O col
  have hO:=finite_order_orientation Y
  refine ⟨O,col,product_orientation A X hX Y O hO col,?_⟩
  rintro ⟨x,v⟩ ⟨y,w⟩
  obtain ⟨q,hq⟩:=hY v w
  obtain ⟨z,p,hp⟩:=paired_vertical_walk A O Y hO s hs hn ho q x
  obtain ⟨l,hl,hw⟩:=hH z y
  obtain ⟨p',hp'⟩:=product_horizontal A O col w hw
  refine ⟨p.comp p',?_⟩
  have H:=pairedCost_mono hq
  unfold productLength at hp hp' ⊢
  rw [Quiver.Path.length_comp]
  omega

#print axioms paired_vertical_step
#print axioms paired_vertical_walk
#print axioms pairedCost_mono
#print axioms cartesian_paired
end AbelianCayleyBound