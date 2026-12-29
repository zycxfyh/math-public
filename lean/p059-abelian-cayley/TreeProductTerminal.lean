import RootedTree
import CubeTerminal
open Finset
namespace AbelianCayleyBound
variable {G V:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype V]

theorem cartesian_tree_witness (A:Finset G) (X:SimpleGraph G)
    (hX:IsOrientation X (Arrow A)) (Y:SimpleGraph V)
    (s:G) (hs:s∈A) (hn:s≠0) (ho:Fintype.card G%2=1)
    (T:SimpleGraph V) (hTY:T≤Y) (hT:T.IsTree) (o:V)
    (dH dT:Nat) (hH:∀x y:G,∃l≤dH,Walk A x y l)
    (hB:∀v w:V,T.dist v w≤dT) :
    ∃ O:V→V→Prop,∃col:G→Bool,
      IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,productLength A O col p≤dH+dT+3 := by
  let O:=RootArrow Y T o
  exact ⟨O,rungColor s,product_orientation A X hX Y O (root_orientation Y T o) _,
    two_block_product_paths A O s hs hn ho T dH dT hH (rooted_tree_routes hTY hT o dT hB)⟩

-- Native existing spanning-tree existence; arbitrary connected Y, no BFS construction.
theorem cartesian_connected_factor (A:Finset G) (X:SimpleGraph G)
    (hX:IsOrientation X (Arrow A)) (Y:SimpleGraph V) (hY:Y.Connected)
    (s:G) (hs:s∈A) (hn:s≠0) (ho:Fintype.card G%2=1)
    (dH:Nat) (hH:∀x y:G,∃l≤dH,Walk A x y l) :
    ∃ O:V→V→Prop,∃col:G→Bool,
      IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,
        productLength A O col p≤dH+(Fintype.card V-1)+3 := by
  obtain ⟨T,hTY,hT⟩:=hY.exists_isTree_le
  obtain ⟨o⟩:=hY.nonempty
  exact cartesian_tree_witness A X hX Y s hs hn ho T hTY hT o dH _ hH (tree_dist_card hT)

-- If an actual provided spanning tree has root radius R then the stronger min bound holds.
theorem cartesian_tree_radius (A:Finset G) (X:SimpleGraph G)
    (hX:IsOrientation X (Arrow A)) (Y:SimpleGraph V)
    (s:G) (hs:s∈A) (hn:s≠0) (ho:Fintype.card G%2=1)
    (T:SimpleGraph V) (hTY:T≤Y) (hT:T.IsTree) (o:V) (R:Nat)
    (hR:∀v:V,T.dist o v≤R)
    (dH:Nat) (hH:∀x y:G,∃l≤dH,Walk A x y l) :
    ∃ O:V→V→Prop,∃col:G→Bool,
      IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,
        productLength A O col p≤dH+min (Fintype.card V-1) (2*R)+3 := by
  exact cartesian_tree_witness A X hX Y s hs hn ho T hTY hT o dH _ hH (tree_dist_root_bound hT o R hR)

-- Integer sufficient condition. No divisions, no external diameter estimate.
theorem tree_numeric (h x f m B D:Nat) (hx:0<x) (hh:x≤h)
    (hD:D*x<3*h) (hnum:(B+6)*(x+f)≤3*m*x) :
    (D+B+3)*(x+f)<3*h*m := by
  have H1:=Nat.mul_lt_mul_of_pos_right hD (show 0<x+f by omega)
  have H2:=Nat.mul_le_mul_left h hnum
  have H3:=Nat.mul_le_mul_right ((B+3)*(x+f)) hh
  have H4:(D+B+3)*(x+f)*x<3*h*m*x:=by nlinarith
  exact Nat.lt_of_mul_lt_mul_right H4

theorem leaf_factor_numeric (x m:Nat) (hx:3≤x) (hm:4≤m) :
    ((m-1)+6)*(x+1)≤3*m*x := by
  have H:(m-1)+6=m+5:=by omega
  rw [H]
  obtain ⟨a,ha⟩:=Nat.exists_eq_add_of_le hm
  obtain ⟨b,hb⟩:=Nat.exists_eq_add_of_le hx
  rw [ha,hb]
  nlinarith [Nat.zero_le (a*b)]

-- Bind the original minimum degree to an actual attaining vertex and a universal lower bound.
open Classical in
theorem leaf_product_degree (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (Y:SimpleGraph V) (hY:Y.Connected) (hm:4≤Fintype.card V)
    (hleaf:∃v:V,Y.degree v=1) :
    (∃z:G×V,((originalGraph D hz hs) □ Y).degree z=D.card+1) ∧
    (∀z:G×V,D.card+1≤((originalGraph D hz hs) □ Y).degree z) := by
  letI : Nontrivial V:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v,hv⟩:=hleaf
  constructor
  · refine ⟨(0,v),?_⟩
    rw [SimpleGraph.degree_boxProd,original_degree,hv]
  · intro z
    rw [SimpleGraph.degree_boxProd,original_degree]
    have H:=hY.preconnected.degree_pos_of_nontrivial z.2
    omega
open Classical in
theorem odd_cartesian_leaf_factor (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) (hh:5≤Fintype.card G)
    (ho:Fintype.card G%2=1) (Y:SimpleGraph V) (hY:Y.Connected)
    (hm:4≤Fintype.card V)
    (hleaf:∃v:V,Y.degree v=1) :
    ∃ A:Finset G,∃O:V→V→Prop,∃col:G→Bool,
      IsOrientation ((originalGraph D hz hs) □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,
        productLength A O col p*(D.card+2)<3*Fintype.card (G×V) := by
  obtain ⟨A,s,hsa,hn,he,hev,hX,hH⟩:=horizontal_odd_data D hz hs hg hh ho
  let h:=Fintype.card G
  let e:=D.card
  let t:=steps h (e+1)
  have hdeg:e+1≤h:=by
    change D.card+1≤Fintype.card G
    rw [←card_insert_of_notMem hz]
    exact card_le_univ _
  have ht:t*(e+1)<3*h:=strict_steps _ _ _ (by omega) (by omega) le_rfl
  have H:=tree_numeric h (e+1) 1 (Fintype.card V) (Fintype.card V-1) t
    (by omega) hdeg ht (leaf_factor_numeric (e+1) _ (by omega) hm)
  obtain ⟨O,col,hor,hp⟩:=cartesian_connected_factor A (originalGraph D hz hs) hX Y hY s hsa hn ho t hH
  refine ⟨A,O,col,hor,?_⟩
  intro x y
  obtain ⟨p,hp⟩:=hp x y
  refine ⟨p,?_⟩
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ hp).trans_lt (by simpa [e,h,Nat.add_assoc,Nat.mul_assoc] using H)

#print axioms cartesian_tree_witness
#print axioms cartesian_connected_factor
#print axioms cartesian_tree_radius
#print axioms tree_numeric
#print axioms leaf_factor_numeric
#print axioms leaf_product_degree
#print axioms odd_cartesian_leaf_factor
end AbelianCayleyBound