import NativeRadiusRoute
open Finset
namespace AbelianCayleyBound
variable {G V:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype V]

-- No BFS tree theorem needed: use shortest walks to/from an actual center, then select
-- whichever of the previously checked tree-cardinality and direct radius constructions is better.
theorem cartesian_native_radius (A:Finset G) (X:SimpleGraph G) (hX:IsOrientation X (Arrow A))
    (Y:SimpleGraph V) (hY:Y.Connected)
    (s:G) (hs:s∈A) (hn:s≠0) (ho:Fintype.card G%2=1)
    (dH:Nat) (hH:∀x y:G,∃l≤dH,Walk A x y l) :
    ∃O:V→V→Prop,∃col:G→Bool,
      IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,
        productLength A O col p≤dH+min (Fintype.card V-1) (2*Y.radius.toNat)+3 := by
  by_cases h:(Fintype.card V-1)≤2*Y.radius.toNat
  · rw [min_eq_left h]
    exact cartesian_connected_factor A X hX Y hY s hs hn ho dH hH
  · rw [min_eq_right (by omega)]
    obtain ⟨o,hr⟩:=native_radius_attained Y hY
    let O:=RootArrow Y Y o
    exact ⟨O,rungColor s,product_orientation A X hX Y O (root_orientation Y Y o) _,
      two_block_product_paths A O s hs hn ho Y dH _ hH (radius_root_routes Y hY o _ hr)⟩

-- Exact numerical criterion for the original strict graph diameter bound;
-- f is an independently witnessed minimum degree of Y, not assumed regular.
open Classical in
theorem odd_cartesian_radius_criterion (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) (hh:5≤Fintype.card G)
    (ho:Fintype.card G%2=1) (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hf:∃v:V,Y.degree v=f) (hmin:∀v:V,f≤Y.degree v)
    (hnum:(min (Fintype.card V-1) (2*Y.radius.toNat)+6)*(D.card+1+f)≤3*Fintype.card V*(D.card+1)) :
    (∃z:G×V,((originalGraph D hz hs) □ Y).degree z=D.card+f) ∧
    (∀z:G×V,D.card+f≤((originalGraph D hz hs) □ Y).degree z) ∧
    ∃A:Finset G,∃O:V→V→Prop,∃col:G→Bool,
      IsOrientation ((originalGraph D hz hs) □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,
        productLength A O col p*(D.card+f+1)<3*Fintype.card (G×V) := by
  obtain ⟨v,hv⟩:=hf
  refine ⟨⟨(0,v),?_⟩,?_,?_⟩
  · rw [SimpleGraph.degree_boxProd,original_degree,hv]
  · intro z
    rw [SimpleGraph.degree_boxProd,original_degree]
    exact Nat.add_le_add_left (hmin z.2) _
  obtain ⟨A,s,hsa,hn,he,hev,hX,hH⟩:=horizontal_odd_data D hz hs hg hh ho
  let h:=Fintype.card G
  let e:=D.card
  let t:=steps h (e+1)
  have hdeg:e+1≤h:=by
    change D.card+1≤Fintype.card G
    rw [←card_insert_of_notMem hz]
    exact card_le_univ _
  have ht:t*(e+1)<3*h:=strict_steps _ _ _ (by omega) (by omega) le_rfl
  have H:=tree_numeric h (e+1) f (Fintype.card V)
    (min (Fintype.card V-1) (2*Y.radius.toNat)) t (by omega) hdeg ht hnum
  obtain ⟨O,col,hor,hp⟩:=cartesian_native_radius A (originalGraph D hz hs) hX Y hY s hsa hn ho t hH
  refine ⟨A,O,col,hor,?_⟩
  intro x y
  obtain ⟨p,hp⟩:=hp x y
  refine ⟨p,?_⟩
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ hp).trans_lt (by simpa [e,h,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc] using H)

#print axioms cartesian_native_radius
#print axioms odd_cartesian_radius_criterion
end AbelianCayleyBound