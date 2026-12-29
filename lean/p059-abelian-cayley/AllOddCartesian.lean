import TinyTriangleTransport
open Finset
namespace AbelianCayleyBound
variable {G V:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype V]

def OrientationBound {W:Type*} (X:SimpleGraph W) (scale budget:Nat) : Prop :=
  ∃R:W→W→Prop,IsOrientation X R ∧ ∀x y:W,∃p:RelPath R x y,relLength R p*scale≤budget

theorem bound_from_product_arrows (A:Finset G) (O:V→V→Prop) (col:G→Bool)
    (X:SimpleGraph (G×V)) (hX:IsOrientation X (ProductArrow A O col))
    (scale budget:Nat)
    (h:∀x y:G×V,∃p:ProductPath A O col x y,productLength A O col p*scale≤budget) :
    OrientationBound X scale budget := by
  exact ⟨ProductArrow A O col,hX,h⟩

open Classical in
theorem odd_cartesian_all_given_min (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) (hh:3≤Fintype.card G)
    (ho:Fintype.card G%2=1) (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hf:∃v:V,Y.degree v=f) (hmin:∀v:V,f≤Y.degree v) :
    OrientationBound ((originalGraph D hz hs) □ Y) (D.card+f+1) (3*Fintype.card (G×V)) := by
  let h:=Fintype.card G
  let m:=Fintype.card V
  let e:=D.card
  let t:=steps h (e+1)
  have hm:0<m:=Fintype.card_pos_iff.mpr hY.nonempty
  obtain ⟨v,hv⟩:=hf
  have hfm:f<m:=by
    have H:=Y.degree_lt_card_verts v
    rw [hv] at H
    exact H
  obtain ⟨A,s,hsa,hn,he,hev,hX,hH⟩:=horizontal_odd_data_three D hz hs hg hh ho
  have hdeg:e+1≤h:=by
    change D.card+1≤Fintype.card G
    rw [←card_insert_of_notMem hz]
    exact card_le_univ _
  have ht:t*(e+1)<3*h:=strict_steps _ _ _ (by omega) (by omega) le_rfl
  by_cases hm1:m=1
  · have hf0:f=0:=by omega
    have hsub:Subsingleton V:=Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hB:∀u v:V,∃p:Y.Walk u v,p.length≤0:=by
      intro u v
      have E:u=v:=hsub.elim _ _
      subst v
      exact ⟨.nil,by simp⟩
    obtain ⟨O,col,hor,hp⟩:=cartesian_general A (originalGraph D hz hs) hX Y s hsa hn ho t 0 hH hB
    refine bound_from_product_arrows A O col _ hor _ _ ?_
    intro x y
    obtain ⟨p,hp⟩:=hp x y
    refine ⟨p,?_⟩
    rw [Fintype.card_prod,hf0]
    have H:=Nat.mul_le_mul_right (e+1) (show productLength A O col p≤t by omega)
    change productLength A O col p*(D.card+0+1)≤3*(Fintype.card G*Fintype.card V)
    have H':productLength A O col p*(e+1)<3*h:=H.trans_lt ht
    change productLength A O col p*(e+1)≤3*(h*m)
    rw [hm1,Nat.mul_one]
    exact H'.le
  letI : Nontrivial V:=Fintype.one_lt_card_iff_nontrivial.mp (show 1<m by omega)
  have hf1:1≤f:=by rw [←hv];exact hY.preconnected.degree_pos_of_nontrivial v
  by_cases hm2:m=2
  · have hf':f=1:=by omega
    have hcomp:=complete_from_degree Y hY f hmin (by omega)
    have hB:∀u v:V,∃p:Y.Walk u v,p.length≤1:=by
      intro u v
      obtain ⟨p,hp⟩:=hY.exists_walk_length_eq_dist u v
      exact ⟨p,hp.le.trans (complete_degree_dist Y f hmin (by omega) u v)⟩
    by_cases hh5:5≤h
    · have H:=rung_bound h e t hh5 he hev ho hdeg ht
      obtain ⟨O,col,hor,hp⟩:=cartesian_general A (originalGraph D hz hs) hX Y s hsa hn ho t 1 hH hB
      refine bound_from_product_arrows A O col _ hor _ _ ?_
      intro x y
      obtain ⟨p,hp⟩:=hp x y
      refine ⟨p,?_⟩
      have H0:=Nat.mul_le_mul_right (e+2) (show productLength A O col p≤t+3 by omega)
      have H1:=H0.trans H
      rw [Fintype.card_prod,hf']
      simpa [e,h,m,hm2,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using H1
    · have hh3:h=3:=by omega
      have he2:e=2:=by omega
      obtain ⟨R,hor,hp⟩:=triangle_prism_transport D hz hs hh3 he2 Y hm2 hcomp
      refine ⟨R,hor,?_⟩
      intro x y
      obtain ⟨p,hp⟩:=hp x y
      refine ⟨p,?_⟩
      rw [Fintype.card_prod,hf']
      change relLength R p*(e+1+1)≤3*(h*m)
      rw [he2,hh3,hm2]
      omega
  by_cases hm3:m=3
  · by_cases hh5:5≤h
    · obtain ⟨_,_,A,O,col,hor,hp⟩:=odd_cartesian_small_factor D hz hs hg hh ho Y hY f ⟨v,hv⟩ hmin
        (Or.inl ⟨hh5,by omega,by omega⟩)
      exact bound_from_product_arrows A O col _ hor _ _ (fun x y=>by
        obtain ⟨p,hp,_⟩:=hp x y;exact ⟨p,hp⟩)
    have hh3:h=3:=by omega
    have he2:e=2:=by omega
    have ht2:t≤2:=by change t*(e+1)<3*h at ht;rw [he2,hh3] at ht;omega
    by_cases hf2:f=2
    · have hcomp:=complete_from_degree Y hY f hmin (by omega)
      have hB:∀u v:V,∃p:Y.Walk u v,p.length≤1:=by
        intro u v
        obtain ⟨p,hp⟩:=hY.exists_walk_length_eq_dist u v
        exact ⟨p,hp.le.trans (complete_degree_dist Y f hmin (by omega) u v)⟩
      obtain ⟨O,col,hor,hp⟩:=cartesian_general A (originalGraph D hz hs) hX Y s hsa hn ho t 1 hH hB
      refine bound_from_product_arrows A O col _ hor _ _ ?_
      intro x y
      obtain ⟨p,hp⟩:=hp x y
      refine ⟨p,?_⟩
      rw [Fintype.card_prod,hf2]
      change productLength A O col p*(e+2+1)≤3*(h*m)
      rw [he2,hh3,hm3]
      omega
    have hf':f=1:=by omega
    have hmissing:∃a b:V,a≠b ∧ ¬Y.Adj a b:=by
      by_contra! H
      have E:Y.neighborFinset v=univ.erase v:=by
        ext w
        rw [SimpleGraph.mem_neighborFinset,mem_erase]
        constructor
        · intro ha
          exact ⟨(Y.ne_of_adj ha).symm,mem_univ _⟩
        · intro hw
          exact H v w hw.1.symm
      have HC:=congrArg Finset.card E
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv,card_erase_of_mem (mem_univ _),card_univ] at HC
      omega
    obtain ⟨a,b,hab,hnab⟩:=hmissing
    obtain ⟨eV,hP⟩:=three_path_labels Y hY hm3 a b hab hnab
    obtain ⟨R,hor,hp⟩:=triangle_strip_transport D hz hs hh3 he2 Y eV hP
    refine ⟨R,hor,?_⟩
    intro x y
    obtain ⟨p,hp⟩:=hp x y
    refine ⟨p,?_⟩
    rw [Fintype.card_prod,hf']
    change relLength R p*(e+1+1)≤3*(h*m)
    rw [he2,hh3,hm3]
    omega
  by_cases Hbig:19≤m ∨ (5≤h ∧ 8≤m)
  · obtain ⟨_,_,A,O,col,hor,hp⟩:=odd_cartesian_large_factor D hz hs hg hh ho Y hY f ⟨v,hv⟩ hmin Hbig
    exact bound_from_product_arrows A O col _ hor _ _ (fun x y=>by
      obtain ⟨p,hp,_⟩:=hp x y;exact ⟨p,hp⟩)
  · have Hsmall:(5≤h∧3≤m∧m<8)∨(h=3∧4≤m∧m<19):=by omega
    obtain ⟨_,_,A,O,col,hor,hp⟩:=odd_cartesian_small_factor D hz hs hg hh ho Y hY f ⟨v,hv⟩ hmin Hsmall
    exact bound_from_product_arrows A O col _ hor _ _ (fun x y=>by
      obtain ⟨p,hp,_⟩:=hp x y;exact ⟨p,hp⟩)

-- Original graph-theoretic statement, with actual native minimum degree and no assumption
-- on the connected vertical graph besides finiteness/nonemptiness.
open Classical in
theorem odd_cartesian_all (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) (hh:3≤Fintype.card G)
    (ho:Fintype.card G%2=1) (Y:SimpleGraph V) (hY:Y.Connected) :
    OrientationBound ((originalGraph D hz hs) □ Y)
      (((originalGraph D hz hs) □ Y).minDegree+1) (3*Fintype.card (G×V)) := by
  letI : Nonempty V:=hY.nonempty
  letI : Nonempty (G×V):=⟨(0,Classical.choice hY.nonempty)⟩
  let f:=Y.minDegree
  obtain ⟨v,hv⟩:=Y.exists_minimal_degree_vertex
  have hmin:∀v:V,f≤Y.degree v:=fun v=>Y.minDegree_le_degree v
  let P:SimpleGraph (G×V):=(originalGraph D hz hs) □ Y
  have hlow:∀z:G×V,D.card+f≤P.degree z:=by
    intro z
    change D.card+f≤((originalGraph D hz hs) □ Y).degree z
    rw [SimpleGraph.degree_boxProd,original_degree]
    exact Nat.add_le_add_left (hmin z.2) _
  have hw:P.degree (0,v)=D.card+f:=by
    change ((originalGraph D hz hs) □ Y).degree (0,v)=D.card+f
    rw [SimpleGraph.degree_boxProd,original_degree]
    exact congrArg (fun n=>D.card+n) hv.symm
  have he:P.minDegree=D.card+f:=by
    apply le_antisymm
    · refine (P.minDegree_le_degree (0,v)).trans ?_
      convert hw.le using 2
    · apply P.le_minDegree_of_forall_le_degree
      intro z
      convert hlow z using 2
  change OrientationBound P (P.minDegree+1) _
  rw [he]
  exact odd_cartesian_all_given_min D hz hs hg hh ho Y hY f ⟨v,hv.symm⟩ hmin

#print axioms OrientationBound
#print axioms bound_from_product_arrows
#print axioms odd_cartesian_all_given_min
#print axioms odd_cartesian_all
#check odd_cartesian_all
end AbelianCayleyBound