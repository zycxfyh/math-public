import SmallFactorArithmetic
open Finset
open scoped Pointwise
namespace AbelianCayleyBound
variable {G V:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype V]

open Classical in
theorem complete_degree_dist (Y:SimpleGraph V) (f:Nat)
    (hmin:∀x:V,f≤Y.degree x) (hfm:f+1=Fintype.card V) (u v:V) :
    Y.dist u v≤1 := by
  by_cases h:u=v
  · simp [h]
  · have hn:Y.neighborFinset u ⊆ univ.erase u:=by
      intro w hw
      have H:Y.Adj u w:=by simpa only [SimpleGraph.mem_neighborFinset] using hw
      exact mem_erase.mpr ⟨(Y.ne_of_adj H).symm,mem_univ _⟩
    have HC:(univ.erase u:Finset V).card≤(Y.neighborFinset u).card:=by
      rw [card_erase_of_mem (mem_univ _),card_univ,SimpleGraph.card_neighborFinset_eq_degree]
      have H:=hmin u
      omega
    have E:=eq_of_subset_of_card_le hn HC
    have hv:v∈Y.neighborFinset u:=by rw [E];exact mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩
    have H:Y.Adj u v:=by simpa only [SimpleGraph.mem_neighborFinset] using hv
    exact (SimpleGraph.dist_eq_one_iff_adj.mpr H).le

open Classical in
theorem small_factor_dist (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hmin:∀v:V,f≤Y.degree v) (hfm:f+1≤Fintype.card V) (u v:V) :
    Y.dist u v ≤ improvedFactorD (Fintype.card V) f := by
  let m:=Fintype.card V
  let q:=m/(f+1)
  have hq:1≤q:=(Nat.le_div_iff_mul_le (by omega:0<f+1)).mpr (by simpa using hfm)
  by_cases hc:f+1=m
  · simpa [improvedFactorD,m,hc] using complete_degree_dist Y f hmin hc u v
  · by_cases hq1:q=1
    · have H:=degree_diameter_bound Y hY f hmin u v
      simpa [improvedFactorD,m,hc,q,hq1] using H
    · have H:=degree_diameter_improved Y hY f hmin (show 2≤q by omega) u v
      simpa [improvedFactorD,m,hc,q,hq1] using H

-- Choose from the three fully constructive path routes with improved d and paired traversal.
theorem cartesian_small_adjustment (A:Finset G) (X:SimpleGraph G) (hX:IsOrientation X (Arrow A))
    (Y:SimpleGraph V) (hY:Y.Connected) (s:G) (hs:s∈A) (hn:s≠0)
    (ho:Fintype.card G%2=1) (dH d:Nat) (hH:∀x y:G,∃l≤dH,Walk A x y l)
    (hB:∀v w:V,Y.dist v w≤d) :
    ∃O:V→V→Prop,∃col:G→Bool,IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,
        productLength A O col p≤dH+min (pairedCost d) (min (Fintype.card V+2) (2*d+3)) := by
  let m:=Fintype.card V
  have hm:0<m:=Fintype.card_pos_iff.mpr hY.nonempty
  have hd:∀v w:V,∃p:Y.Walk v w,p.length≤d:=by
    intro v w
    obtain ⟨p,hp⟩:=hY.exists_walk_length_eq_dist v w
    exact ⟨p,hp.le.trans (hB v w)⟩
  by_cases h1:pairedCost d≤min (m+2) (2*d+3)
  · rw [min_eq_left h1]
    exact cartesian_paired A X hX Y s hs hn ho dH d hH hd
  · rw [min_eq_right (by omega:min (m+2) (2*d+3)≤pairedCost d)]
    by_cases h2:m+2≤2*d+3
    · rw [min_eq_left h2]
      obtain ⟨O,col,hor,hp⟩:=cartesian_connected_factor A X hX Y hY s hs hn ho dH hH
      refine ⟨O,col,hor,?_⟩
      intro x y
      obtain ⟨p,hp⟩:=hp x y
      exact ⟨p,by omega⟩
    · rw [min_eq_right (by omega:2*d+3≤m+2)]
      obtain ⟨o⟩:=hY.nonempty
      let O:=RootArrow Y Y o
      refine ⟨O,rungColor s,product_orientation A X hX Y O (root_orientation Y Y o) _,?_⟩
      intro x y
      obtain ⟨p,hp⟩:=two_block_product_paths A O s hs hn ho Y dH (2*d) hH
        (radius_root_routes Y hY o d (hB o)) x y
      exact ⟨p,by omega⟩

open Classical in
theorem cartesian_small_regular_adjustment (A:Finset G) (X:SimpleGraph G) (hX:IsOrientation X (Arrow A))
    (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat) (hmin:∀v:V,f≤Y.degree v)
    (s:G) (hs:s∈A) (hn:s≠0) (ho:Fintype.card G%2=1)
    (dH:Nat) (hH:∀x y:G,∃l≤dH,Walk A x y l) :
    ∃O:V→V→Prop,∃col:G→Bool,IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,
        productLength A O col p≤dH+smallRegularCost (Fintype.card V) f := by
  unfold smallRegularCost
  split
  · rename_i hcomp
    have hB:∀v w:V,∃p:Y.Walk v w,p.length≤1:=by
      intro v w
      obtain ⟨p,hp⟩:=hY.exists_walk_length_eq_dist v w
      exact ⟨p,hp.le.trans (complete_degree_dist Y f hmin hcomp v w)⟩
    exact cartesian_general A X hX Y s hs hn ho dH 1 hH hB
  · exact cartesian_packing_adjustment A X hX Y hY f hmin s hs hn ho dH hH

open Classical in
theorem odd_cartesian_small_factor (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) (hh:3≤Fintype.card G)
    (ho:Fintype.card G%2=1) (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hf:∃v:V,Y.degree v=f) (hmin:∀v:V,f≤Y.degree v)
    (hm:(5≤Fintype.card G ∧ 3≤Fintype.card V ∧ Fintype.card V<8) ∨
        (Fintype.card G=3 ∧ 4≤Fintype.card V ∧ Fintype.card V<19)) :
    (∃z:G×V,((originalGraph D hz hs) □ Y).degree z=D.card+f) ∧
    (∀z:G×V,D.card+f≤((originalGraph D hz hs) □ Y).degree z) ∧
    ∃A:Finset G,∃O:V→V→Prop,∃col:G→Bool,
      IsOrientation ((originalGraph D hz hs) □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,
        productLength A O col p*(D.card+f+1)≤3*Fintype.card (G×V) ∧
        (5≤Fintype.card G→productLength A O col p*(D.card+f+1)<3*Fintype.card (G×V)) := by
  obtain ⟨v,hv⟩:=hf
  refine ⟨⟨(0,v),?_⟩,?_,?_⟩
  · rw [SimpleGraph.degree_boxProd,original_degree,hv]
  · intro z
    rw [SimpleGraph.degree_boxProd,original_degree]
    exact Nat.add_le_add_left (hmin z.2) _
  obtain ⟨A,s,hsa,hn,he,hev,hX,hH⟩:=horizontal_odd_data_three D hz hs hg hh ho
  let h:=Fintype.card G
  let m:=Fintype.card V
  let e:=D.card
  let t:=steps h (e+1)
  letI : Nontrivial V:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hf1:1≤f:=by rw [←hv];exact hY.preconnected.degree_pos_of_nontrivial v
  have hfm:f<m:=by
    have H:=Y.degree_lt_card_verts v
    rw [hv] at H
    exact H
  have hdeg:e+1≤h:=by
    change D.card+1≤Fintype.card G
    rw [←card_insert_of_notMem hz]
    exact card_le_univ _
  have ht:t*(e+1)<3*h:=strict_steps _ _ _ (by omega) (by omega) le_rfl
  rcases hm with ⟨hh5,hm3,hm8⟩|⟨hh3,hm4,hm19⟩
  · have H:=small_regular_numeric h (e+1) f m t hh5 (by omega) (by omega) ho hdeg hm3 hm8 hf1 hfm ht
    obtain ⟨O,col,hor,hp⟩:=cartesian_small_regular_adjustment A (originalGraph D hz hs) hX Y hY f hmin s hsa hn ho t hH
    refine ⟨A,O,col,hor,?_⟩
    intro x y
    obtain ⟨p,hp⟩:=hp x y
    have H':productLength A O col p*(D.card+f+1)<3*Fintype.card (G×V):=by
      rw [Fintype.card_prod]
      exact (Nat.mul_le_mul_right _ hp).trans_lt (by simpa [e,h,m,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc] using H)
    exact ⟨p,H'.le,fun _=>H'⟩
  · have he2:e=2:=by omega
    have ht2:t≤2:=by change t*(e+1)<3*h at ht; have hh3':h=3:=hh3; rw [he2,hh3'] at ht; omega
    let d:=improvedFactorD m f
    have hB:∀v w:V,Y.dist v w≤d:=small_factor_dist Y hY f hmin (by omega)
    obtain ⟨O,col,hor,hp⟩:=cartesian_small_adjustment A (originalGraph D hz hs) hX Y hY s hsa hn ho t d hH hB
    have H:=triangle_small_scalar (⟨m,hm19⟩:Fin 19) (⟨f,by omega⟩:Fin 19) hm4 hf1 hfm
    refine ⟨A,O,col,hor,?_⟩
    intro x y
    obtain ⟨p,hp⟩:=hp x y
    have hp':productLength A O col p≤2+smallFactorCost m f:=by
      change productLength A O col p≤t+smallFactorCost m f at hp
      omega
    refine ⟨p,?_,by omega⟩
    rw [Fintype.card_prod]
    have H1:=Nat.mul_le_mul_right (3+f) hp'
    change (2+smallFactorCost m f)*(3+f)≤9*m at H
    have HE:D.card+f+1=3+f:=by omega
    rw [HE,hh3]
    omega

#print axioms complete_degree_dist
#print axioms small_factor_dist
#print axioms cartesian_small_adjustment
#print axioms cartesian_small_regular_adjustment
#print axioms odd_cartesian_small_factor
end AbelianCayleyBound