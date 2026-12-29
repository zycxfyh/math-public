import NeighborhoodPacking
import LargeFactorArithmetic
open Finset
open scoped Pointwise
namespace AbelianCayleyBound
variable {G V:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] [Fintype V]

-- Minimal gate extension; actual original finite splitting and Kneser path theorem reused.
theorem horizontal_odd_data_three (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) (hh:3≤Fintype.card G)
    (ho:Fintype.card G%2=1) :
    ∃ A:Finset G,∃ s∈A,s≠0 ∧ 2≤D.card ∧ D.card%2=0 ∧
      IsOrientation (originalGraph D hz hs) (Arrow A) ∧
      ∀x y:G,∃l≤steps (Fintype.card G) (D.card+1),Walk A x y l := by
  have hi:∀x∈D,x≠-x:=by
    intro x hx h
    have xn:x≠0:=fun h=>hz (h ▸ hx)
    have H:=odd_order_of_generator x xn ho
    have h2:2•x=0:=by rw [two_nsmul]; nth_rw 2 [h]; simp
    have dv:addOrderOf x∣2:=(addOrderOf_dvd_iff_nsmul_eq_zero).mpr h2
    have :=Nat.le_of_dvd (by decide:0<2) dv
    omega
  have hd:∃x,x∈D:=by
    by_contra! hn
    have H:AddSubgroup.closure (↑D:Set G)≤(⊥:AddSubgroup G):=
      (AddSubgroup.closure_le _).mpr (by intro x hx;exact (hn x hx).elim)
    rw [hg] at H
    have hzero:∀x:G,x=0:=fun x=>AddSubgroup.mem_bot.mp (H (AddSubgroup.mem_top x))
    have hc:Fintype.card G≤1:=Fintype.card_le_one_iff.mpr (fun x y=>(hzero x).trans (hzero y).symm)
    omega
  obtain ⟨u,hu⟩:=hd
  have hn:u≠0:=fun e=>hz (e ▸ hu)
  have hcard:2≤D.card:=one_lt_card_iff.mpr ⟨u,-u,hu,hs u hu,hi u hu⟩
  let E:=Fintype.equivFin G
  have hU:=splitting_union D E hs hi
  have hI:=splitting_inter D E
  have hc:=card_union_add_card_inter (splitting D E) (-splitting D E)
  rw [hU,hI,card_singleton,card_neg,card_insert_of_notMem hz] at hc
  obtain ⟨A,hX,hH⟩:=no_involution_cayley D hz hs hi hg
  have H:=hX 0 u
  have hE:u-0∈D:=by simpa using hu
  rcases H.1.mp hE with h|h
  · refine ⟨A,u,by simpa using h.1,hn,hcard,by omega,?_,hH⟩
    exact hX
  · refine ⟨A,-u,by simpa using h.1,by simpa using hn,hcard,by omega,?_,hH⟩
    exact hX

-- The minimum of three verified path constructions. We choose an orientation once.
open Classical in
theorem cartesian_packing_adjustment (A:Finset G) (X:SimpleGraph G) (hX:IsOrientation X (Arrow A))
    (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat) (hmin:∀v:V,f≤Y.degree v)
    (s:G) (hs:s∈A) (hn:s≠0) (ho:Fintype.card G%2=1)
    (dH:Nat) (hH:∀x y:G,∃l≤dH,Walk A x y l) :
    ∃O:V→V→Prop,∃col:G→Bool,
      IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,
        productLength A O col p≤dH+factorAdjustment (Fintype.card V) (Fintype.card V/(f+1)) := by
  let m:=Fintype.card V
  let q:=m/(f+1)
  let d:=3*q-1
  have hm:0<m:=Fintype.card_pos_iff.mpr hY.nonempty
  have hd:∀v w:V,∃p:Y.Walk v w,p.length≤d:=degree_diameter_walk Y hY f hmin
  have hB:∀v w:V,Y.dist v w≤d:=degree_diameter_bound Y hY f hmin
  by_cases h1:3*d≤min (m+2) (2*d+3)
  · change ∃O:V→V→Prop,∃col:G→Bool,IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,productLength A O col p≤dH+min (3*d) (min (m+2) (2*d+3))
    rw [min_eq_left h1]
    exact cartesian_general A X hX Y s hs hn ho dH d hH hd
  · change ∃O:V→V→Prop,∃col:G→Bool,IsOrientation (X □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,productLength A O col p≤dH+min (3*d) (min (m+2) (2*d+3))
    rw [min_eq_right (by omega:min (m+2) (2*d+3)≤3*d)]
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
theorem odd_cartesian_large_factor (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) (hh:3≤Fintype.card G)
    (ho:Fintype.card G%2=1) (Y:SimpleGraph V) (hY:Y.Connected) (f:Nat)
    (hf:∃v:V,Y.degree v=f) (hmin:∀v:V,f≤Y.degree v)
    (hm:19≤Fintype.card V ∨ (5≤Fintype.card G ∧ 8≤Fintype.card V)) :
    (∃z:G×V,((originalGraph D hz hs) □ Y).degree z=D.card+f) ∧
    (∀z:G×V,D.card+f≤((originalGraph D hz hs) □ Y).degree z) ∧
    ∃A:Finset G,∃O:V→V→Prop,∃col:G→Bool,
      IsOrientation ((originalGraph D hz hs) □ Y) (ProductArrow A O col) ∧
      ∀x y:G×V,∃p:ProductPath A O col x y,
        productLength A O col p*(D.card+f+1)≤3*Fintype.card (G×V) ∧
        ((5≤Fintype.card G ∨ 25≤Fintype.card V)→
          productLength A O col p*(D.card+f+1)<3*Fintype.card (G×V)) := by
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
  let q:=m/(f+1)
  let C:=factorAdjustment m q
  let t:=steps h (e+1)
  letI : Nontrivial V:=Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hf1:1≤f:=by rw [←hv];exact hY.preconnected.degree_pos_of_nontrivial v
  have hfm:f+1≤m:=by
    have H:=Y.degree_lt_card_verts v
    rw [hv] at H
    omega
  have hq:1≤q:= (Nat.le_div_iff_mul_le (by omega:0<f+1)).mpr (by simpa using hfm)
  have hqm:q*(f+1)≤m:=Nat.div_mul_le_self _ _
  have hmq:m<(q+1)*(f+1):=by
    have H:=Nat.mod_add_div m (f+1)
    have H':=Nat.mod_lt m (by omega:0<f+1)
    dsimp [q];nlinarith
  have hdeg:e+1≤h:=by
    change D.card+1≤Fintype.card G
    rw [←card_insert_of_notMem hz]
    exact card_le_univ _
  have ht:t*(e+1)<3*h:=strict_steps _ _ _ (by omega) (by omega) le_rfl
  have HC:=factorAdjustment_bounds m q hq
  have H:=large_factor_numeric h (e+1) f m q C t hh (by omega) (by omega) ho hdeg hf1 hm
    hq hqm hfm hmq HC.1 HC.2.1 HC.2.2 ht
  obtain ⟨O,col,hor,hp⟩:=cartesian_packing_adjustment A (originalGraph D hz hs) hX Y hY f hmin s hsa hn ho t hH
  refine ⟨A,O,col,hor,?_⟩
  intro x y
  obtain ⟨p,hp⟩:=hp x y
  refine ⟨p,?_,?_⟩
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ hp).trans (by simpa [e,h,m,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc] using H.1)
  · intro hs'
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ hp).trans_lt (by simpa [e,h,m,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc] using H.2 hs')

#print axioms horizontal_odd_data_three
#print axioms cartesian_packing_adjustment
#print axioms odd_cartesian_large_factor
end AbelianCayleyBound