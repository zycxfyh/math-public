import CubeArithmetic
import CubeGraph
open Finset
open scoped Pointwise
namespace AbelianCayleyBound
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

-- Reuse the verified finite splitting; expose the parameter facts for all vertical factors.
theorem horizontal_odd_data (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) (hh:5≤Fintype.card G)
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
  let E:=Fintype.equivFin G
  let A:=splitting D E
  have h0:0∈A:=mem_insert_self _ _
  have hI:A∩(-A)={0}:=splitting_inter D E
  have hU:A∪(-A)=insert 0 D:=splitting_union D E hs hi
  have hgen:AddSubgroup.closure (↑A:Set G)=⊤:=splitting_generates D E hs hi hg
  have hsv:∃s∈A,s≠0:=by
    by_contra! hn
    have H:AddSubgroup.closure (↑A:Set G)≤(⊥:AddSubgroup G):=
      (AddSubgroup.closure_le _).mpr (by intro x hx; exact AddSubgroup.mem_bot.mpr (hn x hx))
    rw [hgen] at H
    have hzero:∀x:G,x=0:=fun x=>AddSubgroup.mem_bot.mp (H (AddSubgroup.mem_top x))
    have hc:Fintype.card G≤1:=Fintype.card_le_one_iff.mpr (fun x y=>(hzero x).trans (hzero y).symm)
    omega
  obtain ⟨s,hsa,hn⟩:=hsv
  have h2:2≤A.card:=one_lt_card_iff.mpr ⟨0,s,h0,hsa,Ne.symm hn⟩
  have hcard:(A∪(-A)).card=D.card+1:=by rw [hU,card_insert_of_notMem hz]
  have hc:=card_union_add_card_inter A (-A)
  rw [hI,card_singleton,card_neg,hcard] at hc
  have H:=cayley_orientation_strict A h0 hI hgen
  refine ⟨A,s,hsa,hn,by omega,by omega,?_,?_⟩
  · intro x y
    have hA:Adj A x y↔y-x∈D:=by
      unfold Adj
      rw [hU,mem_insert]
      constructor
      · rintro ⟨h,hn⟩
        exact h.resolve_left (fun H=>hn (sub_eq_zero.mp H))
      · intro h
        refine ⟨Or.inr h,?_⟩
        intro he
        exact hz (by simpa [he] using h)
    exact ⟨hA.symm.trans (H.1 x y).1,(H.1 x y).2⟩
  · simpa only [hcard] using H.2

open Classical in
theorem cartesian_odd_cube (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) (hh:5≤Fintype.card G)
    (ho:Fintype.card G%2=1) (k:Nat) (hk:2≤k) :
    ∃ A:Finset G,∃ O:Cube k→Cube k→Prop,∃col:G→Bool,
      IsOrientation ((originalGraph D hz hs) □ (cubeGraph k)) (ProductArrow A O col) ∧
      ∀x y:G×Cube k,∃p:ProductPath A O col x y,
        productLength A O col p*(((originalGraph D hz hs) □ (cubeGraph k)).degree x+1)<3*Fintype.card (G×Cube k) := by
  obtain ⟨A,s,hsa,hn,he,hev,hX,hH⟩:=horizontal_odd_data D hz hs hg hh ho
  let h:=Fintype.card G
  let e:=D.card
  let t:=steps h (e+1)
  have hdeg:e+1≤h:=by
    change D.card+1≤Fintype.card G
    rw [←card_insert_of_notMem hz]
    exact card_le_univ _
  have ht:t*(e+1)<3*h:=strict_steps _ _ _ (by omega) (by omega) le_rfl
  have H:=cube_bound h e t k hh he hev ho hdeg ht hk
  obtain ⟨O,col,hor,hp⟩:=cartesian_general A (originalGraph D hz hs) hX (cubeGraph k) s hsa hn ho t k hH (cube_short_walk k)
  refine ⟨A,O,col,hor,?_⟩
  intro x y
  obtain ⟨p,hp⟩:=hp x y
  refine ⟨p,?_⟩
  rw [SimpleGraph.degree_boxProd,original_degree,cube_degree,Fintype.card_prod,cube_card]
  exact (Nat.mul_le_mul_right _ hp).trans_lt H

#print axioms horizontal_odd_data
#print axioms cartesian_odd_cube
end AbelianCayleyBound