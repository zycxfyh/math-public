import RungNativeGraph
open scoped Pointwise
open Finset
namespace AbelianCayleyBound
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
theorem original_cartesian_k2 (D:Finset G) (hz:0∉D) (hs:∀x∈D,-x∈D)
    (hg:AddSubgroup.closure (↑D:Set G)=⊤) (hh:5≤Fintype.card G)
    (ho:Fintype.card G%2=1) :
    ∃ A:Finset G, ∃ color:G→Bool,
      (∀x y:G×Bool, (((x.2=y.2 ∧ y.1-x.1∈D) ∨ (x.1=y.1 ∧ x.2≠y.2)) ↔
          RungArrow A color x y∨RungArrow A color y x) ∧
        ¬(RungArrow A color x y∧RungArrow A color y x)) ∧
      ∀x y:G×Bool, ∃l,RWalk A color x y l ∧ l*(D.card+2)≤3*Fintype.card (G×Bool) := by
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
  have hs':∃s∈A,s≠0:=by
    by_contra! hn
    have H:AddSubgroup.closure (↑A:Set G)≤(⊥:AddSubgroup G):=
      (AddSubgroup.closure_le _).mpr (by intro x hx; exact AddSubgroup.mem_bot.mpr (hn x hx))
    rw [hgen] at H
    have hzero:∀x:G,x=0:=fun x=>AddSubgroup.mem_bot.mp (H (AddSubgroup.mem_top x))
    have hc:Fintype.card G≤1:=Fintype.card_le_one_iff.mpr (fun x y=>(hzero x).trans (hzero y).symm)
    omega
  obtain ⟨s,hsa,hn⟩:=hs'
  obtain ⟨color,hcolor,hpaths⟩:=rung_graph_original_bound A h0 hI hgen s hsa hn hh ho
  refine ⟨A,color,?_,?_⟩
  · intro x y
    have hA:Adj A x.1 y.1↔y.1-x.1∈D:=by
      unfold Adj
      rw [hU,mem_insert]
      constructor
      · rintro ⟨h,hn⟩
        exact h.resolve_left (fun H=>hn (sub_eq_zero.mp H))
      · intro h
        refine ⟨Or.inr h,?_⟩
        intro he
        exact hz (by simpa [he] using h)
    have hAdj:((x.2=y.2 ∧ y.1-x.1∈D) ∨ (x.1=y.1 ∧ x.2≠y.2)) ↔ (rungGraph A hI).Adj x y:=by
      change _ ↔ RungAdj A x y
      unfold RungAdj
      rw [hA]
    exact ⟨hAdj.trans (hcolor x y).1,(hcolor x y).2⟩
  · intro x y
    obtain ⟨l,hw,hl⟩:=hpaths x y
    rw [rung_graph_degree A h0 hI,hU,card_insert_of_notMem hz] at hl
    exact ⟨l,hw,by simpa [Nat.add_assoc] using hl⟩

example : (2+3)*(4+2)≤6*5 := rung_bound 5 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
example : ¬((3+3)*(4+2)≤6*5) := by decide
example : residueColor ((2:ZMod 3)+2)=true := by decide
#print axioms rung_bound
#print axioms orbitCoord_step
#print axioms residue_color_reaches
#print axioms rung_color_reaches
#print axioms rung_orientation
#print axioms rung_product_paths
#print axioms rung_product_bound
#print axioms rung_graph_degree
#print axioms odd_order_of_generator
#print axioms rung_graph_original_bound
#print axioms original_cartesian_k2
#check original_cartesian_k2
end AbelianCayleyBound