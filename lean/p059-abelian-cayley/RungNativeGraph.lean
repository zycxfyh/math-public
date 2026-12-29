import RungProduct
import Mathlib.Combinatorics.SimpleGraph.Finite
open scoped Pointwise
open Finset
namespace AbelianCayleyBound
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def rungGraph (A:Finset G) (hS:A∩(-A)={0}) : SimpleGraph (G×Bool) where
  Adj := RungAdj A
  symm := by
    constructor
    intro x y hxy
    have H:=rung_orientation A hS (fun _=>false) x y
    have Hr:=rung_orientation A hS (fun _=>false) y x
    exact Hr.1.mpr (Or.symm (H.1.mp hxy))
  loopless := by
    constructor
    intro x hx
    rcases hx with h|h
    · exact h.2.2 rfl
    · exact h.2 rfl

instance (A:Finset G) (hS:A∩(-A)={0}) : DecidableRel (rungGraph A hS).Adj :=
  fun x y => inferInstanceAs (Decidable ((x.2=y.2 ∧ (y.1-x.1∈A∪(-A) ∧ y.1≠x.1)) ∨
    (x.1=y.1 ∧ x.2≠y.2)))

def layerEmbedding (b:Bool) : G ↪ G×Bool :=
  ⟨fun y=>(y,b),fun _ _ h=>congrArg Prod.fst h⟩

open Classical in
theorem rung_graph_degree (A:Finset G) (h0:0∈A) (hS:A∩(-A)={0}) (x:G×Bool) :
    (rungGraph A hS).degree x=(A∪(-A)).card := by
  let N:=univ.filter (Adj A x.1)
  let L:=N.map (layerEmbedding x.2)
  let R:Finset (G×Bool):={(x.1,!x.2)}
  have hd:Disjoint L R:=by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨w,hw,rfl⟩:=mem_map.mp hy
    have H:layerEmbedding x.2 w=(x.1,!x.2):=mem_singleton.mp hz
    have H2:x.2= !x.2:=congrArg Prod.snd H
    cases hx:x.2 <;> simp [hx] at H2
  have H:(rungGraph A hS).neighborFinset x=L∪R:=by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    change RungAdj A x y↔_
    constructor
    · rintro (⟨hb,ha⟩|⟨hx,hn⟩)
      · apply mem_union.mpr
        left
        exact mem_map.mpr ⟨y.1,mem_filter.mpr ⟨mem_univ _,ha⟩,Prod.ext rfl hb⟩
      · apply mem_union.mpr
        right
        apply mem_singleton.mpr
        apply Prod.ext (show y.1=(x.1,!x.2).1 from hx.symm)
        change y.2= !x.2
        cases hx':x.2 <;> cases hy':y.2 <;> simp_all
    · intro hy
      rcases mem_union.mp hy with hy|hy
      · obtain ⟨w,hw,rfl⟩:=mem_map.mp hy
        exact Or.inl ⟨rfl,(mem_filter.mp hw).2⟩
      · have E:=mem_singleton.mp hy
        subst y
        right
        exact ⟨rfl,by change x.2 ≠ !x.2; cases x.2 <;> decide⟩
  unfold SimpleGraph.degree
  rw [H,card_union_of_disjoint hd]
  change (N.map (layerEmbedding x.2)).card+1=_
  rw [card_map]
  exact neighbors_card A h0 x.1

theorem odd_order_of_generator (s:G) (hn:s≠0)
    (hodd:Fintype.card G%2=1) :
    3≤addOrderOf s ∧ addOrderOf s%2=1 := by
  have hdiv:addOrderOf s∣Fintype.card G:=addOrderOf_dvd_card
  obtain ⟨k,hk⟩:=hdiv
  have hp:0<addOrderOf s:=addOrderOf_pos s
  have hne:addOrderOf s≠1:=fun H=>hn (AddMonoid.addOrderOf_eq_one_iff.mp H)
  have ho:addOrderOf s%2=1:=by
    by_contra hn2
    have H:addOrderOf s%2=0:=by omega
    rw [hk,Nat.mul_mod,H] at hodd
    simp at hodd
  exact ⟨by omega,ho⟩

theorem rung_graph_original_bound (A:Finset G) (h0:0∈A)
    (hS:A∩(-A)={0}) (hgen:AddSubgroup.closure (↑A:Set G)=⊤)
    (s:G) (hs:s∈A) (hn:s≠0)
    (hh:5≤Fintype.card G) (hodd:Fintype.card G%2=1) :
    ∃ color:G→Bool,
      (∀ x y, ((rungGraph A hS).Adj x y↔RungArrow A color x y∨RungArrow A color y x) ∧
        ¬(RungArrow A color x y∧RungArrow A color y x)) ∧
      ∀ x y,∃ l,RWalk A color x y l ∧
        l*((rungGraph A hS).degree x+1)≤3*Fintype.card (G×Bool) := by
  let e:=(A∪(-A)).card-1
  have hc:=card_union_add_card_inter A (-A)
  rw [hS,card_singleton,card_neg] at hc
  have ha2:2≤A.card:=by
    apply one_lt_card_iff.mpr
    exact ⟨0,s,h0,hs,Ne.symm hn⟩
  have he:(A∪(-A)).card=e+1:=by dsimp [e];omega
  have he2:2≤e:=by omega
  have hev:e%2=0:=by omega
  have hord:=odd_order_of_generator s hn hodd
  obtain ⟨color,hcolor,hpath⟩:=rung_product_bound A h0 hS hgen s hs hn hord.1 hord.2 e he he2 hev hh hodd
  refine ⟨color,hcolor,?_⟩
  intro x y
  obtain ⟨l,hw,hl⟩:=hpath x y
  refine ⟨l,hw,?_⟩
  rw [rung_graph_degree A h0 hS,he,Fintype.card_prod,Fintype.card_bool]
  convert hl using 1 <;> ring

#print axioms rung_graph_degree
#print axioms odd_order_of_generator
#print axioms rung_graph_original_bound
end AbelianCayleyBound
