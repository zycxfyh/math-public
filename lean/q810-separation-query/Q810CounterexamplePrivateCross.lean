import Q810CounterexampleSideData

namespace Q810.Counterexample
open Finset SimpleGraph

theorem sideWord_free {n : ℕ} (Y : CoverData n) (E : SideData Y)
    {x y : Fin n} (hxy:Y.G.Adj x y) (fixed : Finset (Label n))
    (h:∀ z∈fixed, blockOf z≠E.block ∨
      ∃ r:Fin n, z=E.label r ∧ r∉wordImage Y hxy) :
    (pathDomain (arcOf Y hxy)).image (sideWordMap Y E x)⊆
       Finset.univ \ fixed:=by
  intro z hz
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hzfixed
  rcases h z hzfixed with hb|⟨r,rfl,hr⟩
  · exact hb (sideWord_block Y E hxy hz)
  · exact sideWord_not_label Y E hxy hr hz

theorem left_right_ne {n : ℕ} (u v : Fin n) :
    leftLabel u≠rightLabel v:=by
  intro he
  have hh:=congrArg (@blockOf n) he
  simp at hh

theorem left_right_nonadj {n : ℕ} (Y : CoverData n) (u v : Fin n) :
    ¬(graphG Y).Adj (leftLabel u) (rightLabel v):=by
  intro hadj
  have hh:=graphG_left_cross Y hadj (block_left u) (by simp)
  have he:=congrArg (@blockOf n) hh.2
  simp at he

theorem private_cross_lower {n : ℕ} (Y : CoverData n) (u v : Fin n) :
    2*rootMean Y <
      normDistance (graphG Y) (Q810.edgeToggle (graphG Y) (leftLabel u) (rightLabel v)) := by
  classical
  obtain ⟨u',hu'⟩:=cover_has_neighbor Y u
  obtain ⟨v',hv'⟩:=cover_has_neighbor Y v
  let x:=leftLabel u
  let y:=rightLabel v
  let m:=midB n
  let a:=arcOf Y hu'
  let b:=arcOf Y hv'
  let E:=leftSide Y
  let D:=rightSide Y
  let f:=sideWordMap Y E u
  let g:=sideWordMap Y D v
  have hne:x≠y:=left_right_ne u v
  have hnon:¬(graphG Y).Adj x y:=left_right_nonadj Y u v
  have hA : ({m}:Finset (Label n))⊆Finset.univ \ ({x,y}∪∅):=by
    have hmx:m≠x:=by
      intro he
      have h:=congrArg (@blockOf n) he
      simp [m,x] at h
    have hmy:m≠y:=by
      intro he
      have h:=congrArg (@blockOf n) he
      simp [m,y] at h
    simp [hmx,hmy]
  have hF : (pathDomain a).image f⊆Finset.univ \ (({x,y}∪∅)∪(∅∪{m})):=by
    apply sideWord_free Y E hu'
    intro z hz
    simp only [Finset.union_empty,Finset.empty_union,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl)|rfl
    · exact Or.inr ⟨u,rfl,root_not_wordImage Y hu'⟩
    · left
      change blockOf (rightLabel v)≠0
      simp
    · left
      change blockOf (midB n)≠0
      simp
  have hG : (pathDomain b).image g⊆Finset.univ \ (({x,y}∪∅)∪(∅∪{m})):=by
    apply sideWord_free Y D hv'
    intro z hz
    simp only [Finset.union_empty,Finset.empty_union,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl)|rfl
    · left
      change blockOf (leftLabel u)≠3
      simp
    · exact Or.inr ⟨v,rfl,root_not_wordImage Y hv'⟩
    · left
      change blockOf (midB n)≠3
      simp
  have hd:Disjoint ((pathDomain a).image f) ((pathDomain b).image g):=
    sideWord_disjoint Y E D (by change (0:Fin 4)≠3;decide) hu' hv'
  have hb:∀ S:Finset (Label n), ({x,y}:Finset _)⊆S → (∅:Finset _)⊆S →
      Disjoint S {m} → goodVia a f S*goodVia b g S≤toggleWeight (graphG Y) x y S:=by
    intro S hs _ hm
    have hx:x∈S:=hs (by simp)
    have hy:y∈S:=hs (by simp)
    have hmb:m∉S:=by
      intro h
      exact (Finset.disjoint_left.mp hm h) (by simp)
    have hncomp:¬sameComp (graphG Y) S x y:=by
      intro h
      have hh:=left_isolated_on_absence Y S (Or.inr hmb) h
      simp [x,y] at hh
    have h1:=sideGoodVia_le_global Y E hu' S hx
    have h2:=sideGoodVia_le_global Y D hv' S hy
    unfold toggleWeight toggleBase
    rw [if_neg hnon,if_neg hncomp]
    exact mul_le_mul h1 h2 (sideGoodVia_nonneg Y D hv' S) (Nat.cast_nonneg _)
  have hlow:=conditional_two_cavity_lower (labelCount n) (graphG Y) hne
    ∅ {m} (by simp) hA (by simp) a b f g
    (sideWord_injective Y E hu') (sideWord_injective Y D hv') hF hG hd hb
  have hlow' : (625/2:ℚ)≤normDistance (graphG Y) (Q810.edgeToggle (graphG Y) x y):=by
    have he:(1/(2:ℚ)^((∅:Finset (Label n)).card+({m}:Finset (Label n)).card))*(25*25)=(625/2:ℚ):=by norm_num
    rw [he] at hlow
    exact hlow
  have hroot:2*rootMean Y≤102:=by
    calc
      _ ≤ 2*51 := mul_le_mul_of_nonneg_left (root_mean n Y).2 (by norm_num)
      _ = 102 := by norm_num
  exact (hroot.trans_lt (by norm_num : (102:ℚ)<625/2)).trans_le hlow'

#print axioms sideWord_free
#print axioms left_right_nonadj
#print axioms private_cross_lower
end Q810.Counterexample
