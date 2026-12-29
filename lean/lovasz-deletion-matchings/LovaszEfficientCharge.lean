import LovaszMateEdgeCount

namespace LovaszMin.MateEdgeCount
open Classical BasisCatalog BoundaryComponents
noncomputable section
variable {n m:Nat} {g:Graph n} {roots:I→Fin n} {ms:I→Fin n→Fin n}
    (P:SharedPairPath roots ms m) (hm:∀ i,Matching g (some (roots i)) (ms i))
local notation "Q" => complementMate P
include hm

def baseEdges (ms:I→Fin n→Fin n) := mateEdges (ms 1) ∪ mateEdges (ms 2)
def commonEdges (ms:I→Fin n→Fin n) := mateEdges (ms 1) ∩ mateEdges (ms 2)

/-- The two original matchings' common edges are exactly the
fixed-point-free complement pairs of the actual distinguished path. -/
theorem common_eq_complement : commonEdges ms=mateEdges Q := by
  ext ed
  obtain ⟨a,b⟩:=ed
  by_cases hab:a=b
  · subst b
    have noLoop (p:Fin n→Fin n) : s(a,a)∉mateEdges p := by
      intro he
      obtain ⟨v,hv,hEq⟩:=Finset.mem_image.mp he
      have hl: v<p v:=(Finset.mem_filter.mp hv).2
      rcases Sym2.eq_iff.mp hEq with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
        exact (lt_irrefl _) (h1 ▸ (h2 ▸ hl))
    exact ⟨fun h=>False.elim (noLoop _ (Finset.mem_inter.mp h).1),fun h=>False.elim (noLoop _ h)⟩
  · change s(a,b)∈commonEdges ms↔s(a,b)∈mateEdges Q
    rw [commonEdges,Finset.mem_inter,mateEdges_mem_iff (mate_involution (hm 1)) a b hab,
      mateEdges_mem_iff (mate_involution (hm 2)) a b hab,
      mateEdges_mem_iff (complementMate_spec P hm).1 a b hab]
    constructor
    · rintro ⟨ha,hb⟩
      have hout : a∉Set.range P.e:=fun he=>((P.diff _).mp he) (hb.trans ha.symm)
      simp [complementMate,hout,ha]
    · intro h
      have hout:a∉Set.range P.e:=by
        intro he
        have hf:=((complementMate_spec P hm).2 a).mpr he
        exact hab (hf.symm.trans h)
      have he:Q a=ms 1 a:=by simp [complementMate,hout]
      exact ⟨he.symm.trans h,(shared_outside_pair P hm hout).1.symm.trans (he.symm.trans h)⟩

theorem path_card : (pathSet P).card=2*m+1 := by
  unfold pathSet
  rw [Finset.card_image_of_injective _ P.e.injective,Finset.card_univ,Fintype.card_fin]

theorem outside_count :
    2*(commonEdges ms).card=((Finset.univ : Finset (Fin n))\pathSet P).card := by
  rw [common_eq_complement P hm,mateEdges,mateEdgesOn_card _ _ (complementMate_spec P hm).1
      (fun _ _=>Finset.mem_univ _)]
  congr 1
  ext v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
  change ¬(Q v=v)↔¬(v∈pathSet P)
  rw [not_congr ((complementMate_spec P hm).2 v)]
  have h : v∈pathSet P↔v∈Set.range P.e := by
    constructor
    · intro h; obtain ⟨x,_,he⟩:=Finset.mem_image.mp h; exact ⟨x,he⟩
    · rintro ⟨x,rfl⟩; exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  simp [h]

theorem base_card :
    (baseEdges ms).card=n-1-(commonEdges ms).card := by
  have h1:=matching_edges_card (hm 1)
  have h2:=matching_edges_card (hm 2)
  have h:=Finset.card_inter_add_card_union (mateEdges (ms 1)) (mateEdges (ms 2))
  change (commonEdges ms).card+(baseEdges ms).card=(mateEdges (ms 1)).card+(mateEdges (ms 2)).card at h
  omega

/-- Exact charging theorem: every nonbaseline unordered edge comes
from the retained selected components. Their original M edges count
half of the selected nondeleted vertices. The path contribution is
at most two plus a root-branch terminal, which cancels the root. -/
theorem efficient_extra_bound (r:Fin n) (M:Fin n→Fin n) (hM:Matching g (some r) M)
    (E:EfficientMatching P g r M) :
    (mateEdges E.N \ baseEdges ms).card≤(commonEdges ms).card+1 := by
  have hsub : mateEdges E.N \ baseEdges ms⊆mateEdgesOn E.chosen M := by
    intro ed he
    obtain ⟨hv,hn⟩:=Finset.mem_sdiff.mp he
    obtain ⟨v,hvL,rfl⟩:=Finset.mem_image.mp hv
    have hvlt:v<E.N v:=(Finset.mem_filter.mp hvL).2
    have hvr:v≠r := by
      intro hh
      subst v
      rw [(mate_fixed_iff E.good r).mpr rfl] at hvlt
      exact (lt_irrefl _) hvlt
    by_cases hc:v∈E.chosen
    · exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hc,by rwa [E.selected v hc] at hvlt⟩,
        by rw [E.selected v hc]⟩
    · exfalso
      rcases E.unchanged v hc hvr with h|h
      · have hh:s(v,E.N v)∈mateEdges (ms 1):=(mateEdges_mem_iff (mate_involution (hm 1)) _ _ (ne_of_lt hvlt)).mpr h.symm
        exact hn (Finset.mem_union.mpr (Or.inl hh))
      · have hh:s(v,E.N v)∈mateEdges (ms 2):=(mateEdges_mem_iff (mate_involution (hm 2)) _ _ (ne_of_lt hvlt)).mpr h.symm
        exact hn (Finset.mem_union.mpr (Or.inr hh))
  have hcount:=mateEdgesOn_card E.chosen M (mate_involution hM) E.closed
  have hfilter:(E.chosen.filter fun v=>M v≠v)=E.chosen.erase r := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_erase]
    change (v∈E.chosen ∧ ¬(M v=v))↔¬(v=r)∧v∈E.chosen
    rw [not_congr (mate_fixed_iff hM v),and_comm]
  rw [hfilter] at hcount
  have hpart:=Finset.card_inter_add_card_sdiff E.chosen (pathSet P)
  have hout:=outside_count P hm
  have hsd : (E.chosen\pathSet P).card≤((Finset.univ:Finset (Fin n))\pathSet P).card :=
    Finset.card_le_card (fun v hv=>Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hv).2⟩)
  have hbd:=E.boundary_count
  have hsmall:=Finset.card_le_card hsub
  by_cases hr:r∈E.chosen
  · rw [Finset.card_erase_of_mem hr] at hcount
    simp only [hr,if_true] at hbd
    have hpos := Finset.card_pos.mpr ⟨r,hr⟩
    omega
  · rw [Finset.erase_eq_of_notMem hr] at hcount
    simp only [hr,if_false] at hbd
    omega

#print axioms common_eq_complement
#print axioms outside_count
#print axioms base_card
#print axioms efficient_extra_bound
end
end LovaszMin.MateEdgeCount
