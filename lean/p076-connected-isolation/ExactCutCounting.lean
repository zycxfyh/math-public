/- P076 exact cut counting (candidate, NOT kernel checked).
   Native Sym2 edge sets: product counting is valid only with disjoint
   endpoint sides; crossing edges must actually be deleted. No graph census. -/
import LargeConnectivity
set_option autoImplicit false
namespace BlockIsolation
open Finset SimpleGraph
open scoped ENat
variable {α : Type*} [DecidableEq α]

def crossPairs (A B:Finset α):Finset (Sym2 α):=
  (A.product B).image (fun p=>s(p.1,p.2))

theorem crossPairs_card (A B:Finset α) (hd:Disjoint A B):
    (crossPairs A B).card=A.card*B.card:=by
  classical
  rw [crossPairs,Finset.product_eq_sprod,Finset.card_image_of_injOn,Finset.card_product]
  intro p hp q hq he
  obtain ⟨hpa,hpb⟩:=Finset.mem_product.mp hp
  obtain ⟨hqa,hqb⟩:=Finset.mem_product.mp hq
  rcases Sym2.eq_iff.mp he with h|h
  · exact Prod.ext h.1 h.2
  · exact ((Finset.disjoint_left.mp hd) hpa (h.1.symm ▸ hqb)).elim

theorem cross_deleted {G:SimpleGraph α}(E:Set (Sym2 α))(u a b:α)
    (ha:(G.deleteEdges E).Reachable u a)
    (hb:¬(G.deleteEdges E).Reachable u b)(he:G.Adj a b):
    s(a,b)∈E:=by
  by_contra hnot
  exact hb (ha.trans (deleteEdges_adj.mpr ⟨he,hnot⟩).reachable)

theorem crossPairs_subset {G:SimpleGraph α}(E:Set (Sym2 α))(u:α)
    (A B:Finset α)(hA:∀ a∈A,(G.deleteEdges E).Reachable u a)
    (hB:∀ b∈B,¬(G.deleteEdges E).Reachable u b)
    (hcross:∀ a∈A,∀ b∈B,G.Adj a b):
    (crossPairs A B:Set (Sym2 α))⊆E:=by
  classical
  intro e he
  change e ∈ crossPairs A B at he
  rw [crossPairs] at he
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨ha,hb⟩:=Finset.mem_product.mp hp
  exact cross_deleted E u p.1 p.2 (hA _ ha) (hB _ hb) (hcross _ ha _ hb)

theorem finset_card_le_erased (E:Set (Sym2 α))(A:Finset (Sym2 α))(h:(A:Set (Sym2 α))⊆E):
    (A.card:ℕ∞)≤E.encard:=by
  have he:=Set.encard_le_encard h
  simpa [Set.encard_coe_eq_coe_finsetCard] using he

theorem cross_product_lower (a b r:ℕ)(ha:r≤a)(hb:r≤b):
    r*(a+b-r)≤a*b:=by
  have h1: a=r+(a-r):=by omega
  have h2: b=r+(b-r):=by omega
  have h3:a+b-r=r+(a-r)+(b-r):=by omega
  -- explicit nonnegative remainder; no nonlinear arithmetic oracle
  calc
    r*(a+b-r)=r*(r+(a-r)+(b-r)):=by rw [h3]
    _≤r*(r+(a-r)+(b-r))+(a-r)*(b-r):=Nat.le_add_right _ _
    _=(r+(a-r))*(r+(b-r)):=by ring
    _=a*b:=by rw [← h1,← h2]

variable {q t s k : ℕ}
def groupC (x:Fin q):Finset (V q t s k):=Finset.univ.image (C x)

theorem groupC_card (x:Fin q):(groupC (t:=t) (s:=s) (k:=k) x).card=t:=by
  rw [groupC,Finset.card_image_of_injective]
  · simp
  · intro i j he; simpa [C] using he

theorem groupC_mem (x:Fin q)(v:V q t s k):
    v∈groupC x↔v.1=x∧isC v:=by
  classical
  rcases v with ⟨y,a⟩
  rcases a with i|b
  · constructor
    · intro h
      obtain ⟨j,_,he⟩:=Finset.mem_image.mp h
      exact ⟨(congrArg Prod.fst he).symm,by trivial⟩
    · intro h; rcases h.1 with rfl
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · constructor
    · intro h
      obtain ⟨j,_,he⟩:=Finset.mem_image.mp h
      simp [C] at he
    · intro h; exact False.elim h.2

theorem groupC_subset_core (x:Fin q):
    groupC (t:=t) (s:=s) (k:=k) x⊆coreSet:=by
  intro a ha
  exact core_mem.mpr ((groupC_mem x a).mp ha).2

theorem core_partition (P:V q t s k→Prop) [DecidablePred P]:
    (coreSet.filter P).card+(coreSet.filter fun v=>¬P v).card=q*t:=by
  classical
  have hd:Disjoint (coreSet.filter P) (coreSet.filter fun v=>¬P v):=by
    rw [Finset.disjoint_left]
    intro x hp hn
    exact (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hp).2
  have hu:coreSet.filter P∪coreSet.filter (fun v=>¬P v)=coreSet:=by
    ext v; simp; tauto
  rw [← Finset.card_union_of_disjoint hd,hu,coreSet_card]

theorem core_cross_deleted (E:Set (Sym2 (V q t s k)))(u:V q t s k)
    (P:V q t s k→Prop)[DecidablePred P]
    (hp:∀ v,P v↔((graph q t s k).deleteEdges E).Reachable u v):
    (crossPairs (coreSet.filter P) (coreSet.filter fun v=>¬P v):Set (Sym2 (V q t s k)))⊆E:=by
  apply crossPairs_subset (u:=u)
  · intro a ha; exact (hp a).mp (Finset.mem_filter.mp ha).2
  · intro b hb h; exact (Finset.mem_filter.mp hb).2 ((hp b).mpr h)
  · intro a ha b hb
    exact adj_C_C (core_mem.mp (Finset.mem_filter.mp ha).1)
      (core_mem.mp (Finset.mem_filter.mp hb).1)
      (fun he=>(Finset.mem_filter.mp hb).2 (he ▸ (Finset.mem_filter.mp ha).2))

/-- A split connector group supplies s erased bridge edges, in addition
    to the global core cut. Their edge sets are disjoint because a bridge
    has a support endpoint whereas a core edge has two core endpoints. -/
def supportStar (x:Fin q)(i:Fin t):Finset (Sym2 (V q t s k)):=
  Finset.univ.image (fun j:Fin s=>s(C x i,S x j))

theorem supportStar_card (x:Fin q)(i:Fin t):
    (supportStar (k:=k) (s:=s) x i).card=s:=by
  rw [supportStar,Finset.card_image_of_injective]
  · simp
  · intro a b he
    rcases Sym2.eq_iff.mp he with h|h
    · simpa [S] using h.2
    · simp [C,S] at h

theorem supportStar_disjoint_core (A B:Finset (V q t s k))
    (hA:∀ v∈A,isC v)(hB:∀ v∈B,isC v)(x:Fin q)(i:Fin t):
    Disjoint (crossPairs A B) (supportStar x i):=by
  classical
  rw [Finset.disjoint_left]
  intro e he hs
  rw [crossPairs] at he
  rw [supportStar] at hs
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨j,_,hEq⟩:=Finset.mem_image.mp hs
  obtain ⟨ha,hb⟩:=Finset.mem_product.mp hp
  rcases Sym2.eq_iff.mp hEq with h|h
  · exact (not_isC_S _ _) (h.2.symm ▸ hB _ hb)
  · exact (not_isC_S _ _) (h.2.symm ▸ hA _ ha)

#print axioms crossPairs_card
#print axioms crossPairs_subset
#print axioms cross_product_lower
#print axioms core_partition
#print axioms supportStar_disjoint_core
end BlockIsolation
