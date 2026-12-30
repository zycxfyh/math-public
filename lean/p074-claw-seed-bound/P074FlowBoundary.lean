/- P074 follow-on boundary algebra, NOT COMPILED. Native simple graph
   ZMod 3 assignments; no external group connectivity or flow axiom. -/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega

namespace P074
open Finset SimpleGraph
open scoped BigOperators Classical
variable {V : Type*}

abbrev Three := ZMod 3
abbrev Assignment (V : Type*) := V → V → Three

def Skew (f : Assignment V) : Prop := ∀ v w, f w v = -f v w

def divOn (S : Finset V) (f : Assignment V) (v : V) : Three :=
  ∑ w∈S, f v w

/-- Full support on exactly the actual edges of the induced graph. -/
def SupportedOn (G : SimpleGraph V) (S : Finset V) (f : Assignment V) : Prop :=
  ∀ v w, f v w ≠ 0 ↔ v∈S ∧ w∈S ∧ G.Adj v w

/-- Orientation-independent representation of the original all-boundaries
ZMod 3 connectivity on an induced graph; no existential search over graph encodings. -/
def ZThreeConnectedOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ b : V → Three, (∑ v∈S,b v)=0 →
    ∃ f : Assignment V, Skew f ∧ SupportedOn G S f ∧
      ∀ v∈S, divOn S f v=b v

theorem self_neg_zero (a : Three) (h : a = -a) : a=0 := by
  have hsmall : ∀ x : Three, x = -x → x=0 := by decide +kernel
  exact hsmall a h

theorem two_nonzero_sum (a : Three) : ∃ x y : Three, x≠0 ∧ y≠0 ∧ x+y=a := by
  have hsmall : ∀ a : Three, ∃ x y : Three, x≠0 ∧ y≠0 ∧ x+y=a := by
    decide +kernel
  exact hsmall a

theorem divergence_total_zero (S : Finset V) (f : Assignment V) (hf : Skew f) :
    ∑ v∈S, divOn S f v = 0 := by
  apply self_neg_zero
  unfold divOn
  calc
    (∑ v∈S, ∑ w∈S, f v w) = ∑ w∈S, ∑ v∈S, f v w := Finset.sum_comm
    _ = ∑ w∈S, ∑ v∈S, -f w v := by
      apply Finset.sum_congr rfl
      intro w hw
      apply Finset.sum_congr rfl
      intro v hv
      exact hf w v
    _ = -(∑ w∈S, ∑ v∈S, f w v) := by simp only [Finset.sum_neg_distrib]

/-- Compositional extension from a core S: all remaining native edges are
assigned separately, satisfying the prescribed boundary at the new vertices.
No multigraph contraction or assumed connectivity theorem is needed. -/
theorem boundary_extend (G : SimpleGraph V) (S T : Finset V) (hd : Disjoint S T)
    (hS : ZThreeConnectedOn G S) (b : V → Three)
    (hb : (∑ v∈S∪T,b v)=0) (f : Assignment V) (hf : Skew f)
    (hfs : ∀ v w, f v w≠0 ↔
      v∈S∪T ∧ w∈S∪T ∧ G.Adj v w ∧ ¬(v∈S ∧ w∈S))
    (hT : ∀ v∈T, divOn (S∪T) f v=b v) :
    ∃ a : Assignment V, Skew a ∧ SupportedOn G (S∪T) a ∧
      ∀ v∈S∪T, divOn (S∪T) a v=b v := by
  let W := S∪T
  let d : V → Three := fun v=> b v-divOn W f v
  have hdW : (∑ v∈W,d v)=0 := by
    change (∑ v∈W,b v)=0 at hb
    simp only [d,Finset.sum_sub_distrib,hb,divergence_total_zero W f hf,sub_zero]
  have hdT : (∑ v∈T,d v)=0 := by
    apply Finset.sum_eq_zero
    intro v hv
    change b v-divOn W f v=0
    rw [hT v hv,sub_self]
  have hdS : (∑ v∈S,d v)=0 := by
    change (∑ v∈S∪T,d v)=0 at hdW
    rw [Finset.sum_union hd,hdT,add_zero] at hdW
    exact hdW
  obtain ⟨g,hg,hgs,hgb⟩ := hS d hdS
  have hgt : ∀ v, (∑ w∈T,g v w)=0 := by
    intro v
    apply Finset.sum_eq_zero
    intro w hw
    by_contra hn
    exact Finset.disjoint_left.mp hd ((hgs v w).mp hn).2.1 hw
  have hgdiv : ∀ v,divOn W g v=divOn S g v := by
    intro v
    unfold divOn
    change (∑ w∈S∪T,g v w) = _
    rw [Finset.sum_union hd,hgt v,add_zero]
  have hgoutside : ∀ v∈T,divOn W g v=0 := by
    intro v hv
    unfold divOn
    apply Finset.sum_eq_zero
    intro w hw
    by_contra hn
    exact Finset.disjoint_left.mp hd ((hgs v w).mp hn).1 hv
  refine ⟨fun v w=>g v w+f v w, ?_, ?_, ?_⟩
  · intro v w
    change g w v+f w v=-(g v w+f v w)
    rw [hg v w,hf v w]
    ring
  · intro v w
    by_cases hSS:v∈S ∧ w∈S
    · have hf0 : f v w=0 := by
        by_contra hn
        exact ((hfs v w).mp hn).2.2.2 hSS
      have hvW : v∈S∪T := Finset.mem_union.mpr (Or.inl hSS.1)
      have hwW : w∈S∪T := Finset.mem_union.mpr (Or.inl hSS.2)
      simp [hf0,hgs v w,hSS.1,hSS.2,hvW,hwW]
    · have hg0 : g v w=0 := by
        by_contra hn
        exact hSS ⟨((hgs v w).mp hn).1,((hgs v w).mp hn).2.1⟩
      simp [hg0,hfs v w,hSS]
  · intro v hv
    change (∑ w∈W, (g v w+f v w))=b v
    rw [Finset.sum_add_distrib]
    change divOn W g v+divOn W f v=b v
    rcases Finset.mem_union.mp hv with hs|ht
    · rw [hgdiv v,hgb v hs]
      dsimp [d]
      ring
    · rw [hgoutside v ht,hT v ht,zero_add]

/-- Every prescribed total on at least two distinct actual positions is a sum
of nonzero ZMod 3 labels. The other positions receive +1. -/
theorem nonzero_label_sum (N : Finset V) (hN : 2≤N.card) (a : Three) :
    ∃ g : V → Three, (∀ v,g v≠0 ↔ v∈N) ∧ (∑ v∈N,g v)=a := by
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0<N.card by omega)
  have hc : 0<(N.erase s).card := by rw [Finset.card_erase_of_mem hs]; omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hc
  have hts : t≠s := Finset.ne_of_mem_erase ht
  have htN : t∈N := Finset.mem_of_mem_erase ht
  let R := (N.erase s).erase t
  obtain ⟨u,v,hu,hv,hadd⟩ := two_nonzero_sum (a-(R.card : Three))
  let g : V → Three := fun x=>if x=s then u else if x=t then v else
    if x∈N then 1 else 0
  refine ⟨g, ?_, ?_⟩
  · intro x
    by_cases hxs:x=s
    · subst x; simp [g,hu,hs]
    · by_cases hxt:x=t
      · subst x; simp [g,hts,hv,htN]
      · by_cases hx:x∈N <;> simp [g,hxs,hxt,hx]
  · have hR : (∑ x∈R,g x)=(R.card : Three) := by
      calc
        (∑ x∈R,g x) = ∑ _x∈R,(1:Three) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxt := Finset.ne_of_mem_erase hx
          have hx' := Finset.mem_of_mem_erase hx
          have hxs := Finset.ne_of_mem_erase hx'
          have hxN := Finset.mem_of_mem_erase hx'
          simp [g,hxt,hxs,hxN]
        _ = _ := by simp
    have hgs : g s=u := by simp [g]
    have hgt : g t=v := by simp [g,hts]
    rw [← Finset.sum_erase_add N g hs,← Finset.sum_erase_add (N.erase s) g ht]
    change (∑ x∈R,g x)+g t+g s=a
    rw [hR,hgt,hgs]
    calc
      (R.card : Three)+v+u = (R.card : Three)+(u+v) := by ring
      _ = a := by rw [hadd]; ring

/-- Actual absorption across at least two neighbors of one exterior vertex. -/
theorem absorb_one (G : SimpleGraph V) (S : Finset V) (x : V) (hx : x∉S)
    (hS : ZThreeConnectedOn G S)
    (hN : 2≤(S.filter (fun v=>G.Adj x v)).card) :
    ZThreeConnectedOn G (S∪{x}) := by
  intro b hb
  let N := S.filter (fun v=>G.Adj x v)
  obtain ⟨g,hg,hsum⟩ := nonzero_label_sum N hN (b x)
  have hgx : g x=0 := by
    by_contra hn
    exact hx (Finset.mem_filter.mp ((hg x).mp hn)).1
  let f : Assignment V := fun u v=>if u=x then g v else if v=x then -g u else 0
  have hsk : Skew f := by
    intro u v
    by_cases hu:u=x
    · subst u
      by_cases hv:v=x
      · subst v; simp [f,hgx]
      · simp [f,hv]
    · by_cases hv:v=x
      · subst v; simp [f,hu]
      · simp [f,hu,hv]
  have hd : Disjoint S ({x}:Finset V) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact hx (Finset.mem_singleton.mp hv' ▸ hv)
  apply boundary_extend G S {x} hd hS b hb f hsk
  · intro u v
    by_cases hu:u=x
    · subst u
      by_cases hv:v=x
      · subst v; simp [f,hgx,hx]
      · simp [f,hg,N,hx,hv,Finset.mem_union]
    · by_cases hv:v=x
      · subst v
        have he : G.Adj u x ↔ G.Adj x u := ⟨fun h=>h.symm,fun h=>h.symm⟩
        simp [f,hu,hg,N,hx,he,Finset.mem_union]
      · simp [f,hu,hv,Finset.mem_union] <;> tauto
  · intro v hv
    have hvx : v=x := Finset.mem_singleton.mp hv
    subst v
    simp only [divOn,f,if_pos rfl]
    rw [Finset.sum_union hd]
    simp only [Finset.sum_singleton,hgx,add_zero]
    have he : (∑ w∈N,g w) = ∑ w∈S,g w := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro w hw hnot
      by_contra hn
      exact hnot ((hg w).mp hn)
    exact he.symm.trans hsum

#print axioms divergence_total_zero
#print axioms boundary_extend
#print axioms nonzero_label_sum
#print axioms absorb_one
end P074
