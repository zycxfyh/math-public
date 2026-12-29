import MatchGroupCompose
import IndependentFullPair
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero RankTwo.AnnZero.ExactCandidate FullPair

theorem selectBound_mono {n k C D:Nat} (h:SelectBound n k C) (hCD:C≤D) :
    SelectBound n k D := by
  obtain ⟨hr,hm,t,hc,hcost⟩:=h
  exact ⟨hr,hm,t,hc,fun p hp=>(hcost p hp).trans hCD⟩

def LinearSelection (L:Nat) : Prop :=
  ∀ n k, 0<k → k≤n → SelectBound n k (L*n)

def intervalBlock {n g:Nat} (b:Nat) (j:Fin g) : Finset (Fin n) :=
  Finset.univ.filter fun x=>j.val*b≤x.val ∧ x.val<(j.val+1)*b

theorem interval_nonempty {n g b:Nat} (hb:0<b) (hgap:(g-1)*b<n) (j:Fin g) :
    (intervalBlock (n:=n) b j).Nonempty := by
  have hh:=Nat.mul_le_mul_right b (show j.val≤g-1 by have H:=j.isLt;omega)
  have hx:j.val*b<n:=hh.trans_lt hgap
  refine ⟨⟨j.val*b,hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,?_⟩⟩
  change j.val*b < (j.val+1)*b
  rw [Nat.add_mul,one_mul]
  omega

theorem interval_card {n g b:Nat} (j:Fin g) : (intervalBlock (n:=n) b j).card≤b := by
  let f : Fin n→Nat:=fun x=>x.val-j.val*b
  have H:=Finset.card_le_card_of_injOn (s:=intervalBlock (n:=n) b j) (t:=Finset.range b) f
    (by
      intro x hx
      have HH: j.val*b≤x.val ∧ x.val<(j.val+1)*b:=(Finset.mem_filter.mp hx).2
      rw [Nat.add_mul,one_mul] at HH
      exact Finset.mem_range.mpr (by dsimp [f];omega))
    (by
      intro x hx y hy he
      have Hx:j.val*b≤x.val:=(Finset.mem_filter.mp hx).2.1
      have Hy:j.val*b≤y.val:=(Finset.mem_filter.mp hy).2.1
      apply Fin.ext
      dsimp [f] at he
      omega)
  simpa using H

theorem interval_disjoint {n g b:Nat} (i j:Fin g) (h:i≠j) :
    Disjoint (intervalBlock (n:=n) b i) (intervalBlock b j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have Hi:i.val*b≤x.val ∧ x.val<(i.val+1)*b:=(Finset.mem_filter.mp hx).2
  have Hj:j.val*b≤x.val ∧ x.val<(j.val+1)*b:=(Finset.mem_filter.mp hy).2
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have hh:=Nat.mul_le_mul_right b (show i.val+1 ≤ j.val from hlt)
    omega
  · have hh:=Nat.mul_le_mul_right b (show j.val+1 ≤ i.val from hgt)
    omega

theorem interval_cover {n g b:Nat} (hb:0<b) (hcap:n≤g*b) (x:Fin n) :
    ∃ j:Fin g,x∈intervalBlock b j := by
  have hlt:x.val<g*b:=x.isLt.trans_le hcap
  let j:Fin g:=⟨x.val/b,(Nat.div_lt_iff_lt_mul hb).mpr hlt⟩
  refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  change x.val/b*b≤x.val ∧ x.val<(x.val/b+1)*b
  refine ⟨Nat.div_mul_le_self _ _,?_⟩
  have hh:=Nat.mod_add_div x.val b
  have hm:=Nat.mod_lt x.val hb
  rw [Nat.mul_comm b (x.val/b)] at hh
  rw [Nat.add_mul,one_mul]
  omega

theorem linear_screening {n g k b L:Nat} (hr:0<k) (hg:k≤g) (hn:k≤n)
    (hb:0<b) (hgap:(g-1)*b<n) (hcap:n≤g*b)
    (hL:LinearSelection L) :
    SelectBound n k (n-g+L*g+L*(k*b)) := by
  obtain ⟨_,_,t,ht,hcost⟩:=hL g k hr hg
  exact group_screening_upper hr hg hn ⟨0,by omega⟩ (intervalBlock b)
    (interval_nonempty hb hgap) interval_card interval_disjoint (interval_cover hb hcap)
    t ht hcost (fun s hs hsb=>selectBound_mono (hL s k hr hs) (Nat.mul_le_mul_left L hsb))

theorem bound_to_original {m k C:Nat} (hr:0<k) (hm:k≤2*m)
    (H:SelectBound (2*m) k C) :
    ∃ t:MatchingCount.Tree m,
      Correct (repTarget hr hm) none [] t ∧
      ∀ p,Legal (repTarget hr hm) none p → actualCost p t≤C := by
  obtain ⟨_,_,t,hc,hcost⟩:=H
  refine ⟨liftOrdinary t,?_ ,?_⟩
  · intro p hp _
    rw [← repFromOrdinary_eval,liftOrdinary_rep]
    exact hc p hp.1
  · intro p hp
    rw [←repFromOrdinary_cost,liftOrdinary_rep]
    exact hcost p hp.1

#print axioms interval_cover
#print axioms linear_screening
#print axioms bound_to_original
end MatchingCount.SelectionLift

