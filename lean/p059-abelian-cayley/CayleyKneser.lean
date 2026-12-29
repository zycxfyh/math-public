import CslibFrontier.Foundations.Combinatorics.Additive.KneserVosperAndMannSchnirelmann.Kneser
import CayleyArithmetic
import Mathlib.Algebra.Group.Subgroup.Lattice
open scoped Pointwise
open Finset Cslib.Combinatorics.Additive
namespace AbelianCayleyBound
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def reach (A:Finset G) (t:Nat) : Finset G := ∑ _ : Fin t, A

theorem reach_succ (A:Finset G) (t:Nat) : reach A (t+1)=reach A t+A := by
  unfold reach
  rw [Fin.sum_univ_castSucc]

theorem zero_reach (A:Finset G) (h0:0∈A) (t:Nat) : 0∈reach A t := by
  induction t with
  | zero => simp [reach]
  | succ t ih =>
    rw [reach_succ]
    exact mem_add.mpr ⟨0,ih,0,h0,zero_add _⟩

theorem translate_sub_add (x:G) {A H:Finset G} (hx:x∈A) : x+ᵥH⊆A+H := by
  intro y hy
  obtain ⟨z,hz,rfl⟩:=mem_vadd_finset.mp hy
  exact add_mem_add hx hz

theorem proper_growth_arithmetic (n d a h R:Nat)
    (hd:0<d) (hdn:d≤n) (hh:0<h)
    (ha:2*h≤a) (hdeg:d+h≤2*a) (hR:R+h≤n)
    (hK:steps n d*a≤R+(steps n d-1)*h) : False := by
  let t:=steps n d
  have ht:2≤t:=steps_ge_two n d hd hdn
  change t*a≤R+(t-1)*h at hK
  have H1:(t-1)*h+h=t*h:=by
    calc (t-1)*h+h = (t-1)*h+1*h := by simp
      _=t*h := by rw [←Nat.add_mul,show t-1+1=t by omega]
  have H2 : t*a+2*h≤n+t*h:=by omega
  have H3 : 0≤(t-2)*(a-2*h):=Nat.zero_le _
  have H4 : (t-2)*(a-2*h)+2*a+2*t*h=t*a+4*h:=by
    obtain ⟨T,hT⟩:=Nat.exists_eq_add_of_le ht
    obtain ⟨A,hA⟩:=Nat.exists_eq_add_of_le ha
    rw [hT,hA]
    have :2+T-2=T:=by omega
    have :2*h+A-2*h=A:=by omega
    simp only [this,show 2+T-2=T by omega]
    ring
  have H5:(t+1)*d+(t+1)*h≤(t+1)*(2*a):=by
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ hdeg
  have HS:(t+1)*d<3*n:=by nlinarith
  exact strict_floor_contradiction n d hd (by omega) HS

theorem card_symm_bound (A H:Finset G) (ha:0∈A) (h0:0∈H)
    (hneg:∀ x∈H,-x∈H) :
    (A∪(-A)).card+H.card≤2*(A+H).card := by
  let B:=A+H
  have hA:A⊆B:=fun x hx=>by
    change x∈A+H
    exact mem_add.mpr ⟨x,hx,0,h0,add_zero _⟩
  have hH:H⊆B:=fun x hx=>by
    change x∈A+H
    exact mem_add.mpr ⟨0,ha,x,hx,zero_add _⟩
  have hU:A∪(-A)⊆B∪(-B):=by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_union.mpr (Or.inl (hA hx))
    · obtain ⟨y,hy,rfl⟩:=mem_neg.mp hx
      exact mem_union.mpr (Or.inr (mem_neg.mpr ⟨y,hA hy,rfl⟩))
  have hI:H⊆B∩(-B):=by
    intro x hx
    exact mem_inter.mpr ⟨hH hx,mem_neg.mpr ⟨-x,hH (hneg x hx),neg_neg x⟩⟩
  have H1:=card_le_card hU
  have H2:=card_le_card hI
  have H3:=card_union_add_card_inter B (-B)
  rw [card_neg] at H3
  change (A∪(-A)).card+H.card≤2*B.card
  omega

theorem two_cosets (A H:Finset G) (ha:0∈A)
    (hsub:∀ x∈H,∀ y∈H,x-y∈H)
    (x:G) (hx:x∈A) (hxout:x∉H) : 2*H.card≤(A+H).card := by
  have hd:Disjoint H (x+ᵥH):=by
    apply disjoint_left.mpr
    intro y hy hyy
    obtain ⟨z,hz,rfl⟩:=mem_vadd_finset.mp hyy
    apply hxout
    have Hxz:=hsub (x+z) hy z hz
    simpa using Hxz
  have hU:H∪(x+ᵥH)⊆A+H:=by
    intro y hy
    rcases mem_union.mp hy with H1|H2
    · exact mem_add.mpr ⟨0,ha,y,H1,zero_add _⟩
    · exact translate_sub_add x hx H2
  have H:=card_le_card hU
  rw [card_union_of_disjoint hd,card_vadd_finset] at H
  omega

theorem missing_coset (R H:Finset G) (hstab:R+H=R)
    (hneg:∀ x∈H,-x∈H) (y:G) (hy:y∉R) :
    R.card+H.card≤Fintype.card G := by
  have hd:Disjoint R (y+ᵥH):=by
    apply disjoint_left.mpr
    intro z hz hzz
    obtain ⟨x,hx,rfl⟩:=mem_vadd_finset.mp hzz
    apply hy
    rw [←hstab]
    exact mem_add.mpr ⟨y+x,hz,-x,hneg x hx,by simp⟩
  have H:=card_le_card (subset_univ (R∪(y+ᵥH)))
  rw [card_union_of_disjoint hd,card_vadd_finset,card_univ] at H
  exact H

theorem reach_full_strict (A:Finset G) (h0:0∈A)
    (hgen:AddSubgroup.closure (↑A:Set G)=⊤) :
    reach A (steps (Fintype.card G) (A∪(-A)).card)=univ := by
  classical
  let n:=Fintype.card G
  let d:=(A∪(-A)).card
  let t:=steps n d
  let R:=reach A t
  let H:=sumsetStabilizer R
  have hd:0<d:=card_pos.mpr ⟨0,mem_union.mpr (Or.inl h0)⟩
  have hdn:d≤n:=by dsimp [d,n]; exact card_le_univ _
  have ht:2≤t:=steps_ge_two n d hd hdn
  have hR0:0∈R:=zero_reach A h0 t
  have hR:R.Nonempty:=⟨0,hR0⟩
  have hstab:R+H=R:=(sumsetStabilizer_add_eq hR).1
  have hh:0<H.card:=(sumsetStabilizer_add_eq hR).2.2
  have hH (x:G):x∈H↔x∈AddAction.stabilizer G R:=
    mem_sumsetStabilizer_iff_mem_addActionStabilizer hR
  have hHz:0∈H:=(hH _).mpr (AddSubgroup.zero_mem _)
  have hneg:∀ x∈H,-x∈H:=fun x hx=>(hH _).mpr (AddSubgroup.neg_mem _ ((hH _).mp hx))
  have hsub:∀ x∈H,∀ y∈H,x-y∈H:=fun x hx y hy=>(hH _).mpr (AddSubgroup.sub_mem _ ((hH _).mp hx) ((hH _).mp hy))
  change R=univ
  by_contra hn
  have hy0:∃ y:G,y∉R:=by
    by_contra! h
    exact hn (eq_univ_iff_forall.mpr h)
  obtain ⟨y,hy⟩:=hy0
  have hx0:∃ x∈A,x∉H:=by
    by_contra! h
    have hle:AddSubgroup.closure (↑A:Set G)≤AddAction.stabilizer G R:=
      (AddSubgroup.closure_le _).mpr (fun x hx=>(hH x).mp (h x hx))
    rw [hgen] at hle
    have hyH:y∈H:=(hH y).mpr (hle (by simp))
    apply hy
    rw [←hstab]
    exact mem_add.mpr ⟨0,hR0,y,hyH,zero_add _⟩
  obtain ⟨x,hx,hxo⟩:=hx0
  have ha:=two_cosets A H h0 hsub x hx hxo
  have hdegree:=card_symm_bound A H h0 hHz hneg
  have hRcard:=missing_coset R H hstab hneg y hy
  have Hk:=(kneser_sum_finset_le (G:=G) (k:=t) (by omega) (A:=fun _=>A) (fun _=>⟨0,h0⟩)).1
  change (∑ _ : Fin t,(A+H).card)≤R.card+(t-1)*H.card at Hk
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at Hk
  exact proper_growth_arithmetic n d (A+H).card H.card R.card hd hdn hh ha hdegree hRcard Hk

#print axioms kneser_sum_finset_le
#print axioms reach_full_strict
end AbelianCayleyBound
