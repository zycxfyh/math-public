import LovaszOrderedRootAction
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fintype.Perm
namespace LovaszMin.OrderedRoot
open Classical ExactFiveGrowth
noncomputable section
abbrev P := Equiv.Perm (Fin 4)

def RootGroup (k:Fin 3) : Subgroup P where
  carrier := {t|Action k t}
  one_mem' := by constructor <;> simp
  mul_mem' := by
    intro x y hx hy
    change Action k x at hx
    change Action k y at hy
    constructor
    · intro i
      change x (y (stdPair i))=stdPair (x (y i))
      rw [hy.1,hx.1]
    · intro hk
      change x (y 0)=0 ∧ _
      refine ⟨by rw [(hy.2 hk).1,(hx.2 hk).1],?_⟩
      intro i
      change (standard k).side (x (y i))=(standard k).side i
      rw [(hx.2 hk).2,(hy.2 hk).2]
  inv_mem' := by
    intro x hx
    change Action k x at hx
    constructor
    · intro i
      apply x.injective
      change x (x.symm (stdPair i))=x (stdPair (x.symm i))
      rw [x.apply_symm_apply,hx.1,x.apply_symm_apply]
    · intro hk
      refine ⟨?_,?_⟩
      · change x.symm 0=0
        apply x.injective
        rw [x.apply_symm_apply,(hx.2 hk).1]
      · intro i
        change (standard k).side (x.symm i)=(standard k).side i
        have H:=(hx.2 hk).2 (x.symm i)
        simpa using H.symm

theorem root_mem (k:Fin 3) (t:P) : t∈RootGroup k ↔ Action k t := Iff.rfl

theorem stdPair_inv (i:Fin 4) : stdPair (stdPair i)=i := by fin_cases i <;> decide
theorem stdPair_free (i:Fin 4) : stdPair i≠i := by fin_cases i <;> decide

abbrev PairChoice := {p:Fin 4×Fin 4 // p.2≠p.1∧p.2≠stdPair p.1}

def group0Coord (t:RootGroup 0) : PairChoice :=
  ⟨(t.val 0,t.val 2),by
    have hp:Action 0 t.val := t.property
    refine ⟨fun h=>(by decide:(2:Fin 4)≠0) (t.val.injective h),?_⟩
    intro h
    have he := hp.1 0
    change t.val 1=stdPair (t.val 0) at he
    exact (by decide:(2:Fin 4)≠1) (t.val.injective (h.trans he.symm))⟩

theorem group0Coord_inj : Function.Injective group0Coord := by
  intro t s h
  have h0 : t.val 0=s.val 0 := congrArg (fun p:PairChoice=>p.val.1) h
  have h2 : t.val 2=s.val 2 := congrArg (fun p:PairChoice=>p.val.2) h
  have ht:Action 0 t.val:=t.property
  have hs:Action 0 s.val:=s.property
  have h1 : t.val 1=s.val 1 := by
    have Ht:=ht.1 0;have Hs:=hs.1 0
    change t.val 1=stdPair (t.val 0) at Ht
    change s.val 1=stdPair (s.val 0) at Hs
    rw [Ht,Hs,h0]
  have h3 : t.val 3=s.val 3 := by
    have Ht:=ht.1 2;have Hs:=hs.1 2
    change t.val 3=stdPair (t.val 2) at Ht
    change s.val 3=stdPair (s.val 2) at Hs
    rw [Ht,Hs,h2]
  apply Subtype.ext
  apply Equiv.ext
  intro i
  fin_cases i <;> assumption

theorem group0Coord_surj : Function.Surjective group0Coord := by
  rintro ⟨⟨a,c⟩,h1,h2⟩
  obtain ⟨t,h0,_,hc,_,hp⟩:=pair_coord (standard 0) a c h1 h2
  let s:RootGroup 0 := ⟨t,by exact ⟨hp,fun h=>False.elim (h rfl)⟩⟩
  refine ⟨s,Subtype.ext ?_⟩
  exact Prod.ext h0 hc

theorem card_root_group0 : Nat.card (RootGroup 0)=8 := by
  rw [Nat.card_congr (Equiv.ofBijective group0Coord ⟨group0Coord_inj,group0Coord_surj⟩)]
  rw [Nat.card_eq_fintype_card]
  decide

theorem group1_fixed01 (t:RootGroup 1) : t.val 0=0∧t.val 1=1 := by
  have h:Action 1 t.val:=t.property
  have h0: t.val 0=0 := (h.2 (by decide)).1
  have h1:=h.1 0
  change t.val 1=stdPair (t.val 0) at h1
  rw [h0] at h1
  exact ⟨h0,h1⟩

abbrev LastTwo := {i:Fin 4 // i=2∨i=3}

def group1Coord (t:RootGroup 1) : LastTwo :=
  ⟨t.val 2,by
    obtain ⟨h0,h1⟩:=group1_fixed01 t
    have e0:t.val 2≠0:=fun h=>(by decide:(2:Fin 4)≠0) (t.val.injective (h.trans h0.symm))
    have e1:t.val 2≠1:=fun h=>(by decide:(2:Fin 4)≠1) (t.val.injective (h.trans h1.symm))
    exact (show ∀ i:Fin 4,i≠0→i≠1→i=2∨i=3 by decide) _ e0 e1⟩

theorem group1Coord_inj : Function.Injective group1Coord := by
  intro t s h
  have h2 : t.val 2=s.val 2:=congrArg Subtype.val h
  obtain ⟨t0,t1⟩:=group1_fixed01 t
  obtain ⟨s0,s1⟩:=group1_fixed01 s
  have ht:Action 1 t.val:=t.property
  have hs:Action 1 s.val:=s.property
  have h3 : t.val 3=s.val 3 := by
    have Ht:=ht.1 2;have Hs:=hs.1 2
    change t.val 3=stdPair (t.val 2) at Ht
    change s.val 3=stdPair (s.val 2) at Hs
    rw [Ht,Hs,h2]
  apply Subtype.ext
  apply Equiv.ext
  intro i
  fin_cases i
  · exact t0.trans s0.symm
  · exact t1.trans s1.symm
  · exact h2
  · exact h3

theorem swap23_action : Action 1 (Equiv.swap 2 3 : P) := by
  constructor
  · intro i
    fin_cases i <;> decide
  · intro _
    refine ⟨by decide,?_⟩
    intro i
    fin_cases i <;> decide

theorem group1Coord_surj : Function.Surjective group1Coord := by
  rintro ⟨i,h|h⟩
  · subst i
    refine ⟨⟨1,(RootGroup 1).one_mem⟩,Subtype.ext ?_⟩
    rfl
  · subst i
    refine ⟨⟨Equiv.swap 2 3,swap23_action⟩,Subtype.ext ?_⟩
    decide

theorem card_root_group1 : Nat.card (RootGroup 1)=2 := by
  rw [Nat.card_congr (Equiv.ofBijective group1Coord ⟨group1Coord_inj,group1Coord_surj⟩)]
  rw [Nat.card_eq_fintype_card]
  decide

theorem group2_identity (t:RootGroup 2) : t.val=1 := by
  have h:Action 2 t.val:=t.property
  obtain ⟨h0,hside⟩:=h.2 (by decide)
  have h1:=h.1 0
  change t.val 1=stdPair (t.val 0) at h1
  rw [h0] at h1
  have h1':t.val 1=1 := h1
  have hS := hside 2
  have e0:t.val 2≠0 := fun e=>(by decide:(2:Fin 4)≠0) (t.val.injective (e.trans h0.symm))
  have h2:t.val 2=2 := by
    exact (show ∀ i:Fin 4,i≠0→(standard 2).side i=(standard 2).side 2→i=2 by decide) _ e0 hS
  have h3:=h.1 2
  change t.val 3=stdPair (t.val 2) at h3
  rw [h2] at h3
  apply Equiv.ext
  intro i
  fin_cases i <;> first | exact h0 | exact h1' | exact h2 | exact h3

theorem card_root_group2 : Nat.card (RootGroup 2)=1 := by
  haveI : Unique (RootGroup 2) :=
    ⟨⟨1,(RootGroup 2).one_mem⟩,fun t=>Subtype.ext (group2_identity t)⟩
  exact Nat.card_unique

theorem card_perm4 : Nat.card P=24 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm]
  decide

theorem quotient_group_counts :
    Nat.card (P ⧸ RootGroup 0)=3 ∧ Nat.card (P ⧸ RootGroup 1)=12 ∧ Nat.card (P ⧸ RootGroup 2)=24 := by
  have h0:=Subgroup.card_eq_card_quotient_mul_card_subgroup (RootGroup 0)
  have h1:=Subgroup.card_eq_card_quotient_mul_card_subgroup (RootGroup 1)
  have h2:=Subgroup.card_eq_card_quotient_mul_card_subgroup (RootGroup 2)
  rw [card_perm4,card_root_group0] at h0
  rw [card_perm4,card_root_group1] at h1
  rw [card_perm4,card_root_group2] at h2
  omega

#print axioms card_root_group0
#print axioms card_root_group1
#print axioms card_root_group2
#print axioms quotient_group_counts
end
end LovaszMin.OrderedRoot
