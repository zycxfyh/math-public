import MatchWeightSymmetry
namespace MatchingCount.WeightedLower
open DenseLeaf

theorem mass_transport {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (P Q : Finset (Key m)→Prop) (e : Equiv.Perm (Key m))
    (hp:PairPreserving e) (hp':PairPreserving e.symm) (he:fixesState e cs)
    (hPQ:∀ B, P B ↔ Q (B.map e.toEmbedding)) :
    mass k r cs P=mass k r cs Q := by
  classical
  let f : Equiv.Perm (Finset (Key m)) :=
    { toFun := fun B=>B.map e.toEmbedding
      invFun := fun B=>B.map e.symm.toEmbedding
      left_inv := by intro B; simp [Finset.map_map]
      right_inv := by intro B; simp [Finset.map_map] }
  have H : (legalSets k r).map f.toEmbedding=legalSets k r := by
    ext B
    constructor
    · intro h
      obtain ⟨A,hA,h⟩:=Finset.mem_map.mp h
      change A.map e.toEmbedding=B at h
      rw [← h]
      exact map_legalSets k r A e hp' hA
    · intro h
      refine Finset.mem_map.mpr ⟨B.map e.symm.toEmbedding,map_legalSets k r B e.symm hp h,?_⟩
      change (B.map e.symm.toEmbedding).map e.toEmbedding=B
      simp [Finset.map_map]
  unfold mass
  conv_rhs => rw [← H,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro B hB
  have HV:=map_value k r cs B e hp hp' he
  change (if P B then value k r B cs else 0) =
    (if Q (B.map e.toEmbedding) then value k r (B.map e.toEmbedding) cs else 0)
  by_cases hb:P B
  · simp [hb,(hPQ B).mp hb,HV]
  · have hq:¬Q (B.map e.toEmbedding):=fun hq=>hb ((hPQ B).mpr hq)
    simp [hb,hq]

theorem pairOf_left {m : Nat} (i : Fin m) : pairOf (left i)=i := by
  apply Fin.ext
  simp [pairOf,left]
theorem pairOf_right {m : Nat} (i : Fin m) : pairOf (right i)=i := by
  apply Fin.ext
  change (2*i.val+1)/2=i.val
  omega

def side {m : Nat} (x : Key m) : Bool := decide (x.val%2=1)
theorem side_left {m : Nat} (i : Fin m) : side (left i)=false := by
  simp [side,left]
theorem side_right {m : Nat} (i : Fin m) : side (right i)=true := by
  simp [side,right]

def pairCoord (m : Nat) : Key m ≃ Fin m × Bool where
  toFun x := (pairOf x,side x)
  invFun z := if z.2 then right z.1 else left z.1
  left_inv x := by
    rcases pair_same x with h|h
    · rw [h]
      simp only [side_left,pairOf_left,Bool.false_eq_true,if_false]
    · rw [h]
      simp only [side_right,pairOf_right,if_true]
  right_inv z := by
    rcases z with ⟨i,b⟩
    cases b <;> simp [pairOf_left,pairOf_right,side_left,side_right]

def pairPerm (m : Nat) (e : Equiv.Perm (Fin m)) : Equiv.Perm (Key m) :=
  (pairCoord m).trans ((Equiv.prodCongr e (Equiv.refl Bool)).trans (pairCoord m).symm)

theorem pairPerm_left {m : Nat} (e : Equiv.Perm (Fin m)) (i : Fin m) :
    pairPerm m e (left i)=left (e i) := by
  change (if side (left i) then right (e (pairOf (left i))) else left (e (pairOf (left i))))=_
  simp [side_left,pairOf_left]
theorem pairPerm_right {m : Nat} (e : Equiv.Perm (Fin m)) (i : Fin m) :
    pairPerm m e (right i)=right (e i) := by
  change (if side (right i) then right (e (pairOf (right i))) else left (e (pairOf (right i))))=_
  simp [side_right,pairOf_right]
theorem pairPerm_preserve {m : Nat} (e : Equiv.Perm (Fin m)) :
    PairPreserving (pairPerm m e) := by
  intro i
  rw [pairPerm_left,pairPerm_right,pairOf_left,pairOf_right]
theorem pairPerm_symm {m : Nat} (e : Equiv.Perm (Fin m)) :
    (pairPerm m e).symm=pairPerm m e.symm := rfl

theorem pairPerm_fixed {m : Nat} (e : Equiv.Perm (Fin m)) (x : Key m)
    (h:e (pairOf x)=pairOf x) : pairPerm m e x=x := by
  change (if side x then right (e (pairOf x)) else left (e (pairOf x)))=x
  rw [h]
  exact (pairCoord m).left_inv x

def flipPair {m : Nat} (i : Fin m) : Equiv.Perm (Key m) :=
  Equiv.swap (left i) (right i)

theorem flip_preserve {m : Nat} (i : Fin m) : PairPreserving (flipPair i) := by
  intro j
  by_cases h:i=j
  · subst j
    simp [flipPair,pairOf_left,pairOf_right]
  · have hl:left j≠left i:=fun H=>h (pair_left_inj H).symm
    have hr:right j≠right i:=fun H=>h ((rEmb m).injective H).symm
    have h1:=left_ne_right j i
    have h2:=Ne.symm (left_ne_right i j)
    simp [flipPair,Equiv.swap_apply_of_ne_of_ne hl h1,
      Equiv.swap_apply_of_ne_of_ne h2 hr,pairOf_left,pairOf_right]

theorem flip_fixed {m : Nat} (i : Fin m) (x : Key m) (h:pairOf x≠i) :
    flipPair i x=x := by
  have h1:x≠left i:=fun H=>h (H ▸ pairOf_left i)
  have h2:x≠right i:=fun H=>h (H ▸ pairOf_right i)
  exact Equiv.swap_apply_of_ne_of_ne h1 h2

theorem flip_other {m : Nat} (i : Fin m) :
    (flipPair i).symm=flipPair i := Equiv.symm_swap _ _

theorem fix_of_touched {m : Nat} (e : Equiv.Perm (Key m)) (cs : State m)
    (h:∀ x,pairOf x∈touched cs→e x=x) : fixesState e cs := by
  intro c hc hn
  have H : pairOf c.1∈touched cs ∧ pairOf c.2∈touched cs := by
    induction cs with
    | nil => contradiction
    | cons z zs ih =>
      rcases List.mem_cons.mp hc with rfl|hc
      · simp [touched,hn]
      · have H:=ih (fun x hx=>h x (by
          by_cases he:z.1=z.2 <;> simp [touched,he,hx])) hc
        by_cases he:z.1=z.2 <;> simp [touched,he,H.1,H.2]
  exact ⟨h c.1 H.1,h c.2 H.2⟩

#print axioms mass_transport
#print axioms pairPerm_preserve
#print axioms flip_preserve
end MatchingCount.WeightedLower

