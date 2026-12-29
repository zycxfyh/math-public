import MatchWeightEmptyCount
namespace MatchingCount.WeightedLower
open DenseLeaf

theorem mass_congr {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (P Q : Finset (Key m)→Prop) (h:∀ B,P B↔Q B) :
    mass k r cs P=mass k r cs Q := by
  classical
  unfold mass
  apply Finset.sum_congr rfl
  intro B hB
  by_cases hP:P B
  · simp [hP,(h B).mp hP]
  · have hQ:¬Q B:=fun H=>hP ((h B).mpr H)
    simp [hP,hQ]

theorem mass_split {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (P Q : Finset (Key m)→Prop) :
    mass k r cs P=mass k r cs (fun B=>P B ∧ Q B)+mass k r cs (fun B=>P B ∧ ¬Q B) := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  by_cases hp:P B <;> by_cases hq:Q B <;> simp [hp,hq]

theorem fraction_two_fifths (m t W D : Nat) (hm:0<m) (ht:6*t≤m)
    (h:(m-2*t)*W≤2*(m-t)*D) : 2*W≤5*D := by
  have hp:0<2*(m-t):=by omega
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = (4*(m-t))*W := by ring
    _ ≤ (5*(m-2*t))*W := Nat.mul_le_mul_right _ (by omega)
    _ = 5*((m-2*t)*W) := by ring
    _ ≤ 5*(2*(m-t)*D) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem fraction_one_eighth (m t r W D : Nat) (hm:0<m) (ht:t<m)
    (h8:m-t≤8*(r-t))
    (h:(r-t)*W≤(m-t)*D) : W≤8*D := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<m-t)
  calc
    _ = (m-t)*W := by ring
    _ ≤ (8*(r-t))*W := Nat.mul_le_mul_right _ h8
    _ = 8*((r-t)*W) := by ring
    _ ≤ 8*((m-t)*D) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem same_pair_other {m : Nat} (x y : Key m) (hne:x≠y) (hp:pairOf x=pairOf y)
    (B : Finset (Key m)) : (x∉B ∧ y∉B) ↔ emptyAt B (pairOf y) := by
  rcases pair_same x with h1|h1 <;> rcases pair_same y with h2|h2
  · exact False.elim (hne (by rw [h1,h2,hp]))
  · have h1':x=left (pairOf y):=h1.trans (congrArg left hp)
    unfold emptyAt
    rw [← h1',← h2]
  · have h1':x=right (pairOf y):=h1.trans (congrArg right hp)
    unfold emptyAt
    rw [← h1',← h2]
    exact and_comm
  · exact False.elim (hne (by rw [h1,h2,hp]))

theorem fresh_gain {m : Nat} (hm:32≤m) (cs : State m) (x y : Key m)
    (hne:x≠y) (hy:pairOf y∉touched cs)
    (ht:(touched cs).card≤m/8) :
    let k:=medianKey (m:=m) (by omega : 3≤m)
    let r:=(m+1)/4
    9*potential k r cs ≤ 16*potential k r ((x,y)::cs) ∨
    9*potential k r cs ≤ 16*potential k r ((y,x)::cs) := by
  classical
  let h3:3≤m:=by omega
  let k:=medianKey h3
  let r:=(m+1)/4
  let W:=potential k r cs
  let A:=mass k r cs (fun B=>x∈B ∧ y∈B)
  let D:=mass k r cs (fun B=>x∉B ∧ y∉B)
  let L:=mass k r cs (fun B=>x∈B ∧ y∉B)
  let R:=mass k r cs (fun B=>x∉B ∧ y∈B)
  let Y:=potential k r ((x,y)::cs)
  let N:=potential k r ((y,x)::cs)
  have hW: W=A+D+L+R:=partition_mass k r cs x y
  have H:=fresh_potential k r cs x y hne hy A D L R rfl rfl rfl rfl
  have hY:2*Y=A+2*D+2*L:=H.1
  have hN:2*N=A+2*D+2*R:=H.2
  change 9*W≤16*Y ∨ 9*W≤16*N
  by_cases hp:pairOf x=pairOf y
  · have HD : D=mass k r cs (fun B=>emptyAt B (pairOf y)) :=
      mass_congr k r cs _ _ (same_pair_other x y hne hp)
    have ht' : (touched cs).card<m:=by omega
    have h8:m-(touched cs).card≤8*(r-(touched cs).card):=by dsimp [r];omega
    have H0:=empty_mass_bound h3 r cs (touched cs) (fun _ h=>h) (pairOf y) hy
    change (r-(touched cs).card)*W≤(m-(touched cs).card)*mass k r cs (fun B=>emptyAt B (pairOf y)) at H0
    rw [← HD] at H0
    have hD:W≤8*D:=fraction_one_eighth m _ r W D (by omega) ht' h8 H0
    omega
  · let T:=insert (pairOf x) (touched cs)
    have HT:touched cs⊆T:=Finset.subset_insert _ _
    have hTy:pairOf y∉T:=by simp [T,hy,Ne.symm hp]
    have hcT:T.card≤(touched cs).card+1:=Finset.card_insert_le _ _
    have h6:6*T.card≤m:=by omega
    have hTx:pairOf x∈T:=by simp [T]
    have H1:=outside_mass_bound h3 r cs T HT (fun B=>x∈B) (stable_mem T x hTx) y hTy
    have H2:=outside_mass_bound h3 r cs T HT (fun B=>x∉B) (stable_notMem T x hTx) y hTy
    have h1:=fraction_two_fifths m T.card _ _ (by omega) h6 H1
    have h2:=fraction_two_fifths m T.card _ _ (by omega) h6 H2
    have HS1 : mass k r cs (fun B=>x∈B)=A+L:=mass_split k r cs _ (fun B=>y∈B)
    have HS2 : mass k r cs (fun B=>x∉B)=R+D:=mass_split k r cs _ (fun B=>y∈B)
    have hL : 2*(A+L)≤5*L:=by
      change 2*mass k r cs (fun B=>x∈B)≤5*L at h1
      rwa [HS1] at h1
    have hD : 2*(R+D)≤5*D:=by
      change 2*mass k r cs (fun B=>x∉B)≤5*D at h2
      rwa [HS2] at h2
    omega

#print axioms fresh_gain
end MatchingCount.WeightedLower

