import MatchWeightGeneralMass
namespace MatchingCount.DenseMode
open DenseLeaf WeightedLower

theorem gain_from_empty (W A D L R Y N : Nat)
    (hW:W=A+D+L+R) (hY:2*Y=A+2*D+2*L) (hN:2*N=A+2*D+2*R)
    (hD:W≤8*D) : 9*W≤16*Y ∨ 9*W≤16*N := by omega
theorem gain_from_split (W A D L R Y N : Nat)
    (hW:W=A+D+L+R) (hY:2*Y=A+2*D+2*L) (hN:2*N=A+2*D+2*R)
    (hL:2*(A+L)≤5*L) (hD:2*(R+D)≤5*D) :
    9*W≤16*Y ∨ 9*W≤16*N := by omega

theorem fresh_gain_general {m : Nat} (hm:32≤m) (k : Key m) (hk:k.val+1≤m)
    (cs : State m) (x y : Key m) (hne:x≠y) (hy:pairOf y∉touched cs)
    (ht:(touched cs).card≤m/8) :
    let r:=mode m (k.val+1)
    9*potential k r cs≤16*potential k r ((x,y)::cs) ∨
    9*potential k r cs≤16*potential k r ((y,x)::cs) := by
  classical
  let r:=mode m (k.val+1)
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
    have Hempty:=empty_mode_lower m (k.val+1) (by omega) hk
    change (m+1)/4≤m-(k.val+1)+r at Hempty
    have ht' : (touched cs).card<m:=by omega
    have h8:m-(touched cs).card≤8*(m-(k.val+1)+r-(touched cs).card):=by omega
    have H0:=empty_mass_general k hk r cs (touched cs) (fun _ h=>h) (pairOf y) hy
    change (m-(k.val+1)+r-(touched cs).card)*W≤(m-(touched cs).card)*mass k r cs (fun B=>emptyAt B (pairOf y)) at H0
    rw [← HD] at H0
    have hD:W≤8*D:=fraction_one_eighth m _ (m-(k.val+1)+r) W D (by omega) ht' h8 H0
    exact gain_from_empty W A D L R Y N hW hY hN hD
  · let T:=insert (pairOf x) (touched cs)
    have HT:touched cs⊆T:=Finset.subset_insert _ _
    have hTy:pairOf y∉T:=by simp [T,hy,Ne.symm hp]
    have hcT:T.card≤(touched cs).card+1:=Finset.card_insert_le _ _
    have h6:6*T.card≤m:=by omega
    have hTx:pairOf x∈T:=by simp [T]
    have H1:=outside_mass_general k hk r cs T HT (fun B=>x∈B) (stable_mem T x hTx) y hTy
    have H2:=outside_mass_general k hk r cs T HT (fun B=>x∉B) (stable_notMem T x hTx) y hTy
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
    exact gain_from_split W A D L R Y N hW hY hN hL hD

#print axioms fresh_gain_general
end MatchingCount.DenseMode

