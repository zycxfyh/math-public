import MatchWeightFeasible
namespace MatchingCount.WeightedLower
open DenseLeaf

open Classical in
noncomputable def value {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (cs : State m) : Nat := if feasible k r B cs then weight B cs else 0

open Classical in
noncomputable def potential {m : Nat} (k : Key m) (r : Nat) (cs : State m) : Nat :=
  ∑ B∈legalSets k r, value k r B cs

theorem feasible_orient {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (cs : State m) (a b : Key m) (hne:a≠b) (hf:feasible k r B cs) :
    feasible k r B ((a,b)::cs) ∨ feasible k r B ((b,a)::cs) := by
  obtain ⟨p,hp,hs⟩:=hf
  rcases lt_or_gt_of_ne (fun h=>hne (hp.1.1 h)) with h|h
  · exact Or.inl ⟨p,hp,fun c hc=>by rcases List.mem_cons.mp hc with rfl|hc; exact h; exact hs c hc⟩
  · exact Or.inr ⟨p,hp,fun c hc=>by rcases List.mem_cons.mp hc with rfl|hc; exact h; exact hs c hc⟩

theorem value_branches {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (cs : State m) (a b : Key m) (hne:a≠b) :
    value k r B cs ≤ value k r B ((a,b)::cs)+value k r B ((b,a)::cs) := by
  classical
  by_cases hf:feasible k r B cs
  · by_cases hh:a∈B ∧ b∈B
    · by_cases he:reps B cs a=reps B cs b
      · have H1:=weight_same B cs a b he
        have H2:=weight_same B cs b a he.symm
        rcases feasible_orient k r B cs a b hne hf with h|h
        · simp [value,hf,h,H1]
        · simp [value,hf,h,H2]
      · have H1:=weight_diff B cs a b hh.1 hh.2 he
        have H2:=weight_diff B cs b a hh.2 hh.1 (Ne.symm he)
        have F1:=comp_orient k r B cs a b hh.1 hh.2 he hf
        have F2:=comp_orient k r B cs b a hh.2 hh.1 (Ne.symm he) hf
        simp [value,hf,F1,F2]
        omega
    · have H1:=weight_out B cs a b hh
      have H2:=weight_out B cs b a (fun h=>hh ⟨h.2,h.1⟩)
      rcases feasible_orient k r B cs a b hne hf with h|h
      · simp [value,hf,h,H1]
      · simp [value,hf,h,H2]
  · simp [value,hf]

theorem potential_branches {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (a b : Key m) (hne:a≠b) :
    potential k r cs ≤ potential k r ((a,b)::cs)+potential k r ((b,a)::cs) := by
  unfold potential
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun B _=>value_branches k r B cs a b hne)

open Classical in
noncomputable def mass {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (P : Finset (Key m)→Prop) : Nat :=
  ∑ B∈legalSets k r, if P B then value k r B cs else 0

theorem fresh_value {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (cs : State m) (x y : Key m) (hne:x≠y)
    (hy:pairOf y∉touched cs) :
    2*value k r B ((x,y)::cs)=
      (if x∈B ∧ y∈B then value k r B cs else 0)+
      2*(if x∉B ∧ y∉B then value k r B cs else 0)+
      2*(if x∈B ∧ y∉B then value k r B cs else 0) ∧
    2*value k r B ((y,x)::cs)=
      (if x∈B ∧ y∈B then value k r B cs else 0)+
      2*(if x∉B ∧ y∉B then value k r B cs else 0)+
      2*(if x∉B ∧ y∈B then value k r B cs else 0) := by
  classical
  by_cases hf:feasible k r B cs
  · by_cases hx:x∈B <;> by_cases hyy:y∈B
    · have H:=fresh_rep B cs y hy
      have he:reps B cs x≠reps B cs y:=fun h=>hne (H.2 _ (h.trans H.1))
      have F1:=comp_orient k r B cs x y hx hyy he hf
      have F2:=comp_orient k r B cs y x hyy hx (Ne.symm he) hf
      simp [value,hf,hx,hyy,F1,F2,weight_diff B cs x y hx hyy he,
        weight_diff B cs y x hyy hx (Ne.symm he)]
    · have F1:=cross_orient k r B cs x y hx hyy hf
      have F2:=cross_impossible k r B cs y x hyy hx
      simp [value,hf,hx,hyy,F1,F2,weight_out B cs x y (by simp [hyy])]
    · have F1:=cross_impossible k r B cs x y hx hyy
      have F2:=cross_orient k r B cs y x hyy hx hf
      simp [value,hf,hx,hyy,F1,F2,weight_out B cs y x (by simp [hx])]
    · have F:=fresh_out_orient k r B cs x y hx hyy hne hy hf
      simp [value,hf,hx,hyy,F.1,F.2,weight_out B cs x y (by simp [hx]),
        weight_out B cs y x (by simp [hyy])]
  · have F1:¬feasible k r B ((x,y)::cs):=fun h=>hf (feasible_mono k r B cs x y h)
    have F2:¬feasible k r B ((y,x)::cs):=fun h=>hf (feasible_mono k r B cs y x h)
    simp [value,hf,F1,F2]

theorem fresh_potential {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (x y : Key m) (hne:x≠y) (hy:pairOf y∉touched cs)
    (A D L R : Nat)
    (hA:A=mass k r cs (fun B=>x∈B ∧ y∈B))
    (hD:D=mass k r cs (fun B=>x∉B ∧ y∉B))
    (hL:L=mass k r cs (fun B=>x∈B ∧ y∉B))
    (hR:R=mass k r cs (fun B=>x∉B ∧ y∈B)) :
    2*potential k r ((x,y)::cs)=A+2*D+2*L ∧
    2*potential k r ((y,x)::cs)=A+2*D+2*R := by
  classical
  subst A;subst D;subst L;subst R
  unfold potential mass
  constructor <;> rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro B hB
  · have H:=(fresh_value k r B cs x y hne hy).1
    by_cases hx:x∈B <;> by_cases hyy:y∈B <;> simpa [hx,hyy] using H
  · have H:=(fresh_value k r B cs x y hne hy).2
    by_cases hx:x∈B <;> by_cases hyy:y∈B <;> simpa [hx,hyy] using H

theorem partition_mass {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (x y : Key m) :
    potential k r cs=mass k r cs (fun B=>x∈B ∧ y∈B)+
      mass k r cs (fun B=>x∉B ∧ y∉B)+mass k r cs (fun B=>x∈B ∧ y∉B)+
      mass k r cs (fun B=>x∉B ∧ y∈B) := by
  classical
  unfold potential mass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro B hB
  by_cases hx:x∈B <;> by_cases hy:y∈B <;> simp [hx,hy]

#print axioms potential_branches
#print axioms fresh_potential
#print axioms partition_mass
end MatchingCount.WeightedLower

