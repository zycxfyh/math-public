import MatchPairPrefixCount
namespace MatchingCount.PairPrefix
open DenseLeaf WeightedLower FullPair DenseMode

theorem suffix_bound {m : Nat} (k : Key m) (r : Nat) (cs : State m)
    (t : Tree m) (hc:Correct k (some r) cs t) (hp:0<potential k r cs) :
    ∃ p, Legal k (some r) p ∧ Respects p cs ∧ potential k r cs≤2^(actualCost p t) := by
  induction t generalizing cs with
  | leaf w =>
    have hf:=potential_pos_feasible k r cs hp
    have H:=leaf_potential_one k r cs w hc hf
    obtain ⟨B,p,hp,hs⟩:=hf
    exact ⟨p,hp.1,hs,by simp [H,actualCost]⟩
  | ask a b y n iy inn =>
    by_cases he:a=b
    · subst b
      obtain ⟨p,hp,hs,H⟩:=inn cs (child_self k r cs a y n hc) hp
      exact ⟨p,hp,hs,by
        simp [actualCost,pow_succ]
        omega⟩
    · rcases choose_generic k r cs a b he with H|H
      · obtain ⟨p,hp,hs,HV⟩:=iy ((a,b)::cs) (child_yes k r cs a b y n hc) (by omega)
        have Hdir:=hs (a,b) (by simp)
        refine ⟨p,hp,fun c hc=>hs c (by simp [hc]),?_⟩
        simp [actualCost,Hdir,pow_succ]
        omega
      · obtain ⟨p,hp,hs,HV⟩:=inn ((b,a)::cs) (child_no k r cs a b y n hc) (by omega)
        have Hdir:=hs (b,a) (by simp)
        refine ⟨p,hp,fun c hc=>hs c (by simp [hc]),?_⟩
        simp [actualCost,not_lt_of_ge Hdir.le,pow_succ]
        omega

-- A witnessed native initial path containing only distinct previously untouched pair comparisons.
inductive PairRun {m:Nat} : State m → Tree m → State m → Tree m → Nat → Prop
  | done (cs:State m) (t:Tree m) : PairRun cs t cs t 0
  | yes {cs cs':State m} {a b:Key m} {y n u:Tree m} {l:Nat}
      (hne:a≠b) (hp:pairOf a=pairOf b) (hf:pairOf a∉touched cs)
      (rest:PairRun ((a,b)::cs) y cs' u l) :
      PairRun cs (.ask a b y n) cs' u (l+1)
  | no {cs cs':State m} {a b:Key m} {y n u:Tree m} {l:Nat}
      (hne:a≠b) (hp:pairOf a=pairOf b) (hf:pairOf a∉touched cs)
      (rest:PairRun ((b,a)::cs) n cs' u l) :
      PairRun cs (.ask a b y n) cs' u (l+1)

theorem run_correct {m:Nat} (k:Key m) (r:Nat)
    {cs cs':State m} {t u:Tree m} {l:Nat}
    (h:PairRun cs t cs' u l) (hc:Correct k (some r) cs t) :
    Correct k (some r) cs' u := by
  induction h with
  | done => exact hc
  | yes _ _ _ _ ih => exact ih (child_yes k r _ _ _ _ _ hc)
  | no _ _ _ _ ih => exact ih (child_no k r _ _ _ _ _ hc)

theorem run_path {m:Nat} {cs cs':State m} {t u:Tree m} {l:Nat}
    (h:PairRun cs t cs' u l) (p:Order m) (hs:Respects p cs') :
    Respects p cs ∧ actualCost p t=l+actualCost p u := by
  induction h with
  | done => exact ⟨hs,by simp⟩
  | @yes cs cs1 a b y n u l _ _ _ _ ih =>
    obtain ⟨hr,H⟩:=ih hs
    have hd:=hr (a,b) (by simp)
    refine ⟨fun c hc=>hr c (by simp [hc]),?_⟩
    simp [actualCost,hd,H]
    omega
  | @no cs cs1 a b y n u l _ _ _ _ ih =>
    obtain ⟨hr,H⟩:=ih hs
    have hd:=hr (b,a) (by simp)
    refine ⟨fun c hc=>hr c (by simp [hc]),?_⟩
    simp [actualCost,not_lt_of_ge hd.le,H]
    omega

theorem restricted_full_pair_bound {m r s : Nat} (k:Key m)
    (hk:2*r+s=k.val+1) (hj:k.val+1≤m)
    (t u:Tree m) (cs:State m) (h:PairRun [] t cs u m)
    (hc:Correct k (some r) [] t) (hp:CompletePairs cs)
    (p:Order m) (hi:Function.Injective p) (hs:Respects p cs)
    (C:Nat) (hb:∀ q,Legal k (some r) q→actualCost q t≤C) :
    (m.choose r*(m-r).choose s)*2^(m+k.val-r)≤2^C := by
  have H:=prefix_potential_lower k hk cs p hp hi hs
  have hK:0<m.choose r*(m-r).choose s:=by
    apply Nat.mul_pos
    · exact Nat.choose_pos (by omega)
    · exact Nat.choose_pos (by omega)
  have hpos:0<potential k r cs:=lt_of_lt_of_le (Nat.mul_pos hK (by positivity)) H
  obtain ⟨q,hq,hqs,HV⟩:=suffix_bound k r cs u (run_correct k r h hc) hpos
  have Hcost: m+actualCost q u≤C:=by
    rw [←(run_path h q hqs).2]
    exact hb q hq
  have H2:=Nat.mul_le_mul_left (2^m) (H.trans HV)
  have hKr:k.val≥r:=by omega
  calc
    _ = 2^m*((m.choose r*(m-r).choose s)*2^(k.val-r)) := by
      have E:m+k.val-r=m+(k.val-r):=by omega
      rw [E,pow_add]
      ring
    _ ≤ 2^m*2^(actualCost q u) := H2
    _ = 2^(m+actualCost q u) := by rw [pow_add]
    _ ≤ 2^C := Nat.pow_le_pow_right (by decide) Hcost

#print axioms suffix_bound
#print axioms run_correct
#print axioms run_path
#print axioms restricted_full_pair_bound
end MatchingCount.PairPrefix
