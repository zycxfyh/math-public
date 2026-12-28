import MatchExactZeroCompletion
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

def SecondPossible {m : Nat} (hm : 2≤m) (edges : State m) (x : Key m) : Prop :=
  ∃ q : Order m, Legal (target (by omega : 0<m)) (some 0) q ∧ Respects q edges ∧ q x=target (by omega : 0<m)

def Ambiguous {m : Nat} (hm : 2≤m) (edges : State m) : Prop :=
  ∃ a b : Key m, a≠b ∧ SecondPossible hm edges a ∧ SecondPossible hm edges b

-- These are the quantitative/output obligations of a short adversarial
-- prefix. The state-producer is separately responsible for establishing
-- weights, first-child sets, cleanliness, and this exhaustive trichotomy.
inductive PrefixCertificate {m : Nat} (edges : State m) (C : Nat) : Prop where
  | different (r s : Key m) : Undefeated edges r → Undefeated edges s → pairOf r≠pairOf s → PrefixCertificate edges C
  | single (r : Key m) (d e : Nat) (clean : Finset (Key m)) :
      Undefeated edges r → 2*m≤2^d → C=2*m-1+e → d≤clean.card+e+1 →
      (∀ x∈clean, OnlyPred edges r x ∧ pairOf r≠pairOf x) → PrefixCertificate edges C
  | mates (a b u v e : Nat) (clean : Finset (Key m)) (owner : Key m→Key m) :
      0<a → 0<b → a+b=2*m → a≤2^u → b≤2^v → C=2*m-2+e → u+v≤clean.card+e →
      (∀ x∈clean, Undefeated edges (owner x) ∧ OnlyPred edges (owner x) x ∧ pairOf (owner x)≠pairOf x) → PrefixCertificate edges C

-- No DAG search in this consumer theorem. It constructs actual legal orders
-- from an existing compatible ranking and the first-two certificates.
theorem short_ambiguous {m L C : Nat} (hm : 2≤m) (hL : LeastExponent (2*m) L)
    (hshort : C<2*m+L-3) (p : Order m) (hi : Function.Injective p) (edges : State m)
    (hp : Respects p edges) (h : PrefixCertificate edges C) : Ambiguous hm edges := by
  cases h with
  | different r s hr hs hne =>
    have both:=legal_roots_two_answers hm p hi edges hp r s hr hs hne
    exact ⟨r,s,fun he=>hne (congrArg pairOf he),both.2,both.1⟩
  | single r d e clean hr hw hC hc hall =>
    have hcard : 2≤clean.card := one_root_short hm hL hw hc (by omega)
    obtain ⟨a,ha,b,hb,hne⟩ := Finset.one_lt_card.mp (by omega : 1<clean.card)
    exact ⟨a,b,hne,legal_clean_completion hm p hi edges hp r a hr (hall a ha).1 (hall a ha).2,
      legal_clean_completion hm p hi edges hp r b hr (hall b hb).1 (hall b hb).2⟩
  | mates a b u v e clean owner ha hb hs hu hv hC hc hall =>
    have hcard : 2≤clean.card := mate_roots_short hm hL ha hb hs hu hv hc (by omega)
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (by omega : 1<clean.card)
    exact ⟨x,y,hne,legal_clean_completion hm p hi edges hp (owner x) x (hall x hx).1 (hall x hx).2.1 (hall x hx).2.2,
      legal_clean_completion hm p hi edges hp (owner y) y (hall y hy).1 (hall y hy).2.1 (hall y hy).2.2⟩

theorem ambiguous_leaf_impossible {m : Nat} (hm : 2≤m) (edges : State m) (ha : Ambiguous hm edges) (x : Key m) :
    ¬Correct (target (by omega : 0<m)) (some 0) edges (.leaf x) := by
  rintro hc
  obtain ⟨a,b,hne,pa,pb⟩ := ha
  obtain ⟨p,hp,hpe,hpa⟩ := pa
  obtain ⟨q,hq,hqe,hqb⟩ := pb
  have hpx:=hc p hp hpe
  have hqx:=hc q hq hqe
  change p x=target (by omega : 0<m) at hpx
  change q x=target (by omega : 0<m) at hqx
  exact hne ((hp.1 (hpa.trans hpx.symm)).trans (hq.1 (hqx.trans hqb.symm)))
#print axioms short_ambiguous
#print axioms ambiguous_leaf_impossible
end MatchingCount.RankTwo.AnnZero.ExactCandidate
