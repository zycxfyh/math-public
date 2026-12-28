import MatchExactZeroCount
namespace MatchingCount.RankTwo.AnnZero.ExactCandidate

-- Move the selected label up to rank c, shifting intervening ranks right.
def promoteVal (v c x : Nat) : Nat := if x=v then c else if c≤x ∧ x<v then x+1 else x

def promote {m : Nat} (p : Order m) (v : Key m) (c : Nat) (hc : c≤(p v).val) (x : Key m) : Key m :=
  ⟨promoteVal (p v).val c (p x).val,by
    have hv:=(p v).isLt
    have hx:=(p x).isLt
    unfold promoteVal
    split_ifs <;> omega⟩

theorem promote_inj {m : Nat} (p : Order m) (hi : Function.Injective p) (v : Key m) (c : Nat) (hc : c≤(p v).val) :
    Function.Injective (promote p v c hc) := by
  intro a b h
  apply hi
  apply Fin.ext
  have he:=congrArg Fin.val h
  change promoteVal (p v).val c (p a).val = promoteVal (p v).val c (p b).val at he
  unfold promoteVal at he
  split_ifs at he <;> omega

theorem promote_pos {m : Nat} (p : Order m) (v : Key m) (c : Nat) (hc : c≤(p v).val) :
    (promote p v c hc v).val=c := by simp [promote,promoteVal]

theorem promote_below {m : Nat} (p : Order m) (v : Key m) (c : Nat) (hc : c≤(p v).val) (a : Key m)
    (ha : (p a).val<c) : promote p v c hc a=p a := by
  apply Fin.ext
  change promoteVal (p v).val c (p a).val=(p a).val
  unfold promoteVal
  split_ifs <;> omega

theorem promote_flip {m : Nat} (p : Order m) (hi : Function.Injective p) (v : Key m) (c : Nat) (hc : c≤(p v).val)
    (a b : Key m) (hab : p a<p b) (h : ¬promote p v c hc a<promote p v c hc b) : b=v ∧ c≤(p a).val := by
  change (p a).val<(p b).val at hab
  change ¬promoteVal (p v).val c (p a).val<promoteVal (p v).val c (p b).val at h
  have hh : (p b).val=(p v).val ∧ c≤(p a).val := by
    unfold promoteVal at h
    split_ifs at h <;> omega
  exact ⟨hi (Fin.ext hh.1),hh.2⟩

def Undefeated {m : Nat} (edges : State m) (r : Key m) : Prop := ∀ e∈edges, e.2≠r

def OnlyPred {m : Nat} (edges : State m) (r c : Key m) : Prop := ∀ e∈edges, e.2=c → e.1=r

theorem promote_root_respects {m : Nat} (p : Order m) (hi : Function.Injective p) (edges : State m)
    (hp : Respects p edges) (r : Key m) (hr : Undefeated edges r) :
    Respects (promote p r 0 (by omega)) edges := by
  intro e he
  by_contra hb
  have hf:=promote_flip p hi r 0 (by omega) e.1 e.2 (hp e he) hb
  exact hr e he hf.1

-- Legal total-order completion with r first and c second. It uses a
-- rank permutation of an existing compatible total order, not an external
-- topological solver or oracle.
theorem legal_clean_completion {m : Nat} (hm : 2≤m) (p : Order m) (hi : Function.Injective p)
    (edges : State m) (hp : Respects p edges) (r c : Key m)
    (hr : Undefeated edges r) (hc : OnlyPred edges r c) (hne : pairOf r≠pairOf c) :
    ∃ q : Order m, Legal (target (by omega : 0<m)) (some 0) q ∧ Respects q edges ∧ q c=target (by omega : 0<m) := by
  let p0:=promote p r 0 (by omega)
  have h0i : Function.Injective p0 := promote_inj p hi r 0 _
  have hr0 : (p0 r).val=0 := promote_pos p r 0 _
  have h0 := promote_root_respects p hi edges hp r hr
  have hrc : r≠c := fun h => hne (congrArg pairOf h)
  have hcv : 1≤(p0 c).val := by
    by_contra hn
    have hval : (p0 c).val=0 := by omega
    exact hrc (h0i (Fin.ext (hr0.trans hval.symm)))
  let q:=promote p0 c 1 hcv
  have qi:Function.Injective q:=promote_inj p0 h0i c 1 hcv
  have qc:(q c).val=1:=promote_pos p0 c 1 hcv
  have qr:(q r).val=0:=by unfold q; rw [promote_below p0 c 1 hcv r (by omega : (p0 r).val<1),hr0]
  have hq : Respects q edges := by
    intro e he
    by_contra hb
    have hf:=promote_flip p0 h0i c 1 hcv e.1 e.2 (h0 e he) hb
    have he1:=hc e he hf.1
    have hh:=hf.2
    rw [he1,hr0] at hh
    omega
  exact ⟨q,zero_count (by omega) q qi r c qr qc hne,hq,Fin.ext qc⟩

theorem legal_roots_two_answers {m : Nat} (hm : 2≤m) (p : Order m) (hi : Function.Injective p)
    (edges : State m) (hp : Respects p edges) (r c : Key m)
    (hr : Undefeated edges r) (hc : Undefeated edges c) (hne : pairOf r≠pairOf c) :
    (∃ q, Legal (target (by omega : 0<m)) (some 0) q ∧ Respects q edges ∧ q c=target (by omega : 0<m)) ∧
    (∃ q, Legal (target (by omega : 0<m)) (some 0) q ∧ Respects q edges ∧ q r=target (by omega : 0<m)) := by
  refine ⟨legal_clean_completion hm p hi edges hp r c hr (fun e he h => False.elim (hc e he h)) hne,
    legal_clean_completion hm p hi edges hp c r hc (fun e he h => False.elim (hr e he h)) (Ne.symm hne)⟩
#print axioms legal_clean_completion
#print axioms legal_roots_two_answers
end MatchingCount.RankTwo.AnnZero.ExactCandidate
