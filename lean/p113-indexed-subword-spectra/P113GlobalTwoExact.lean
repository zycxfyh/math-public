import P113GlobalOrderTwo
import P113ModTwoTriple

/-! Candidate only: all positive arities and positive moduli for the original
degree-two global symmetry on B_h, h≥3. Core proof objects unchanged. -/
namespace P113Ternary
open OriginalBh

theorem short_deck_injective {A:Type*} [DecidableEq A]
    {N:ℕ} (hN:2≤N) (u v:List A) (h₁:u.length≤2) (h₂:u.length=v.length)
    (h:∀ p:List A,p.length≤2→
      (u.sublistsLen p.length).count p%N=(v.sublistsLen p.length).count p%N) :
    u=v := by
  have hc:=h u h₁
  rw [List.sublistsLen_length,h₂,List.sublistsLen_length] at hc
  by_contra he
  simp [List.count_cons,he,Ne.symm he,Nat.mod_eq_of_lt (by omega : 1<N)] at hc

def threeBasic : Tm 3 := .op (.var 0) (.var 1) (.var 2)

theorem basic_global_three {A:Type*} [DecidableEq A] (m:A→A→A→A) (o:A)
    (hL:∀ a b,m a a b=b) (hR:∀ a b,m a b b=a)
    {N:ℕ} (hN:N=2 ∨ 4≤N) : GlobalModSym threeBasic m o 2 N := by
  intro u v hu hv hd
  obtain ⟨a,b,c,rfl⟩ := P113ModTwoTriple.triple_of_length u hu
  obtain ⟨d,e,f,rfl⟩ := P113ModTwoTriple.triple_of_length v hv
  change m a b c=m d e f
  exact P113ModTwoTriple.maltsev_triple_good_modulus m hL hR
    a b c d e f hN hd

theorem Tm.eval_constant {r:ℕ} {A:Type*} (t:Tm r) (m:A→A→A→A)
    (hm:∀ a,m a a a=a) (a:A) : t.eval m (fun _=>a)=a := by
  induction t with
  | var i => rfl
  | op x y z hx hy hz =>
    simp only [Tm.eval,hx,hy,hz,hm]

theorem Tm.eval_replicate {r:ℕ} {A:Type*} (t:Tm r) (m:A→A→A→A)
    (hm:∀ a,m a a a=a) (o a:A) : t.evalList m o (List.replicate r a)=a := by
  unfold Tm.evalList
  have hh:(fun i:Fin r=>(List.replicate r a)[i.val]?.getD o)=(fun _=>a) := by
    funext i
    simp [List.getElem?_replicate,i.isLt]
  rw [hh,t.eval_constant m hm a]

theorem no_mod_one {r:ℕ} {A:Type*} [DecidableEq A] (t:Tm r)
    (m:A→A→A→A) (hm:∀ a,m a a a=a) (o a b:A) (hab:a≠b) :
    ¬GlobalModSym t m o 2 1 := by
  intro h
  have he:=h (List.replicate r a) (List.replicate r b)
    (by simp) (by simp) (by intro p hp; rw [Nat.mod_one,Nat.mod_one])
  rw [t.eval_replicate m hm o a,t.eval_replicate m hm o b] at he
  exact hab he

theorem constant_three_deck_mod_three {A:Type*} [DecidableEq A] (a b:A) :
    ∀ p:List A,p.length≤2→
      ((List.replicate 3 a).sublistsLen p.length).count p%3 =
        ((List.replicate 3 b).sublistsLen p.length).count p%3 := by
  intro p hp
  cases p with
  | nil => simp
  | cons x p =>
    cases p with
    | nil =>
      by_cases ha:a=x <;> by_cases hb:b=x <;>
        simp [List.replicate_succ,List.sublistsLen_succ_cons,List.count_cons,
          ha,hb,eq_comm]
    | cons y p =>
      cases p with
      | nil =>
        change (List.replicate 3 ([a,a] : List A)).count [x,y]%3 =
          (List.replicate 3 ([b,b] : List A)).count [x,y]%3
        rw [List.count_replicate,List.count_replicate]
        split_ifs <;> decide
      | cons z p => simp at hp <;> omega

theorem no_three_mod_three {A:Type*} [DecidableEq A] (t:Tm 3)
    (m:A→A→A→A) (hm:∀ a,m a a a=a) (o a b:A) (hab:a≠b) :
    ¬GlobalModSym t m o 2 3 := by
  intro h
  have he:=h (List.replicate 3 a) (List.replicate 3 b)
    (by simp) (by simp) (constant_three_deck_mod_three a b)
  rw [t.eval_replicate m hm o a,t.eval_replicate m hm o b] at he
  exact hab he

theorem original_nontrivial {h:ℕ} (hh:3≤h) :
    (eO : B h)≠(0,fun _=>1) := by
  intro he
  have hv:=congrFun (congrArg Prod.snd he) (⟨0,by omega⟩ : Fin h)
  exact (by decide : (0:ZMod 2)≠1) hv

/-- Positive arity and positive modulus exact existence spectrum. -/
theorem original_global_order_two_exact {h r N:ℕ} (hh:3≤h)
    (hr:1≤r) (hN:1≤N) :
    (∃ t:Tm r,GlobalModSym t (@OriginalBh.m h) (eO:B h) 2 N) ↔
    (r≤2 ∧ 2≤N) ∨ (r=3 ∧ (N=2 ∨ 4≤N)) := by
  constructor
  · rintro ⟨t,ht⟩
    have hM:∀ a:B h,m a a a=a := fun a=>maltsev_left a a
    have hpos:2≤N := by
      by_contra hn
      have he:N=1 := by omega
      subst N
      exact no_mod_one t m hM eO eO (0,fun _=>1)
        (original_nontrivial hh) ht
    by_cases hs:r≤2
    · exact Or.inl ⟨hs,hpos⟩
    have h3:r=3 := by
      by_contra hn
      exact original_order2_onset_four hh (by omega) t ht
    subst r
    have hnot:N≠3 := by
      intro he
      subst N
      exact no_three_mod_three t m hM eO eO (0,fun _=>1)
        (original_nontrivial hh) ht
    right
    exact ⟨rfl,by omega⟩
  · rintro (⟨hs,hn⟩|⟨he,hn⟩)
    · refine ⟨.var ⟨0,by omega⟩,?_⟩
      intro u v hu hv hd
      have heuv:=short_deck_injective hn u v (by omega) (by omega) hd
      rw [heuv]
    · subst r
      exact ⟨threeBasic,basic_global_three m eO maltsev_left
        (fun a b=>maltsev_right b a) hn⟩

#print axioms basic_global_three
#print axioms no_three_mod_three
#print axioms original_global_order_two_exact
end P113Ternary
