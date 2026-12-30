import P113TermCoefficients
import P113SmallArity
import P113TernaryUpper
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.ZMod.Basic

/-! Actual indexed-deck symmetry on the whole algebra, transported to the
ternary test words. Candidate; no claim of native qualification. -/
namespace P113Ternary

theorem deck_map {A B : Type*} (f : A → B) (w : List A) (n : ℕ) :
    (w.map f).sublistsLen n=(w.sublistsLen n).map (List.map f) := by
  induction w generalizing n with
  | nil => cases n <;> simp
  | cons a w ih =>
    cases n with
    | zero => simp
    | succ n => simp [List.sublistsLen_succ_cons,ih,List.map_map,Function.comp_def]

theorem sym_deck_map {A : Type*} [DecidableEq A] (f : Letter → A)
    {k : ℕ} {w : List Letter} (h : Sym k w)
    (p : List A) (hp : p.length≤k) :
    ((w.map f).sublistsLen p.length).count p =
    (((flip w).map f).sublistsLen p.length).count p := by
  have hperm : (w.sublistsLen p.length).Perm ((flip w).sublistsLen p.length) := by
    apply List.perm_iff_count.mpr
    intro z
    by_cases hz:z.length=p.length
    · rw [←hz]
      exact (sym_native_iff _ _).mp h z (by omega)
    · have h₁ : z∉w.sublistsLen p.length :=
        fun hm=>hz (List.length_of_sublistsLen hm)
      have h₂ : z∉(flip w).sublistsLen p.length :=
        fun hm=>hz (List.length_of_sublistsLen hm)
      rw [List.count_eq_zero.mpr h₁,List.count_eq_zero.mpr h₂]
  rw [deck_map,deck_map]
  exact (List.perm_iff_count.mp (hperm.map (List.map f))) p

theorem getD_map {A B : Type*} (f : A→B) (w : List A) (i : ℕ) (a : A) :
    ((w.map f)[i]?).getD (f a)=f (w[i]?.getD a) := by
  induction w generalizing i with
  | nil => simp
  | cons b w ih => cases i <;> simp [ih]

/-- All hypotheses are overt; the concrete B_h construction will satisfy
them, without assuming term linearity or a field structure on A. -/
structure ProjectionModel (A : Type*) (q : ℕ) where
  m : A → A → A → A
  sigma : A → A
  pi : A → ZMod q
  pick : Letter → A
  pi_m : ∀ x y z, pi (m x y z)=pi x-pi y+pi z
  commutes : ∀ x y z,m (sigma x) (sigma y) (sigma z)=sigma (m x y z)
  fixed_zero : ∀ x,sigma x=x→pi x=0
  pi_pick : ∀ a,pi (pick a)=if a=Letter.o then 0 else 1
  pick_flip : ∀ a,pick (swap a)=sigma (pick a)

def Tm.evalList {r : ℕ} {A : Type*} (t : Tm r) (m : A→A→A→A)
    (o : A) (w : List A) : A := t.eval m (fun i=> w[i.val]?.getD o)

def GlobalModSym {r : ℕ} {A : Type*} [DecidableEq A] (t : Tm r)
    (m : A→A→A→A) (o : A) (k N : ℕ) : Prop :=
  ∀ u v : List A, u.length=r → v.length=r →
    (∀ p : List A,p.length≤k →
      ((u.sublistsLen p.length).count p)%N=((v.sublistsLen p.length).count p)%N) →
    t.evalList m o u=t.evalList m o v

def Tm.evalTest {r : ℕ} {A : Type*} {q : ℕ} (t : Tm r)
    (M : ProjectionModel A q) (w : List Letter) : A :=
  t.eval M.m (fun i=>M.pick (w[i.val]?.getD Letter.o))

theorem Tm.evalTest_eq_evalList {r q : ℕ} {A : Type*}
    (t : Tm r) (M : ProjectionModel A q) (w : List Letter) :
    t.evalTest M w=t.evalList M.m (M.pick Letter.o) (w.map M.pick) := by
  unfold Tm.evalTest Tm.evalList
  congr 1
  funext i
  exact (getD_map M.pick w i.val Letter.o).symm

theorem Tm.projection_test {r q : ℕ} {A : Type*} (t : Tm r)
    (M : ProjectionModel A q) (w : List Letter) :
    M.pi (t.evalTest M w)=(occupiedSum t.coeff 0 w : ZMod q) := by
  induction t with
  | var i =>
    simp only [Tm.evalTest,Tm.eval,Tm.coeff,M.pi_pick]
    have hh := occupied_indicator 0 i.val w
    simp only [Nat.zero_add] at hh
    rw [hh]
    split_ifs <;> simp
  | op a b c ha hb hc =>
    simp only [Tm.evalTest,Tm.eval,M.pi_m] at ha hb hc ⊢
    rw [ha,hb,hc,Tm.coeff,occupied_combination,Int.cast_add,Int.cast_sub]

theorem Tm.test_flip {r q : ℕ} {A : Type*} (t : Tm r)
    (M : ProjectionModel A q) (w : List Letter) :
    t.evalTest M (flip w)=M.sigma (t.evalTest M w) := by
  induction t with
  | var i =>
    simp only [Tm.evalTest,Tm.eval]
    unfold flip
    rw [show Letter.o=swap Letter.o by rfl,getD_map,M.pick_flip]
    rfl
  | op a b c ha hb hc =>
    simp only [Tm.evalTest,Tm.eval] at ha hb hc ⊢
    rw [ha,hb,hc,M.commutes]

/-- Actual global symmetry implies all ternary support-sum congruences. -/
theorem observations_from_global {r q d k N : ℕ} {A : Type*}
    [DecidableEq A] (t : Tm r) (M : ProjectionModel A q)
    (hd : (d:ℤ)∣(q:ℤ)) (h : GlobalModSym t M.m (M.pick Letter.o) k N) :
    ObservesAt k d r t.coeff := by
  intro w hw hs
  have he := h (w.map M.pick) ((flip w).map M.pick)
    (by simpa using hw) (by simpa using hw)
    (fun p hp => congrArg (fun a : ℕ=>a%N) (sym_deck_map M.pick hs p hp))
  rw [←t.evalTest_eq_evalList M w,←t.evalTest_eq_evalList M (flip w),t.test_flip M w] at he
  have hz := M.fixed_zero (t.evalTest M w) he.symm
  rw [t.projection_test] at hz
  have hq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz
  exact Int.emod_eq_zero_of_dvd (hd.trans hq)

theorem no_order1_term {r q N : ℕ} {A : Type*} [DecidableEq A]
    (M : ProjectionModel A q) (hq : (4:ℤ)∣(q:ℤ)) (hr : 2≤r) (t : Tm r) :
    ¬GlobalModSym t M.m (M.pick Letter.o) 1 N := by
  intro h
  have he := order_one_total_even hr (observations_from_global t M (d:=4) hq h)
  rw [t.coeff_sum] at he
  omega

theorem no_order2_term {r q N : ℕ} {A : Type*} [DecidableEq A]
    (M : ProjectionModel A q) (hq : (8:ℤ)∣(q:ℤ)) (hr : 6≤r ∨ r=4) (t : Tm r) :
    ¬GlobalModSym t M.m (M.pick Letter.o) 2 N := by
  intro h
  have ho := observations_from_global t M (d:=8) hq h
  have he : block t.coeff 0 r%2=0 := by
    rcases hr with hr|hr
    · exact order_two_total_even hr ho
    · subst r
      exact order_two_four_even ho
  rw [t.coeff_sum] at he
  omega

theorem no_order3_term {r q N : ℕ} {A : Type*} [DecidableEq A]
    (M : ProjectionModel A q) (hq : (8:ℤ)∣(q:ℤ)) (hr : 14≤r) (t : Tm r) :
    ¬GlobalModSym t M.m (M.pick Letter.o) 3 N := by
  intro h
  have ho : Observes r t.coeff := observations_from_global t M (d:=8) hq h
  have he := native_observation_even hr (fun w hw hs => ho w hw ((sym_native_iff 3 w).mpr hs))
  rw [t.coeff_sum] at he
  omega

end P113Ternary
