/- Classical Tutte lifting: finite integer rounding core. UNCOMPILED.
   This module alone is conditional on a supported unit-circulation lemma;
   the graph-theoretic proof of that obligation is separate. -/
import P074FlowBoundary
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega

namespace P074
open Finset
open scoped BigOperators Classical
variable {V : Type*}

abbrev IntAssignment (V : Type*) := V→V→ℤ
def IntSkew (f : IntAssignment V) : Prop := ∀ v w,f w v = -f v w
def intDiv [Fintype V] (f : IntAssignment V) (v : V) : ℤ :=
  ∑ w : V,f v w

def BoxCell (p x : ℤ) : Prop :=
  (p=1 ∧ 0≤x ∧ x≤3) ∨ (p=-1 ∧ -3≤x ∧ x≤0) ∨ (p=0 ∧ x=0)

def InBox (p x : IntAssignment V) : Prop := ∀ v w,BoxCell (p v w) (x v w)

def Fractional (x : ℤ) : Prop := x%3≠0

theorem fractional_iff_cast (x : ℤ) : Fractional x ↔ (x : Three)≠0 := by
  unfold Fractional
  have he : ((x : Three)=0) ↔ x%3=0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.dvd_iff_emod_eq_zero]
    norm_num
  exact not_congr he.symm

theorem box_self (p : ℤ) (hp : -1≤p ∧ p≤1) : BoxCell p p := by
  unfold BoxCell
  omega

theorem box_move (p x c : ℤ) (hbox : BoxCell p x) (hc : -1≤c ∧ c≤1)
    (hfrac : c≠0 → Fractional x) :
    BoxCell p (x+c) ∧ (Fractional (x+c) → Fractional x) := by
  by_cases hz:c=0
  · subst c
    exact ⟨by simpa using hbox,by simp⟩
  · have hx := hfrac hz
    unfold Fractional at hx
    constructor
    · unfold BoxCell at hbox ⊢
      omega
    · intro _
      exact hfrac hz

theorem box_choice (p x c : ℤ) (hbox : BoxCell p x) (hc : -1≤c ∧ c≤1)
    (hn : c≠0) (hfrac : Fractional x) :
    ¬Fractional (x+c) ∨ ¬Fractional (x-c) := by
  unfold BoxCell at hbox
  unfold Fractional at hfrac ⊢
  omega

theorem box_finish (p x : ℤ) (hbox : BoxCell p x) (hround : ¬Fractional x) :
    (p-x=0 ↔ p=0) ∧ -2≤p-x ∧ p-x≤2 := by
  unfold BoxCell at hbox
  unfold Fractional at hround
  omega

noncomputable def fractionalPairs [Fintype V] (x : IntAssignment V) : Finset (V×V) :=
  Finset.univ.filter (fun e=>Fractional (x e.1 e.2))

/-- Finite rounding with a graph-dependent supported circulation supplied as
  a separate theorem. This genuinely preserves the original divergence. -/
theorem finite_rounding_of_unit_correction [Fintype V] (p : IntAssignment V)
    (hp : IntSkew p) (hpn : ∀ v w,-1≤p v w ∧ p v w≤1)
    (hcorrect : ∀ x : IntAssignment V,IntSkew x → InBox p x →
      (∀ v,intDiv x v=intDiv p v) → (fractionalPairs x).Nonempty →
      ∃ c : IntAssignment V,IntSkew c ∧ (∀ v,intDiv c v=0) ∧
        (∀ v w,-1≤c v w ∧ c v w≤1) ∧
        (∀ v w,c v w≠0 → Fractional (x v w)) ∧
        ∃ v w,c v w≠0) :
    ∃ f : IntAssignment V,IntSkew f ∧ (∀ v,intDiv f v=0) ∧
      (∀ v w,(f v w=0 ↔ p v w=0) ∧ -2≤f v w ∧ f v w≤2) := by
  classical
  let good : IntAssignment V→Prop := fun x=>IntSkew x ∧ InBox p x ∧
    ∀ v,intDiv x v=intDiv p v
  have hpGood : good p := ⟨hp,fun v w=>box_self _ (hpn v w),fun _=>rfl⟩
  let S := (Finset.range (Fintype.card (V×V)+1)).filter
    (fun n=>∃ x,good x ∧ (fractionalPairs x).card=n)
  have hS : S.Nonempty := by
    refine ⟨(fractionalPairs p).card,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,p,hpGood,rfl⟩⟩
    have hh := Finset.card_le_univ (fractionalPairs p)
    omega
  obtain ⟨n,hn,hmin⟩ := Finset.exists_min_image S (fun n=>n) hS
  obtain ⟨x,hx,hcard⟩ := (Finset.mem_filter.mp hn).2
  have hround : ∀ v w,¬Fractional (x v w) := by
    intro v w hf
    have hNE : (fractionalPairs x).Nonempty := ⟨(v,w),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
    obtain ⟨c,hcsk,hcdiv,hcb,hcf,a,b,hab⟩ := hcorrect x hx.1 hx.2.1 hx.2.2 hNE
    have hchoice := box_choice (p a b) (x a b) (c a b) (hx.2.1 a b) (hcb a b) hab (hcf a b hab)
    have make_smaller (z : IntAssignment V) (hzsk : IntSkew z)
        (hzdiv : ∀ v,intDiv z v=0)
        (hzb : ∀ v w,-1≤z v w ∧ z v w≤1)
        (hzf : ∀ v w,z v w≠0 → Fractional (x v w))
        (hgone : ¬Fractional (x a b+z a b)) : False := by
      let y : IntAssignment V := fun v w=>x v w+z v w
      have hy : good y := by
        refine ⟨?_,?_,?_⟩
        · intro v w
          change x w v+z w v=-(x v w+z v w)
          rw [hx.1 v w,hzsk v w]; ring
        · intro v w
          exact (box_move _ _ _ (hx.2.1 v w) (hzb v w) (hzf v w)).1
        · intro v
          change (∑ w : V,(x v w+z v w))=intDiv p v
          rw [Finset.sum_add_distrib]
          change intDiv x v+intDiv z v=intDiv p v
          rw [hx.2.2 v,hzdiv v,add_zero]
      have hsub : fractionalPairs y⊆fractionalPairs x := by
        intro e he
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        exact (box_move _ _ _ (hx.2.1 e.1 e.2) (hzb e.1 e.2) (hzf e.1 e.2)).2
          (Finset.mem_filter.mp he).2
      have habx : (a,b)∈fractionalPairs x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcf a b hab⟩
      have haby : (a,b)∉fractionalPairs y := fun h=>hgone (Finset.mem_filter.mp h).2
      have hlt : (fractionalPairs y).card<(fractionalPairs x).card := by
        apply lt_of_not_ge
        intro hge
        have he := Finset.eq_of_subset_of_card_le hsub hge
        exact haby (he.symm ▸ habx)
      have hin : (fractionalPairs y).card∈S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,y,hy,rfl⟩
        have h := Finset.card_le_univ (fractionalPairs y)
        omega
      have h := hmin _ hin
      change n≤(fractionalPairs y).card at h
      omega
    rcases hchoice with hplus|hminus
    · exact make_smaller c hcsk hcdiv hcb hcf hplus
    · apply make_smaller (fun v w=> -c v w)
      · intro v w; change -c w v= -(-c v w); rw [hcsk v w]
      · intro v
        change (∑ w : V,-c v w)=0
        rw [Finset.sum_neg_distrib]
        change -intDiv c v=0
        rw [hcdiv v,neg_zero]
      · intro v w; have hh := hcb v w; constructor <;> omega
      · intro v w hh; exact hcf v w (fun h=>hh (by simp [h]))
      · simpa only [sub_eq_add_neg] using hminus
  let f : IntAssignment V := fun v w=>p v w-x v w
  refine ⟨f,?_,?_,?_⟩
  · intro v w
    change p w v-x w v=-(p v w-x v w)
    rw [hp v w,hx.1 v w]; ring
  · intro v
    change (∑ w : V,(p v w-x v w))=0
    rw [Finset.sum_sub_distrib]
    change intDiv p v-intDiv x v=0
    rw [hx.2.2 v,sub_self]
  · intro v w
    exact box_finish _ _ (hx.2.1 v w) (hround v w)

#print axioms box_move
#print axioms box_choice
#print axioms box_finish
#print axioms finite_rounding_of_unit_correction
end P074
