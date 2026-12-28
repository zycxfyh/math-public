/- UNCOMPILED. Finite first moment, using independent cyclic translations
   of a fixed 449-point parameter set instead of all w-subsets of each line.
   The sampling space is the finite type of functions Line → F, and no
   probability-analysis library or giant numerical enumeration is required. -/
import Height4AffineDraft
set_option autoImplicit false
open scoped BigOperators

namespace NCIHeight4.Counting
open NCIHeight4.Affine
noncomputable section
attribute [local instance] Classical.propDecidable
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def translation (s : F) : F ↪ F :=
  ⟨fun a => a+s, fun _ _ h => add_right_cancel h⟩

def marking (base : Finset F) (l : AffineLine F) (s : F) : Finset (F × F) :=
  (base.map (translation s)).map (parameter l)

theorem marking_card (base : Finset F) (l : AffineLine F) (s : F) :
    (marking base l s).card = base.card := by simp [marking]

theorem marking_on_line (base : Finset F) (l : AffineLine F) (s : F) :
    marking base l s ⊆ points l := by
  rw [points_as_map]
  exact Finset.map_subset_map.mpr (Finset.subset_univ _)

def coordinate (l : AffineLine F) (q : F × F) : F :=
  match l with
  | .vertical _ => q.2
  | .slope _ _ => q.1

theorem unparameter (l : AffineLine F) (a : F) :
    coordinate l (parameter l a) = a := by cases l <;> rfl

def possibleShift (base : Finset F) (l : AffineLine F) (q : F × F) : Finset F :=
  base.image (fun a => coordinate l q-a)

theorem mark_implies_shift (base : Finset F) (l : AffineLine F) (s : F) (q : F × F)
    (h : q ∈ marking base l s) : s ∈ possibleShift base l q := by
  obtain ⟨b,hb,hq⟩ := Finset.mem_map.mp h
  obtain ⟨a,ha,hab⟩ := Finset.mem_map.mp hb
  have hcoord := congrArg (coordinate l) hq
  rw [unparameter] at hcoord
  have he : a+s = coordinate l q := by
    rw [← hab] at hcoord
    exact hcoord
  exact Finset.mem_image.mpr ⟨a,ha,by rw [← he]; ring⟩

def trace (T : Finset (F × F)) (l : AffineLine F) := T ∩ points l

def shortLines (T : Finset (F × F)) : Finset (AffineLine F) :=
  Finset.univ.filter (fun l => 2 ≤ (trace T l).card ∧ (trace T l).card ≤ 47)

def hits (base : Finset F) (T : Finset (F × F)) (l : AffineLine F) : Finset F :=
  (trace T l).biUnion (possibleShift base l)

theorem hits_card (base : Finset F) (T : Finset (F × F)) (l : AffineLine F) :
    (hits base T l).card ≤ (trace T l).card * base.card := by
  classical
  calc
    _ ≤ ∑ q ∈ trace T l, (possibleShift base l q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ trace T l, base.card := by
      apply Finset.sum_le_sum
      intro q _
      exact Finset.card_image_le
    _ = _ := by simp

def allowed (base : Finset F) (T : Finset (F × F)) (l : AffineLine F) : Finset F :=
  if l ∈ shortLines T then hits base T l else Finset.univ

def Admissible (base : Finset F) (m : AffineLine F → F) (T : Finset (F × F)) : Prop :=
  ∀ l, 2 ≤ (trace T l).card → ∃ q ∈ trace T l, q ∈ marking base l (m l)

theorem admissible_implies_allowed (base : Finset F) (m : AffineLine F → F)
    (T : Finset (F × F)) (h : Admissible base m T) :
    ∀ l, m l ∈ allowed base T l := by
  intro l
  by_cases hs : l ∈ shortLines T
  · have ht : 2 ≤ (trace T l).card := (Finset.mem_filter.mp hs).2.1
    obtain ⟨q,hq,hm⟩ := h l ht
    rw [allowed, if_pos hs]
    exact Finset.mem_biUnion.mpr ⟨q,hq,mark_implies_shift base l (m l) q hm⟩
  · simp [allowed,hs]

theorem short_factor (base : Finset F) (T : Finset (F × F)) (l : AffineLine F)
    (hf : Fintype.card F=100003) (hb : base.card=449) (hs : l ∈ shortLines T) :
    4*(allowed base T l).card ≤ Fintype.card F := by
  have ht : (trace T l).card ≤ 47 := (Finset.mem_filter.mp hs).2.2
  have hc := hits_card base T l
  rw [hb] at hc
  rw [allowed, if_pos hs,hf]
  omega

/-- Native finite dependent function type computes the exact number of
    coordinatewise allowed choices of translations (no random assumptions). -/
def allowedEquiv (base : Finset F) (T : Finset (F × F)) :
    {m : AffineLine F → F // ∀ l, m l ∈ allowed base T l} ≃
      ((l : AffineLine F) → {s : F // s ∈ allowed base T l}) where
  toFun m l := ⟨m.val l,m.property l⟩
  invFun m := ⟨fun l => (m l).val,fun l => (m l).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem allowed_card_exact (base : Finset F) (T : Finset (F × F)) :
    Fintype.card {m : AffineLine F → F // ∀ l, m l ∈ allowed base T l} =
      ∏ l, (allowed base T l).card := by
  classical
  rw [Fintype.card_congr (allowedEquiv base T), Fintype.card_pi]
  simp

/-- The product inequality converts the rowwise 1/4 bound into a global
    counting inequality without evaluating any giant integer. -/
theorem product_bound {L : Type} [Fintype L] [DecidableEq L]
    (S : Finset L) (a : L → Nat) (p : Nat)
    (hS : ∀ l ∈ S, 4*a l ≤ p)
    (hO : ∀ l ∉ S, a l ≤ p) :
    4^S.card * (∏ l, a l) ≤ p ^ Fintype.card L := by
  classical
  let w : L → Nat := fun l => if l ∈ S then 4 else 1
  have hw : (∏ l, w l) = 4^S.card := by
    calc
      _ = ∏ l ∈ S, (4 : Nat) := by
        simp [w, Finset.prod_ite_mem_eq]
      _ = _ := by simp
  rw [← hw, ← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _l : L, p := by
      apply Finset.prod_le_prod'
      intro l _
      by_cases hl : l ∈ S
      · simpa [w,hl] using hS l hl
      · simpa [w,hl] using hO l hl
    _ = _ := by simp

theorem allowed_global_bound (base : Finset F) (T : Finset (F × F))
    (hf : Fintype.card F=100003) (hb : base.card=449) :
    4^(shortLines T).card *
      Fintype.card {m : AffineLine F → F // ∀ l, m l ∈ allowed base T l} ≤
      Fintype.card (AffineLine F → F) := by
  classical
  rw [allowed_card_exact,Fintype.card_fun]
  exact product_bound (shortLines T) (fun l => (allowed base T l).card)
    (Fintype.card F) (short_factor base T · hf hb) (by
      intro l h
      simp [allowed,h])

/-- Exact finite first moment: if each bad event takes at most 1/scale of
    the nonempty ambient space and there are fewer than scale events, their
    union cannot cover all choices. This is entirely a cardinal argument. -/
theorem finite_first_moment {I M : Type} [Fintype I] [Fintype M] [Nonempty M]
    (Bad : I → M → Prop) (scale : Nat)
    (small : Fintype.card I < scale)
    (bound : ∀ i, scale * Fintype.card {m : M // Bad i m} ≤ Fintype.card M) :
    ∃ m : M, ∀ i, ¬ Bad i m := by
  classical
  by_contra h
  push_neg at h
  let S : I → Finset M := fun i => Finset.univ.filter (Bad i)
  have eq : (Finset.univ : Finset I).biUnion S = (Finset.univ : Finset M) := by
    ext m
    simp [S,h m]
  have cardle : Fintype.card M ≤ ∑ i, (S i).card := by
    simpa [eq] using
      (show ((Finset.univ : Finset I).biUnion S).card ≤
        ∑ i, (S i).card from Finset.card_biUnion_le)
  have hs : ∀ i, (S i).card = Fintype.card {m : M // Bad i m} := by
    intro i
    let e : (S i : Type) ≃ {m : M // Bad i m} := {
      toFun := fun x => ⟨x.val,(Finset.mem_filter.mp x.property).2⟩
      invFun := fun x => ⟨x.val,by simp [S,x.property]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    simpa using Fintype.card_congr e
  have allbad : scale * Fintype.card M ≤ Fintype.card I * Fintype.card M := by
    calc
      _ ≤ scale * (∑ i, (S i).card) := Nat.mul_le_mul_left _ cardle
      _ = ∑ i, scale*(S i).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _i : I, Fintype.card M := by
        apply Finset.sum_le_sum
        intro i _
        rw [hs i]
        exact bound i
      _ = _ := by simp
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right small Fintype.card_pos)) allbad

/-- Fixed numerical slack recorded as tiny integer comparisons; the final
    power inequalities are symbolic, not 20-million-bit reductions. -/
theorem fixed_slack :
    4*47*449 < 100003 ∧
    100*100003*12 < (100003+1)^2 ∧
    34*(4*100003)+19 < 2*(100*100003) := by norm_num

/-- All medium-size candidates belong to the union of native cardinality
    slices. Bound the number without generating them. -/
theorem small_set_count {X : Type} [Fintype X] [DecidableEq X]
    (K : Nat) (hn : 1 ≤ Fintype.card X) :
    Fintype.card {T : Finset X // T.card ≤ K} ≤
      (K+1)*(Fintype.card X)^K := by
  classical
  let slices : Finset (Finset X) :=
    (Finset.range (K+1)).biUnion (fun k => (Finset.univ : Finset X).powersetCard k)
  have hm : ∀ T : Finset X, T ∈ slices ↔ T.card ≤ K := by
    intro T
    simp only [slices, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨k,hk,_,hcard⟩
      omega
    · intro h
      exact ⟨T.card,by omega,Finset.subset_univ _,rfl⟩
  let eqv : {T : Finset X // T.card ≤ K} ≃ (slices : Type) := {
    toFun := fun T => ⟨T.val,(hm T.val).mpr T.property⟩
    invFun := fun T => ⟨T.val,(hm T.val).mp T.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have cardeq : Fintype.card {T : Finset X // T.card ≤ K} = slices.card := by
    simpa using Fintype.card_congr eqv
  rw [cardeq]
  calc
    _ ≤ ∑ k ∈ Finset.range (K+1), ((Finset.univ : Finset X).powersetCard k).card := by
      unfold slices
      exact Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (K+1), (Fintype.card X)^K := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.card_powersetCard, Finset.card_univ]
      have h1 := Nat.choose_le_pow (Fintype.card X) k
      have hk' : k ≤ K := by simpa using (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      exact h1.trans (Nat.pow_le_pow_right hn hk')
    _ = _ := by simp

/-- All exponents remain bound variables in the kernel proof. The final
    fixed numerical comparisons supply hypotheses without reducing powers
    of exponent 400012 or 10000300. -/
theorem fewer_candidates_than_scale {X : Type} [Fintype X] [DecidableEq X]
    (lo K E a b : Nat) (hp : 1 ≤ Fintype.card X)
    (h1 : K+1 ≤ (2:Nat)^a) (h2 : Fintype.card X ≤ (2:Nat)^b)
    (h3 : a+b*K < 2*E) :
    Fintype.card {T : Finset X // lo ≤ T.card ∧ T.card ≤ K} < 4^E := by
  classical
  let e : {T : Finset X // lo ≤ T.card ∧ T.card ≤ K} →
      {T : Finset X // T.card ≤ K} := fun T => ⟨T.val,T.property.2⟩
  have hinj : Function.Injective e := by
    intro u v h
    exact Subtype.ext (congrArg (fun z : {T : Finset X // T.card ≤ K} => z.val) h)
  have hc := Fintype.card_le_of_injective e hinj
  have hb := small_set_count (X:=X) K hp
  calc
    _ ≤ (K+1)*(Fintype.card X)^K := hc.trans hb
    _ ≤ (2:Nat)^a*((2:Nat)^b)^K :=
      Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 _)
    _ = (2:Nat)^(a+b*K) := by rw [← pow_mul, ← pow_add]
    _ < (2:Nat)^(2*E) := Nat.pow_lt_pow_right (by decide) h3
    _ = 4^E := by rw [pow_mul, show (2:Nat)^2=4 by decide]

/-- Native finite sets avoid repeated definitional unfolding of Fintype
    instances on subtypes of enormous function spaces. -/
theorem finite_first_moment_finset {I M : Type} [DecidableEq I] [DecidableEq M]
    (Is : Finset I) (Ms : Finset M) (Bad : I → Finset M) (scale : Nat)
    (small : Is.card < scale) (nonzero : 0 < Ms.card)
    (bound : ∀ i∈Is, scale*(Bad i).card ≤ Ms.card) :
    ∃ m∈Ms, ∀ i∈Is, m∉Bad i := by
  classical
  by_contra h
  push_neg at h
  have sub : Ms ⊆ Is.biUnion Bad := by
    intro m hm
    obtain ⟨i,hi,hb⟩ := h m hm
    exact Finset.mem_biUnion.mpr ⟨i,hi,hb⟩
  have cardle := (Finset.card_le_card sub).trans
    (show (Is.biUnion Bad).card ≤ ∑ i∈Is,(Bad i).card from Finset.card_biUnion_le)
  have allbad : scale*Ms.card ≤ Is.card*Ms.card := by
    calc
      _ ≤ scale*(∑ i∈Is,(Bad i).card) := Nat.mul_le_mul_left _ cardle
      _ = ∑ i∈Is,scale*(Bad i).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _i∈Is,Ms.card := Finset.sum_le_sum bound
      _ = _ := by simp
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right small nonzero)) allbad

def mediumCandidates (lo hi : Nat) : Finset (Finset (F × F)) :=
  Finset.univ.filter (fun T => lo≤T.card ∧ T.card≤hi)

theorem medium_card_eq (lo hi : Nat) :
    (mediumCandidates (F:=F) lo hi).card =
      Fintype.card {T : Finset (F × F) // lo≤T.card ∧ T.card≤hi} := by
  classical
  let e : (mediumCandidates (F:=F) lo hi : Type) ≃
      {T : Finset (F × F) // lo≤T.card ∧ T.card≤hi} := {
    toFun := fun T => ⟨T.val,(Finset.mem_filter.mp T.property).2⟩
    invFun := fun T => ⟨T.val,by simp [mediumCandidates,T.property]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

def badMarkings (base : Finset F) (T : Finset (F × F)) : Finset (AffineLine F → F) :=
  Finset.univ.filter (fun m => ∀ l, m l ∈ allowed base T l)

theorem bad_card_eq (base : Finset F) (T : Finset (F × F)) :
    (badMarkings base T).card =
      Fintype.card {m : AffineLine F → F // ∀ l, m l∈allowed base T l} := by
  classical
  let e : (badMarkings base T : Type) ≃
      {m : AffineLine F → F // ∀ l, m l∈allowed base T l} := {
    toFun := fun m => ⟨m.val,(Finset.mem_filter.mp m.property).2⟩
    invFun := fun m => ⟨m.val,by simp [badMarkings,m.property]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem bad_marking_bound (hf : Fintype.card F=100003) (base : Finset F)
    (hb : base.card=449) (T : Finset (F × F)) (E : Nat)
    (hs : E ≤ (shortLines T).card) :
    4^E*(badMarkings base T).card ≤ Fintype.card (AffineLine F → F) := by
  rw [bad_card_eq]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<4) hs)).trans
    (allowed_global_bound base T hf hb)

theorem good_marking_of_short_lines (hf : Fintype.card F=100003)
    (base : Finset F) (hb : base.card=449) (lo hi E : Nat)
    (few : Fintype.card {T : Finset (F × F) // lo≤T.card ∧ T.card≤hi} < 4^E)
    (many : ∀ T : Finset (F × F), lo≤T.card → T.card≤hi →
      E≤(shortLines T).card) :
    ∃ m : AffineLine F → F, ∀ T : Finset (F × F),
      lo≤T.card → T.card≤hi → ¬ Admissible base m T := by
  classical
  have hfew : (mediumCandidates (F:=F) lo hi).card < 4^E := by rw [medium_card_eq]; exact few
  have bound : ∀ T∈mediumCandidates (F:=F) lo hi,
     4^E*(badMarkings base T).card ≤ (Finset.univ : Finset (AffineLine F → F)).card := by
    intro T hT
    have hT' : lo≤T.card ∧ T.card≤hi := (Finset.mem_filter.mp hT).2
    rw [Finset.card_univ]
    exact bad_marking_bound hf base hb T E (many T hT'.1 hT'.2)
  obtain ⟨m,_,hm⟩ := finite_first_moment_finset (mediumCandidates (F:=F) lo hi)
    (Finset.univ : Finset (AffineLine F → F)) (badMarkings base) (4^E) hfew
    (Finset.card_pos.mpr ⟨fun _=>0,Finset.mem_univ _⟩) bound
  refine ⟨m,?_⟩
  intro T hlow hhigh hadm
  apply hm T (by simp [mediumCandidates,hlow,hhigh])
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,admissible_implies_allowed base m T hadm⟩

end
end NCIHeight4.Counting
