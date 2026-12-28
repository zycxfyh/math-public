import LovaszBipartiteRankMin
import Mathlib.Data.Fintype.Sum

namespace LovaszMin.BipartiteLower
open Classical Relation BipartitePairing BipartiteFlip BipartiteStructure
open BipartiteDegrees BipartiteRankMin LovaszBipartiteTreeCount
noncomputable section

abbrev Vertices {A : Type*} (r : A) := A ⊕ Away r

def color {A : Type*} {r : A} : Vertices r → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

def leftPoint {A : Type*} {r : A} (a : A) : Left (@color A r) := ⟨Sum.inl a,rfl⟩

def rightPoint {A : Type*} {r : A} (b : Away r) : Right (@color A r) := ⟨Sum.inr b,rfl⟩

def leftEquiv {A : Type*} (r : A) : A ≃ Left (@color A r) :=
  Equiv.ofBijective leftPoint ⟨fun _ _ h => Sum.inl.inj (congrArg (fun x : Left (@color A r) => x.val) h),by
    rintro ⟨(a|b),h⟩
    · exact ⟨a,rfl⟩
    · exact False.elim (Bool.noConfusion h)⟩

def rightEquiv {A : Type*} (r : A) : Away r ≃ Right (@color A r) :=
  Equiv.ofBijective rightPoint ⟨fun _ _ h => Sum.inr.inj (congrArg (fun x : Right (@color A r) => x.val) h),by
    rintro ⟨(a|b),h⟩
    · exact False.elim (Bool.noConfusion h)
    · exact ⟨b,rfl⟩⟩

def reference {A : Type*} (r : A) : Away (leftEquiv r r) ≃ Right (@color A r) :=
  ((leftEquiv r).subtypeEquiv (fun a => by simp)).symm.trans (rightEquiv r)

def parentRel {A : Type*} [DecidableEq A] (S : Finset A) (r : A) (p : A→A) (a b : A) : Prop :=
  b ∈ S.erase r ∧ p b = a

theorem parent_reaches {A : Type*} [DecidableEq A] (S : Finset A) (r : A)
    (p : A→A) (rank : A→Nat)
    (hp : ∀ u∈S.erase r,p u∈S ∧ rank (p u)<rank u) :
    ∀ v∈S, ReflTransGen (parentRel S r p) r v := by
  have go : ∀ n, ∀ v∈S, rank v≤n → ReflTransGen (parentRel S r p) r v := by
    intro n
    induction n with
    | zero =>
      intro v hv hrv
      by_cases h : v=r
      · rw [h]
      · have hh := hp v (Finset.mem_erase.mpr ⟨h,hv⟩)
        exact False.elim (by omega)
    | succ n ih =>
      intro v hv hrv
      by_cases h : v=r
      · rw [h]
      · have hh := hp v (Finset.mem_erase.mpr ⟨h,hv⟩)
        exact (ih (p v) hh.1 (by omega)).tail ⟨Finset.mem_erase.mpr ⟨h,hv⟩,rfl⟩
  intro v hv
  exact go (rank v) v hv le_rfl

theorem parent_leaf_cover {A : Type*} [Fintype A] (S X : Finset A) (r : A)
    (p : A→A) (rank : A→Nat)
    (hp : ∀ u∈S.erase r,p u∈S ∧ rank (p u)<rank u)
    (hmark : ∀ v∈S, childDegree S r p v=0 → v∈X)
    (a b : A) (he : parentRel S r p a b) :
    ∃ s ∈ X, ReflTransGen (parentRel S r p) b s := by
  classical
  let T := parentRel S r p
  have hRank : ∀ u v, T u v → rank u < rank v := by
    intro u v h
    have hh := (hp v h.1).2
    rwa [h.2] at hh
  obtain ⟨s,hs,hl⟩ := ranked_reaches_leaf T rank hRank b
  have hmem : s ∈ S := by
    induction hs with
    | refl => exact (Finset.mem_erase.mp he.1).2
    | tail _ he' _ => exact (Finset.mem_erase.mp he'.1).2
  have hz : childDegree S r p s = 0 := by
    by_contra hn
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    exact hl v (Finset.mem_filter.mp hv)
  exact ⟨s,hmark s hmem hz,hs⟩

/-- The constructed expansion realizes the exact high count of any finite
ranked parent family, with all deletion and edge-minimal tests genuine. -/
theorem parent_family_witness {A : Type*} [Fintype A]
    (S X : Finset A) (r : A) (p : A→A) (rank : A→Nat)
    (hr : r∈S) (hrX : r∈X) (hXS : X⊆S)
    (hp : ∀ u∈S.erase r,p u∈S ∧ rank (p u)<rank u)
    (hmark : ∀ v∈S, childDegree S r p v=0 → v∈X) :
    ∃ G : SimpleGraph (Vertices r), ∃ roots : X → Vertices r,
      Function.Injective roots ∧ NativeBipartite G ∧
      (∀ i, ∃ M : G.Subgraph,
        M.verts = (↑({roots i} : Finset (Vertices r)) : Set (Vertices r))ᶜ ∧ M.IsMatching) ∧
      (∀ a b, G.Adj a b → ∃ i,
        ¬∃ M : (nativeRemove G a b).Subgraph,
          M.verts = (↑({roots i} : Finset (Vertices r)) : Set (Vertices r))ᶜ ∧ M.IsMatching) ∧
      (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card =
        (highSet S r (childDegree S r p)).card := by
  classical
  let l := leftEquiv r
  let c := @color A r
  let R := l r
  let e0 := reference r
  let T (u v : Left c) := parentRel S r p (l.symm u) (l.symm v)
  let rk (u : Left c) := rank (l.symm u)
  let G := selectGraph c R e0 T
  let rs (i : X) := l i.val
  let roots (i : X) := (rs i).val
  have hno (u : Left c) : ¬T u R := by
    intro h
    have hh := h.1
    simp [R] at hh
  have hRank : ∀ u v, T u v → rk u < rk v := by
    intro u v h
    have hh := (hp _ h.1).2
    change rank (l.symm u) < rank (l.symm v)
    rwa [h.2] at hh
  have hpar : ∀ u v w, T u w → T v w → u = v := by
    intro u v w hu hv
    exact l.symm.injective (hu.2.symm.trans hv.2)
  have hs (i : X) : ReflTransGen T R (rs i) := by
    have hh := parent_reaches S r p rank hp i.val (hXS i.property)
    exact ReflTransGen.lift l (fun x y he => by
      change parentRel S r p (l.symm (l x)) (l.symm (l y))
      simpa using he) _ _ hh
  have hcover : ∀ u v, T u v → ∃ i, ReflTransGen T v (rs i) := by
    intro u v h
    obtain ⟨s,hs,hh⟩ := parent_leaf_cover S X r p rank hp hmark (l.symm u) (l.symm v) h
    refine ⟨⟨s,hs⟩,?_⟩
    have he := ReflTransGen.lift (p := T) l (fun x y he => by
      change parentRel S r p (l.symm (l x)) (l.symm (l y))
      simpa using he) _ _ hh
    change ReflTransGen T (l (l.symm v)) (l s) at he
    rwa [l.apply_symm_apply] at he
  have hdeg (a : A) : nativeDegree G (Sum.inl a) =
      childDegree S r p a + (if a=r then 0 else 1) := by
    have hh := selected_left_degree e0 T
      (fun _ h => Nat.lt_irrefl _ (hRank _ _ h)) hno (l a)
    have heq : (outSet T (l a)).image l.symm = (S.erase r).filter (fun v => p v=a) := by
      ext v
      simp only [Finset.mem_image,outSet,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨u,hu,rfl⟩
        simpa [T,parentRel] using hu
      · intro h
        refine ⟨l v,?_ ,by simp⟩
        simpa [T,parentRel] using h
    have hcard := congrArg Finset.card heq
    rw [Finset.card_image_of_injective _ l.symm.injective] at hcard
    change (outSet T (l a)).card = childDegree S r p a at hcard
    rw [hcard] at hh
    by_cases ha : a=r
    · have he : l a=R := congrArg l ha
      rw [ite_eq_left ha]
      rw [ite_eq_left he] at hh
      exact hh
    · have he : l a≠R := fun h => ha (l.injective h)
      rw [ite_eq_right ha]
      rw [ite_eq_right he] at hh
      exact hh
  have hcount : (Finset.univ.filter (fun v : Vertices r => 3 ≤ nativeDegree G v)).card =
      (highSet S r (childDegree S r p)).card := by
    let F := highSet S r (childDegree S r p)
    have heq : Finset.univ.filter (fun v : Vertices r => 3 ≤ nativeDegree G v) =
        F.image (fun a => Sum.inl a) := by
      ext v
      cases v with
      | inr b =>
        have hh := selected_right_degree_le_two e0 T hpar (rightEquiv r b)
        change nativeDegree G (Sum.inr b) ≤ 2 at hh
        simp [Nat.not_le_of_gt (show nativeDegree G (Sum.inr b) < 3 by omega)]
      | inl a =>
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Sum.inl.injEq]
        rw [hdeg]
        constructor
        · intro h
          have hn : 0 < childDegree S r p a := by split at h <;> omega
          obtain ⟨u,hu⟩ := Finset.card_pos.mp hn
          obtain ⟨hu,he⟩ := Finset.mem_filter.mp hu
          have ha : a∈S := he ▸ (hp u hu).1
          refine ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,rfl⟩
          unfold High
          by_cases hr' : a=r
          · rw [ite_eq_left hr'] at h ⊢; omega
          · rw [ite_eq_right hr'] at h ⊢; omega
        · rintro ⟨b,hb,rfl⟩
          have hh := (Finset.mem_filter.mp hb).2
          unfold High at hh
          by_cases hr' : b=r
          · rw [ite_eq_left hr'] at hh ⊢; omega
          · rw [ite_eq_right hr'] at hh ⊢; omega
    rw [heq,Finset.card_image_of_injective _ Sum.inl_injective]
  refine ⟨G,roots,?_,⟨c,selected_cross e0 T⟩,?_,?_,?_⟩
  · intro a b h
    exact Subtype.ext (Sum.inl.inj h)
  · intro i
    exact (nativePerfect_iff_subgraphMatching _ _).mp
      (selected_perfect_of_reach e0 T rk hRank (hs i))
  · intro a b h
    obtain ⟨i,hi⟩ := expansion_minimal e0 T rk hRank hno hpar rs ⟨r,hrX⟩ rfl hcover a b h
    exact ⟨i,fun hh => hi ((nativePerfect_iff_subgraphMatching _ _).mpr hh)⟩
  · simpa only [nativeDegree_eq_mathlib] using hcount

theorem vertices_card {A : Type*} [Fintype A] (r : A) :
    Fintype.card (Vertices r) = 2*Fintype.card A-1 := by
  classical
  let : Nonempty A := ⟨r⟩
  have hn : Fintype.card A ≠ 0 := Fintype.card_ne_zero
  rw [Fintype.card_sum]
  have hh : Fintype.card (Away r) = Fintype.card A-1 := by
    rw [Fintype.card_subtype_compl (fun v : A => v=r)]
    simp
  rw [hh]
  omega

#print axioms parent_reaches
#print axioms parent_family_witness
#print axioms vertices_card
end
end LovaszMin.BipartiteLower
