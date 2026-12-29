/- UNCOMPILED candidate. Ordered reduced matching lemma, independent of
graphs, matching extraction and outside shared pairs. Every actual
virtual chord is represented only in the current matching, not a global
simultaneously usable collection. No search or finite enumeration. -/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

namespace LovaszMin.ReducedIntervalMate
open Classical
noncomputable section

def parity {n : Nat} (x : Fin n) : Nat := x.val % 2

def inside {n : Nat} (i j x : Fin n) : Prop := i.val<x.val ∧ x.val<j.val

def pathStep {n : Nat} (x y : Fin n) : Prop :=
  x.val+1=y.val ∨ y.val+1=x.val

structure ReducedMate (n : Nat) (s : Fin n) where
  mate : Fin n→Fin n
  retained : ∀ x≠s,mate x≠s
  involutive : ∀ x≠s,mate (mate x)=x
  noFixed : ∀ x≠s,mate x≠x
  stepOrSame : ∀ x≠s,pathStep x (mate x) ∨ parity x=parity (mate x)
  noninterlace : ∀ a b i j,
    a.val<b.val → i.val<j.val → mate a=b → mate i=j →
    parity a=parity b → parity i=parity j → parity a≠parity i →
    ¬((a.val<i.val ∧ i.val<b.val ∧ b.val<j.val) ∨
      (i.val<a.val ∧ a.val<j.val ∧ j.val<b.val))

def chord {n : Nat} {s : Fin n} (M : ReducedMate n s) (i j : Fin n) : Prop :=
  i≠s ∧ i.val<j.val ∧ M.mate i=j ∧ parity i=parity j

def opposite {n : Nat} (s i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x=>x≠s ∧ inside i j x ∧ parity x≠parity i)

def same {n : Nat} (s i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x=>x≠s ∧ inside i j x ∧ parity x=parity i)

/-- Opposite-parity interior points cannot be matched outside the
interval: a path edge could reach only an occupied endpoint, and an
outward same-parity chord would interlace the given chord. -/
theorem opposite_interior_closed {n : Nat} {s : Fin n} (M : ReducedMate n s)
    {i j x : Fin n} (hc : chord M i j) (hx : x∈opposite s i j) :
    M.mate x≠s ∧ inside i j (M.mate x) := by
  obtain ⟨his,hij,hmij,hpar⟩ := hc
  have hjs : j≠s := hmij ▸ M.retained i his
  obtain ⟨hxs,hxi,hxp⟩ := (Finset.mem_filter.mp hx).2
  let y := M.mate x
  have hys : y≠s := M.retained x hxs
  have hyx : M.mate y=x := M.involutive x hxs
  have hmji : M.mate j=i := by
    have hi := M.involutive i his
    rwa [hmij] at hi
  have hyi : y≠i := by
    intro he
    have h := hyx
    rw [he,hmij] at h
    unfold inside at hxi
    exact (show j≠x by omega) h
  have hyj : y≠j := by
    intro he
    have h := hyx
    rw [he,hmji] at h
    unfold inside at hxi
    exact (show i≠x by omega) h
  refine ⟨hys,?_⟩
  unfold inside at hxi ⊢
  by_contra hn
  have hleft : y.val<i.val ∨ j.val<y.val := by
    have hi' : y.val≠i.val := fun h=>hyi (Fin.ext h)
    have hj' : y.val≠j.val := fun h=>hyj (Fin.ext h)
    omega
  have hypar : parity x=parity y := by
    rcases M.stepOrSame x hxs with h|h
    · unfold pathStep at h
      rcases hleft with hl|hr <;> omega
    · exact h
  rcases hleft with hl|hr
  · exact M.noninterlace y x i j (by omega) hij hyx hmij hypar.symm hpar
      (fun h=>hxp (hypar.trans h)) (Or.inl ⟨hl,hxi.1,hxi.2⟩)
  · exact M.noninterlace x y i j (by omega) hij rfl hmij hypar hpar hxp
      (Or.inr ⟨hxi.1,hxi.2,hr⟩)

/-- Whenever there are more opposite-parity than same-parity retained
interior points, the actual mate involution forces a strictly shorter
opposite-parity internal chord. This is the finite-cardinality pigeonhole
step; parity cardinal arithmetic is separate. -/
theorem shorter_from_surplus {n : Nat} {s : Fin n} (M : ReducedMate n s)
    {i j : Fin n} (hc : chord M i j)
    (hsur : (same s i j).card < (opposite s i j).card) :
    ∃ a b : Fin n,chord M a b ∧ inside i j a ∧ inside i j b ∧ parity a≠parity i := by
  by_contra hn
  have hmaps : (opposite s i j).image M.mate ⊆ same s i j := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have ⟨hys,hyi⟩ := opposite_interior_closed M hc hx
    obtain ⟨hxs,hxi,hxp⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hys,hyi,?_⟩
    by_contra hyp
    have hEq : parity x=parity (M.mate x) := by
      have h0 : parity x<2 := Nat.mod_lt _ (by decide)
      have h1 : parity (M.mate x)<2 := Nat.mod_lt _ (by decide)
      have h2 : parity i<2 := Nat.mod_lt _ (by decide)
      omega
    have hd : x.val≠(M.mate x).val := fun he=>M.noFixed x hxs (Fin.ext he.symm)
    by_cases hlt : x.val<(M.mate x).val
    · exact hn ⟨x,M.mate x,⟨hxs,hlt,rfl,hEq⟩,hxi,hyi,hxp⟩
    · exact hn ⟨M.mate x,x,⟨hys,by omega,M.involutive x hxs,hEq.symm⟩,
        hyi,hxi,hyp⟩
  have hinj : Set.InjOn M.mate (opposite s i j : Set (Fin n)) := by
    intro a ha b hb he
    have has := ((Finset.mem_filter.mp ha).2).1
    have hbs := ((Finset.mem_filter.mp hb).2).1
    exact (M.involutive a has).symm.trans ((congrArg M.mate he).trans (M.involutive b hbs))
  have hcard := Finset.card_le_card hmaps
  rw [Finset.card_image_of_injOn hinj] at hcard
  omega

/-- No used chord can avoid the deleted root if the corresponding
interval parity surplus has been established. Proof by shortest length.
The assumption is solely the simple parity arithmetic of the line,
not a graph-theoretic or matching assertion. -/
theorem no_nonspanning_of_surplus {n : Nat} {s : Fin n} (M : ReducedMate n s)
    (hpar : ∀ i j,chord M i j→¬inside i j s→
      (same s i j).card < (opposite s i j).card) :
    ∀ i j,chord M i j→inside i j s := by
  have aux : ∀ d,∀ i j : Fin n,j.val-i.val=d→chord M i j→¬inside i j s→False := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hlen hc hn
      obtain ⟨a,b,hab,ha,hb,_⟩ := shorter_from_surplus M hc (hpar i j hc hn)
      have hshort : b.val-a.val<d := by
        unfold inside at ha hb
        omega
      have hn' : ¬inside a b s := by
        intro hs
        apply hn
        unfold inside at ha hb hs ⊢
        omega
      exact ih _ hshort a b rfl hab hn'
  intro i j hc
  by_contra hn
  exact aux _ i j rfl hc hn

/-- Once all chords span the omitted point and a same-parity deletion
gives the +2 surplus, a shortest chord cannot share parity with s.
A later separate lemma supplies existence of a chord for odd s. -/
theorem shortest_opposite {n : Nat} {s : Fin n} (M : ReducedMate n s)
    (hpar : ∀ i j,chord M i j→inside i j s→parity i=parity s→
      (same s i j).card < (opposite s i j).card)
    {i j : Fin n} (hc : chord M i j) (hspan : inside i j s)
    (hmin : ∀ a b,chord M a b→j.val-i.val≤b.val-a.val) :
    parity i≠parity s := by
  intro he
  obtain ⟨a,b,hab,ha,hb,_⟩ := shorter_from_surplus M hc (hpar i j hc hspan he)
  have hh := hmin a b hab
  unfold inside at ha hb
  omega

end
end LovaszMin.ReducedIntervalMate