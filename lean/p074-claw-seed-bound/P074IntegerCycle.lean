/- Classical direct cycle correction, UNCOMPILED. Consumes the actual previously
   qualified P074 cyclic inverse lemmas, no new cycle enumeration. -/
import P074IntegerRounding
import P074RimAbsorb
import Mathlib.Combinatorics.SimpleGraph.Acyclic
namespace P074
open Finset SimpleGraph
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

/-- The actual graph of nonintegral (modulo three) correction positions. -/
def fractionalGraph (x : IntAssignment V) (hx : IntSkew x) : SimpleGraph V where
  Adj v w := Fractional (x v w)
  symm.symm := by
    intro v w h
    rw [fractional_iff_cast] at h ⊢
    rw [hx v w,Int.cast_neg]
    exact neg_ne_zero.mpr h
  loopless.irrefl := by
    intro v h
    have hh := hx v v
    have hz : x v v=0 := by omega
    exact h (by simp [hz])

/-- A nonempty modular circulation cannot have a one-neighbor
   vertex. A longest path in an acyclic finite graph has such an endpoint.
   Thus the actual support contains a simple cycle. -/
theorem fractional_has_cycle (x : IntAssignment V) (hx : IntSkew x)
    (hmod : ∀ v,(intDiv x v : Three)=0)
    (hNE : (fractionalPairs x).Nonempty) :
    ∃ v : V,∃ p : (fractionalGraph x hx).Walk v v,p.IsCycle := by
  classical
  let H := fractionalGraph x hx
  obtain ⟨⟨v,w⟩,hvw⟩ := hNE
  have hadj : H.Adj v w := (Finset.mem_filter.mp hvw).2
  letI : Nonempty V := ⟨v⟩
  by_contra! hn
  have hac : H.IsAcyclic := by
    intro u p hp
    exact hn u p hp
  obtain ⟨a,b,p,hp,hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length H
  have hlen : 0<p.length := by
    have h := hmax v w hadj.toWalk (Walk.IsPath.of_adj hadj)
    have hp1 : 1≤p.length := by simpa using h
    omega
  have hnil : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr hlen
  have ha : H.Adj a p.snd := p.adj_snd hnil
  have hunique : ∀ y,H.Adj a y → y=p.snd := by
    intro y hy
    have hmem : y∈p.support := by
      by_contra hnot
      have h := hmax y b (p.cons hy.symm) (hp.cons hnot)
      rw [Walk.length_cons] at h
      omega
    exact hac.eq_snd_of_adj_start hp hy hmem
  have hnonzero : (x a p.snd : Three)≠0 := (fractional_iff_cast _).mp ha
  have hsum : (∑ y : V,(x a y : Three))=(x a p.snd : Three) := by
    apply Finset.sum_eq_single (p.snd)
    · intro y hy hne
      by_contra hh
      exact hne (hunique y ((fractional_iff_cast _).mpr hh))
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hzero : (∑ y : V,(x a y : Three))=0 := by
    rw [←Int.cast_sum]
    exact hmod a
  exact hnonzero (hsum.symm.trans hzero)

/-- The directed edge indicator sum of a genuine indexed simple cycle. -/
noncomputable def cycleForward {n : ℕ} (hn : 0<n) (e : Fin n ↪ V)
    (v w : V) : ℤ :=
  ∑ i : Fin n, if e i=v ∧ e (succCyclic hn i)=w then (1:ℤ) else 0

theorem cycleForward_value {n : ℕ} (hn : 0<n) (e : Fin n ↪ V)
    (v w : V) :
    cycleForward hn e v w=0 ∨ cycleForward hn e v w=1 := by
  classical
  unfold cycleForward
  by_cases h:∃ i,e i=v ∧ e (succCyclic hn i)=w
  · obtain ⟨i,hi,hj⟩ := h
    right
    rw [Finset.sum_eq_single i]
    · simp [hi,hj]
    · intro j _ hne
      have hjv : e j≠v := fun he=>hne (e.injective (he.trans hi.symm))
      simp [hjv]
    · simp
  · left
    apply Finset.sum_eq_zero
    intro i _
    have hh : ¬(e i=v ∧ e (succCyclic hn i)=w) := fun he=>h ⟨i,he⟩
    simp [hh]

/-- Unit integral circulation directly on actual consecutive graph edges.
   No extra support is filled (chords of the cycle are irrelevant). -/
theorem cycle_unit_circulation (G : SimpleGraph V) {a : V} (p : G.Walk a a)
    (hp : p.IsCycle) :
    ∃ c : IntAssignment V,IntSkew c ∧ (∀ v,intDiv c v=0) ∧
      (∀ v w,-1≤c v w ∧ c v w≤1) ∧
      (∀ v w,c v w≠0 → G.Adj v w) ∧ ∃ v w,c v w≠0 := by
  classical
  have h3 : 3≤p.length := hp.three_le_length
  have hn : 0<p.length := by omega
  let e : Fin p.length ↪ V :=
    ⟨fun i=>p.getVert i.val,by
      intro i j h
      apply Fin.ext
      exact hp.getVert_injOn' (by change i.val≤p.length-1; have := i.isLt; omega)
        (by change j.val≤p.length-1; have := j.isLt; omega) h⟩
  have hsucc : ∀ i : Fin p.length,G.Adj (e i) (e (succCyclic hn i)) := by
    intro i
    have he := (p.toSubgraph_adj_getVert i.isLt).adj_sub
    have hh : e (succCyclic hn i)=p.getVert (i.val+1) := by
      change p.getVert (if i.val+1=p.length then 0 else i.val+1)=_
      by_cases hi:i.val+1=p.length
      · simp [hi,p.getVert_zero,p.getVert_length]
      · simp [hi]
    exact hh.symm ▸ he
  let F := cycleForward hn e
  let c : IntAssignment V := fun v w=>F v w-F w v
  refine ⟨c,?_,?_,?_,?_,?_⟩
  · intro v w
    change F w v-F v w=-(F v w-F w v)
    ring
  · intro v
    have hrow : (∑ w : V,F v w)=∑ i : Fin p.length,if e i=v then (1:ℤ) else 0 := by
      unfold F cycleForward
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h:e i=v <;> simp [h]
    have hcol : (∑ w : V,F w v)=∑ i : Fin p.length,if e (succCyclic hn i)=v then (1:ℤ) else 0 := by
      unfold F cycleForward
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h:e (succCyclic hn i)=v <;> simp [h]
    let E : Fin p.length ≃ Fin p.length :=
      ⟨succCyclic hn,predCyclic hn,pred_succCyclic hn,succ_predCyclic hn⟩
    have hperm : (∑ i : Fin p.length,if e (succCyclic hn i)=v then (1:ℤ) else 0)=
        ∑ i : Fin p.length,if e i=v then (1:ℤ) else 0 :=
      E.sum_comp (fun i=>if e i=v then (1:ℤ) else 0)
    change (∑ w : V,(F v w-F w v))=0
    rw [Finset.sum_sub_distrib,hrow,hcol,hperm,sub_self]
  · intro v w
    rcases cycleForward_value hn e v w with hv|hv <;>
      rcases cycleForward_value hn e w v with hw|hw <;>
      change -1≤F v w-F w v ∧ F v w-F w v≤1 <;>
      change F v w=_ at hv <;> change F w v=_ at hw <;> omega
  · intro v w h
    by_contra hna
    have hz : F v w=0 := by
      unfold F cycleForward
      apply Finset.sum_eq_zero
      intro i _
      have hh : ¬(e i=v ∧ e (succCyclic hn i)=w) :=
        fun he=>hna (by simpa only [he.1,he.2] using hsucc i)
      simp [hh]
    have hz' : F w v=0 := by
      unfold F cycleForward
      apply Finset.sum_eq_zero
      intro i _
      have hh : ¬(e i=w ∧ e (succCyclic hn i)=v) :=
        fun he=>hna (by simpa only [he.1,he.2] using (hsucc i).symm)
      simp [hh]
    exact h (by change F v w-F w v=0; rw [hz,hz',sub_self])
  · let i : Fin p.length := ⟨0,hn⟩
    let j := succCyclic hn i
    have h1 : F (e i) (e j)=1 := by
      unfold F cycleForward
      rw [Finset.sum_eq_single i]
      · simp [j]
      · intro k _ hne
        have hh : e k≠e i := fun he=>hne (e.injective he)
        simp [hh]
      · simp
    have h0 : F (e j) (e i)=0 := by
      unfold F cycleForward
      apply Finset.sum_eq_zero
      intro k _
      have hh : ¬(e k=e j ∧ e (succCyclic hn k)=e i) := by
        intro he
        have hk : k=j := e.injective he.1
        have hs : succCyclic hn k=i := e.injective he.2
        have hsj : succCyclic hn j=i := (congrArg (succCyclic hn) hk).symm.trans hs
        have hj : j=predCyclic hn i := by
          simpa only [pred_succCyclic hn] using congrArg (predCyclic hn) hsj
        exact predCyclic_ne_succ hn h3 i hj.symm
      rw [if_neg hh]
    refine ⟨e i,e j,?_⟩
    change F (e i) (e j)-F (e j) (e i)≠0
    rw [h1,h0]; decide

theorem fractional_unit_correction (x : IntAssignment V) (hx : IntSkew x)
    (hmod : ∀ v,(intDiv x v : Three)=0)
    (hNE : (fractionalPairs x).Nonempty) :
    ∃ c : IntAssignment V,IntSkew c ∧ (∀ v,intDiv c v=0) ∧
      (∀ v w,-1≤c v w ∧ c v w≤1) ∧
      (∀ v w,c v w≠0 → Fractional (x v w)) ∧ ∃ v w,c v w≠0 := by
  obtain ⟨v,p,hp⟩ := fractional_has_cycle x hx hmod hNE
  exact cycle_unit_circulation (fractionalGraph x hx) p hp

#print axioms fractional_has_cycle
#print axioms cycle_unit_circulation
#print axioms fractional_unit_correction
end P074
