/- STATIC CANDIDATE, not compiled. Original FC meaning on native Digraph:
   https://raw.githubusercontent.com/google-deepmind/formal-conjectures/b6fe7d859c0423d83266ac31f855021101e0bb55/FormalConjectures/Other/ChudnovskySeymourSullivan.lean
   IsFree L62–64, IsAcyclic L67. Upstream statement source Apache-2.0.
   This is an explicit finite witness bridge, not a new graph framework. -/
import FCSullivanLocalEdges
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Nat.Find
namespace FCSullivanGraph
open FCSullivanLocal
variable {V : Type*}

/-- Literal FC no short closed directed walks, on native Digraph. -/
def OriginalFree (G : Digraph V) (m : Nat) : Prop :=
  ∀ (n : Nat) (p : Fin (n+1) → V), n < m →
    (∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) →
    ¬ G.Adj (p (Fin.last n)) (p 0)

/-- A finite walk of exactly n edges; values of p outside [0,n] are unused. -/
def WalkLen (G : Digraph V) (n : Nat) (a b : V) : Prop :=
  ∃ p : Nat → V, p 0 = a ∧ p n = b ∧ ∀ i < n, G.Adj (p i) (p (i+1))

theorem walk_refl (G : Digraph V) (a : V) : WalkLen G 0 a a :=
  ⟨fun _ => a, rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

theorem walk_snoc {G : Digraph V} {n : Nat} {a b c : V}
    (h : WalkLen G n a b) (he : G.Adj b c) : WalkLen G (n+1) a c := by
  obtain ⟨p,h0,hn,hs⟩ := h
  have hnot : ¬ n+1 ≤ n := by omega
  refine ⟨fun i => if i ≤ n then p i else c, by simp [h0], by simp [hnot], ?_⟩
  intro i hi
  by_cases hil : i < n
  · have hi0 : i ≤ n := by omega
    have hi1 : i+1 ≤ n := by omega
    simpa only [if_pos hi0, if_pos hi1] using hs i hil
  · have hie : i = n := by omega
    subst i
    simpa [hnot,hn] using he

theorem walk_cons {G : Digraph V} {n : Nat} {a b c : V}
    (he : G.Adj a b) (h : WalkLen G n b c) : WalkLen G (n+1) a c := by
  obtain ⟨p,h0,hn,hs⟩ := h
  refine ⟨fun i => if i = 0 then a else p (i-1), by simp, by simp [hn], ?_⟩
  intro i hi
  by_cases hzero : i = 0
  · subst i
    simpa [h0] using he
  · have hsucc : i+1 ≠ 0 := by omega
    have hip : i-1 < n := by omega
    have hsub : i-1+1 = i := by omega
    simpa only [if_neg hzero, if_neg hsucc, Nat.add_sub_cancel, hsub] using hs (i-1) hip

theorem walk_reaches {G : Digraph V} {n : Nat} {a b : V} (h : WalkLen G n a b) :
    Relation.ReflTransGen G.Adj a b := by
  obtain ⟨p,h0,hn,hs⟩ := h
  have hr : ∀ k ≤ n, Relation.ReflTransGen G.Adj (p 0) (p k) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).tail (hs k (by omega))
  simpa only [h0,hn] using hr n (Nat.le_refl n)

theorem positive_walk_reaches {G : Digraph V} {n : Nat} {a b : V}
    (hnpos : 0 < n) (h : WalkLen G n a b) : Relation.TransGen G.Adj a b := by
  obtain ⟨p,h0,hn,hs⟩ := h
  have hr : ∀ k, k+1 ≤ n → Relation.TransGen G.Adj (p 0) (p (k+1)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact .single (hs 0 (by omega))
    | succ k ih =>
      intro hk
      exact (ih (by omega)).tail (hs (k+1) (by omega))
  have he : n-1+1 = n := by omega
  have h := hr (n-1) (by omega)
  rw [he,h0,hn] at h
  exact h

theorem transGen_walk {G : Digraph V} {a b : V} (h : Relation.TransGen G.Adj a b) :
    ∃ n : Nat, 0 < n ∧ WalkLen G n a b := by
  induction h with
  | single he => exact ⟨1, by omega, walk_snoc (walk_refl G _) he⟩
  | tail _ he ih =>
    obtain ⟨n,hn,hp⟩ := ih
    exact ⟨n+1,by omega,walk_snoc hp he⟩

theorem original_free_iff_no_positive_closed_walk (G : Digraph V) (m : Nat) :
    OriginalFree G m ↔ ∀ n, 0 < n → n ≤ m → ∀ a, ¬ WalkLen G n a a := by
  constructor
  · intro hf n hpos hnm a hw
    obtain ⟨p,h0,hn,hs⟩ := hw
    have hl : n-1+1 = n := by omega
    have hbad := hf (n-1) (fun i : Fin (n-1+1) => p i.val) (by omega)
      (fun i => hs i.val (by have hi := i.isLt; omega))
    apply hbad
    change G.Adj (p (n-1)) (p 0)
    have hlast := hs (n-1) (by omega)
    rw [hl,hn,← h0] at hlast
    exact hlast
  · intro hf n p hn hp hclose
    let q : Nat → V := fun i => if hi : i < n+1 then p ⟨i,hi⟩ else p 0
    apply hf (n+1) (by omega) (by omega) (p 0)
    refine ⟨q,by simp [q],by simp [q],?_⟩
    intro i hi
    by_cases hil : i < n
    · have h0 : i < n+1 := by omega
      have h1 : i+1 < n+1 := by omega
      simpa [q,h0,h1] using hp ⟨i,hil⟩
    · have he : i = n := by omega
      subst i
      simpa [q,Fin.last] using hclose

/-- The minimum is over all positive closed walks in the given digraph,
    not merely arbitrary cycles from a search or a supplied minimum certificate. -/
def ShortestClosed (G : Digraph V) (L : Nat) : Prop :=
  (0 < L ∧ ∃ a, WalkLen G L a a) ∧
    ∀ n, 0 < n → (∃ a, WalkLen G n a a) → L ≤ n

theorem shortest_closed_exists {G : Digraph V}
    (h : ∃ a, Relation.TransGen G.Adj a a) :
    ∃ L, ShortestClosed G L := by
  classical
  obtain ⟨a,ha⟩ := h
  obtain ⟨n,hn,hw⟩ := transGen_walk ha
  have hex : ∃ n, 0 < n ∧ ∃ a, WalkLen G n a a := ⟨n,hn,a,hw⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro k hk hwk
  exact Nat.find_min' hex ⟨hk,hwk⟩

theorem shortest_length_gt {G : Digraph V} {m L : Nat}
    (hf : OriginalFree G m) (h : ShortestClosed G L) : m < L := by
  by_contra hb
  obtain ⟨hpos,a,hw⟩ := h.1
  exact (original_free_iff_no_positive_closed_walk G m).mp hf L hpos (by omega) a hw

end FCSullivanGraph
