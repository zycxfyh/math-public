/- UNCOMPILED: lean-native compact exclusion certificates for the existing
   13 completed support branches. No replay of the historical search.
   For the final coordinate, solve the exact linear equation rather than
   search a potentially large interval. For prior coordinates, use the
   proved Bernoulli cutoff and Mathlib minFac primality characterization. -/
import ZelinskyNineBranchesDraft
namespace Zelinsky.NineDraft

open Zelinsky

def NoTail (g r last P B : ℕ) : Prop :=
  ∀ qs : List ℕ, qs.length=r → PrimeTail last qs → Gap P B g qs → False

def primeOK (q : ℕ) : Bool := decide (2≤q ∧ q.minFac=q)

theorem primeOK_iff (q : ℕ) : primeOK q=true ↔ q.Prime := by
  simp only [primeOK,decide_eq_true_eq]
  exact Nat.prime_def_minFac.symm

/-- Exact candidate interval from the original proof, with minFac rather
    than a naive decision over all integers <q. Keep all original guards. -/
def fastCandidates (g last P B r : ℕ) : List ℕ :=
  if P<B then
    (List.range ((r*B-1)/(B-P)+1)).filter (fun q =>
      decide (last<q ∧ (r=1 ∨ B<(B-P)*q) ∧
        Nat.gcd (P*q) (B*(q-1)) ∣ g) && primeOK q)
  else []

theorem fastCandidate_complete (g last P B q : ℕ) (qs : List ℕ)
    (hg : 0<g) (hgB : g<B)
    (ht : PrimeTail last (q::qs)) (hgap : Gap P B g (q::qs)) :
    q ∈ fastCandidates g last P B (qs.length+1) := by
  have hq2 : 2≤q := ht.2.1.two_le
  have hall : ∀ v∈q::qs,2≤v := fun v hv =>
    (primeTail_all_prime (q::qs) last ht v hv).two_le
  have hPB := prefix_deficient P B g q qs hgB hall hgap
  have hm := candidate_complete g last P B q qs hg hgB ht hgap
  simp only [nextCandidates,if_pos hPB,List.mem_filter,decide_eq_true_eq] at hm
  simp only [fastCandidates,if_pos hPB,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hm.1,⟨hm.2.1,hm.2.2.2.1,hm.2.2.2.2⟩,
    (primeOK_iff q).mpr hm.2.2.1⟩

/-- The terminal coordinate is forced: (B-P)*q+g=B.
    If the quotient is not integral, prime, and increasing, no tail exists.
    No resource guard or heuristic pruning is accepted here. -/
def terminalCan (g last P B : ℕ) : Bool :=
  if P<B then
    let q := (B-g)/(B-P)
    decide ((B-P)*q+g=B ∧ last<q) && primeOK q
  else false

theorem terminalCan_complete (g last P B q : ℕ)
    (hgB : g<B) (ht : PrimeTail last [q]) (hgap : Gap P B g [q]) :
    terminalCan g last P B=true := by
  have hp : q.Prime := ht.2.1
  have hq2 := hp.two_le
  have hPB := prefix_deficient P B g q [] hgB (by
    intro x hx
    have h : x=q := by simpa using hx
    simpa [h] using hq2) hgap
  have hA : 0<B-P := by omega
  have hlast := final_prime_equation P B g q hPB hp.one_lt.le hgap
  have hd : B-g=(B-P)*q := by omega
  have hquot : (B-g)/(B-P)=q := Nat.div_eq_of_eq_mul_right hA hd
  simp only [terminalCan,if_pos hPB,hquot,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hlast,ht.1⟩,(primeOK_iff q).mpr hp⟩

theorem close_terminal (g last P B : ℕ) (hgB : g<B)
    (ok : terminalCan g last P B=false) : NoTail g 1 last P B := by
  intro qs hlen ht hgap
  cases qs with
  | nil => simp at hlen
  | cons q qs =>
    cases qs with
    | nil =>
      have h:=terminalCan_complete g last P B q hgB ht hgap
      rw [ok] at h
      contradiction
    | cons t ts => simp at hlen

/-- Native branching proof rule, permitting independently checked children.
    Every possible next prime is covered by fastCandidate_complete. -/
theorem close_children (g r last P B : ℕ) (hg : 0<g) (hgB : g<B)
    (kids : ∀ q∈fastCandidates g last P B (r+1),
      NoTail g r q (P*q) (B*(q-1))) : NoTail g (r+1) last P B := by
  intro qs hlen ht hgap
  cases qs with
  | nil => simp at hlen
  | cons q rest =>
    have hlen' : rest.length=r := by simpa using hlen
    have hm := fastCandidate_complete g last P B q rest hg hgB ht hgap
    rw [hlen'] at hm
    exact kids q hm rest hlen' ht.2.2 ((gap_cons P B g q rest).mp hgap)

/-- Boolean proof search (not a trusted oracle). Only check emptiness;
    do not materialize lists of all completed supports. -/
def fastEmpty (g : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,P,B => decide (P≠B+g)
  | 1,last,P,B => !(terminalCan g last P B)
  | r+2,last,P,B =>
      (fastCandidates g last P B (r+2)).all (fun q =>
        fastEmpty g (r+1) q (P*q) (B*(q-1)))

theorem fastEmpty_sound (g r : ℕ) (hg : 0<g) :
    ∀ last P B, g<B → fastEmpty g r last P B=true → NoTail g r last P B := by
  induction r with
  | zero =>
    intro last P B hgB ok qs hlen ht hgap
    cases qs with
    | nil =>
      have he : P=B+g := by simpa [Gap,complementProd] using hgap
      simp [fastEmpty,he] at ok
    | cons q rest => simp at hlen
  | succ r ih =>
    intro last P B hgB ok
    cases r with
    | zero =>
      have hn : terminalCan g last P B=false := by simpa [fastEmpty] using ok
      exact close_terminal g last P B hgB hn
    | succ r =>
      apply close_children g (r+1) last P B hg hgB
      intro q hq
      have hqprime : q.Prime := by
        by_cases hPB : P<B
        · simp only [fastCandidates,if_pos hPB,List.mem_filter,Bool.and_eq_true] at hq
          exact (primeOK_iff q).mp hq.2.2
        · simp [fastCandidates,hPB] at hq
      have hB' : g<B*(q-1) := by
        have hb : B*1≤B*(q-1) := Nat.mul_le_mul_left B (by have := hqprime.two_le; omega)
        have hle : B≤B*(q-1) := by simpa only [Nat.mul_one] using hb
        exact hgB.trans_le hle
      have hchild : fastEmpty g (r+1) q (P*q) (B*(q-1))=true := by
        simp only [fastEmpty,List.all_eq_true] at ok
        exact ok q hq
      exact ih q (P*q) (B*(q-1)) hB' hchild

theorem old_search_nil_of_NoTail {g r last P B : ℕ}
    (h : NoTail g r last P B) : supportSearch g r last P B=[] := by
  cases e:supportSearch g r last P B with
  | nil => rfl
  | cons q qs =>
    have hm : q∈supportSearch g r last P B := by rw [e]; simp
    obtain ⟨hlen,ht,hgap⟩ := supportSearch_sound g r last P B q hm
    exact False.elim (h q hlen ht hgap)

/-- The three (5,7) and ten p3-tail roots only. Each root may be
    separately checked, or split using close_children and close_terminal.
    In particular neither (3,5) nor (3,7/11,g=3) occurs. -/
def FastClosedRoots : Prop :=
  ∀ t∈ClosedTriples,
    fastEmpty t.2.2 7 t.2.1 (t.1*t.2.1) (2*(t.1-1)*(t.2.1-1))=true

theorem closed_root_guard :
    ∀ t∈ClosedTriples, 0<t.2.2 ∧ t.2.2<2*(t.1-1)*(t.2.1-1) := by
  decide +kernel

theorem checkedClosed_of_fast (ok : FastClosedRoots) : CheckedClosed := by
  intro t ht
  have guards:=closed_root_guard t ht
  exact old_search_nil_of_NoTail
    (fastEmpty_sound t.2.2 7 guards.1 t.2.1 (t.1*t.2.1)
      (2*(t.1-1)*(t.2.1-1)) guards.2 (ok t ht))

def FastClosedRootVector : Bool :=
  ClosedTriples.all (fun t =>
    fastEmpty t.2.2 7 t.2.1 (t.1*t.2.1) (2*(t.1-1)*(t.2.1-1)))

theorem fast_roots_of_vector (ok : FastClosedRootVector=true) : FastClosedRoots := by
  intro t ht
  exact List.all_eq_true.mp ok t ht

/-- Exact positive and falsification controls for terminal linear solution. -/
example : terminalCan 9 5 15 16=true := by decide +kernel
example : fastEmpty 9 1 5 15 16=false := by decide +kernel
example : terminalCan 8 5 15 16=false := by decide +kernel
example : terminalCan 1 7 35 48=false := by decide +kernel
example : primeOK 221=false := by decide +kernel
example : primeOK 223=true := by decide +kernel

#print axioms fastCandidate_complete
#print axioms terminalCan_complete
#print axioms close_children
#print axioms fastEmpty_sound
#print axioms checkedClosed_of_fast
end Zelinsky.NineDraft
