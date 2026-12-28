import FiniteCertificateDraft

namespace Erdos962Finite

/-- Each chunk is checked by its own theorem, never by a trusted external count. -/
structure CertifiedChunk (base : ℕ) where
  lo : ℕ
  hi : ℕ
  pieces : List Piece
  checked : scanOK base hi pieces lo = true

def chainOK {base : ℕ} (N : ℕ) : List (CertifiedChunk base) → ℕ → Bool
  | [], lo => decide (lo = N+1)
  | c::cs, lo => decide (c.lo=lo ∧ lo≤c.hi ∧ c.hi≤N) &&
      chainOK N cs (c.hi+1)

def chainStarts {base : ℕ} (k : ℕ) : List (CertifiedChunk base) → Finset ℕ
  | [] => ∅
  | c::cs => starts k c.pieces c.lo ∪ chainStarts k cs

theorem chain_bounds {base N k lo : ℕ} {cs : List (CertifiedChunk base)}
    (ok : chainOK N cs lo = true) {m : ℕ} (hm : m ∈ chainStarts k cs) :
    lo≤m ∧ m≤N := by
  induction cs generalizing lo with
  | nil => simp [chainStarts] at hm
  | cons c cs ih =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [chainStarts, Finset.mem_union] at hm
    rcases hm with hm | hm
    · have h := starts_bounds c.checked hm
      exact ⟨by omega,h.2.trans ok.1.2.2⟩
    · have h := ih ok.2 hm
      exact ⟨by omega,h.2⟩

theorem chain_spec {base N k lo : ℕ} {cs : List (CertifiedChunk base)}
    (ok : chainOK N cs lo = true) (hk : base≤k) (m : ℕ) (hlo : lo≤m) (hhi : m≤N) :
    Good m k ↔ m∈chainStarts k cs := by
  induction cs generalizing lo with
  | nil =>
    have e : lo=N+1 := by simpa [chainOK] using ok
    omega
  | cons c cs ih =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [chainStarts, Finset.mem_union]
    by_cases hm : m≤c.hi
    · have hc := scan_spec c.checked hk (show c.lo≤m by omega) hm
      have nm : m∉chainStarts k cs := fun h => by
        have h' := (chain_bounds ok.2 h).1
        omega
      simpa [nm] using hc
    · have ht := ih ok.2 (show c.hi+1≤m by omega)
      have nm : m∉starts k c.pieces c.lo := fun h =>
        hm (starts_bounds c.checked h).2
      simpa [nm] using ht

theorem chain_exact_filter {base N k : ℕ} {cs : List (CertifiedChunk base)}
    (ok : chainOK N cs 0=true) (hk : base≤k) :
    ∀ m : ℕ, (m≤N ∧ Good m k) ↔ m∈chainStarts k cs := by
  intro m
  constructor
  · intro h
    exact (chain_spec ok hk m (Nat.zero_le m) h.1).mp h.2
  · intro hm
    have hh := chain_bounds ok hm
    exact ⟨hh.2,(chain_spec ok hk m hh.1 hh.2).mpr hm⟩

theorem chain_greatest {cs : List (CertifiedChunk 190)}
    (ok : chainOK 10000000 cs 0=true)
    (h209 : chainStarts 209 cs={9176328})
    (h210 : chainStarts 210 cs=∅) :
    (∃ m≤10000000, Good m 209) ∧
    (∀ k>209, ¬∃ m≤10000000, Good m k) ∧
    (∀ m, (m≤10000000 ∧ Good m 209) ↔ m=9176328) := by
  have hx := chain_exact_filter (k:=209) ok (by decide)
  have hy := chain_exact_filter (k:=210) ok (by decide)
  rw [h209] at hx
  rw [h210] at hy
  refine ⟨?_,?_,?_⟩
  · exact ⟨9176328,(hx 9176328).mpr (by simp)⟩
  · intro k hk ⟨m,hm,hg⟩
    have bad := (hy m).mp ⟨hm,good_mono (by omega : 210≤k) hg⟩
    simpa using bad
  · intro m
    simpa using hx m

/-- Kernel equality of these finite sets implies the exact count; it is not
    necessary to enumerate the 10^7 start positions in Lean. -/
def histogram (cs : List (CertifiedChunk 190)) : List ℕ :=
  (List.range' 190 21).map (fun k => (chainStarts k cs).card)

noncomputable def greatestK (n : ℕ) : ℕ :=
  open scoped Classical in
    Nat.findGreatest (fun k => ∃ m≤n, Good m k) n

theorem greatestK_eq_209 {cs : List (CertifiedChunk 190)}
    (ok : chainOK 10000000 cs 0=true)
    (h209 : chainStarts 209 cs={9176328})
    (h210 : chainStarts 210 cs=∅) : greatestK 10000000 = 209 := by
  classical
  obtain ⟨hyes,hno,_⟩ := chain_greatest ok h209 h210
  unfold greatestK
  rw [Nat.findGreatest_eq_iff]
  exact ⟨by decide,fun _ => hyes,fun _ hk _ => hno _ hk⟩

end Erdos962Finite
