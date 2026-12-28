import ChunkedCertificateDraft

namespace Erdos962Finite

/-- The exact positive start/height projection of a verified piece stream. -/
def pieceHeights : List Piece → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | .blocked next _ _ :: cs, _ => pieceHeights cs next
  | .accepted K _ _ _ :: cs, lo => (lo,K) :: pieceHeights cs (lo+1)

def heightStarts (k : ℕ) : List (ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | (m,K)::xs => if k ≤ K then insert m (heightStarts k xs) else heightStarts k xs

theorem starts_eq_heightStarts (k : ℕ) (ps : List Piece) (lo : ℕ) :
    starts k ps lo = heightStarts k (pieceHeights ps lo) := by
  induction ps generalizing lo with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [starts, pieceHeights, heightStarts, ih]

theorem heightStarts_append (k : ℕ) (xs ys : List (ℕ × ℕ)) :
    heightStarts k (xs++ys) = heightStarts k xs ∪ heightStarts k ys := by
  induction xs with
  | nil => simp [heightStarts]
  | cons x xs ih =>
    rcases x with ⟨m,K⟩
    simp only [List.cons_append, heightStarts, ih]
    split <;> simp_all [Finset.insert_union]

def chainHeights {base : ℕ} : List (CertifiedChunk base) → List (ℕ × ℕ)
  | [] => []
  | c::cs => pieceHeights c.pieces c.lo ++ chainHeights cs

theorem chainStarts_eq_heightStarts {base : ℕ} (k : ℕ) (cs : List (CertifiedChunk base)) :
    chainStarts k cs = heightStarts k (chainHeights cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [chainStarts, chainHeights, heightStarts_append,
      starts_eq_heightStarts, ih]

theorem chainHeights_append {base : ℕ} (xs ys : List (CertifiedChunk base)) :
    chainHeights (xs++ys) = chainHeights xs ++ chainHeights ys := by
  induction xs with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, chainHeights, ih, List.append_assoc]

theorem chainOK_join {base lo hi N : ℕ} {xs ys : List (CertifiedChunk base)}
    (h1 : chainOK hi xs lo = true) (h2 : chainOK N ys (hi+1) = true)
    (hhi : hi ≤ N) :
    chainOK N (xs++ys) lo = true := by
  induction xs generalizing lo with
  | nil =>
    have h : lo=hi+1 := by simpa [chainOK] using h1
    simpa only [List.nil_append, h] using h2
  | cons c cs ih =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [List.cons_append, chainOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1.1.1,h1.1.2.1,h1.1.2.2.trans hhi⟩,ih h1.2⟩

#print axioms chainStarts_eq_heightStarts
#print axioms chainOK_join

end Erdos962Finite
