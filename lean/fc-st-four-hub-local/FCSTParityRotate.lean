import Init

/-! Incoming labels stay attached to their undirected edges when a
lollipop suffix is reversed.  This is the exact list algebra needed by the
attachment parity argument; it does not assert its graph theorem. -/

namespace FCSTParity

universe u v
variable {S : Type u} {L : Type v}

def endAt (s : S) : List (L × S) → S
  | [] => s
  | (_, v) :: r => endAt v r

def revFrom (s : S) : List (L × S) → List (L × S)
  | [] => []
  | (k, v) :: r => revFrom v r ++ [(k, s)]

theorem endAt_append (s : S) (p q : List (L × S)) :
    endAt s (p ++ q) = endAt (endAt s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨k, v⟩
    simp [endAt, ih]

theorem revFrom_append (s : S) (p q : List (L × S)) :
    revFrom s (p ++ q) = revFrom (endAt s p) q ++ revFrom s p := by
  induction p generalizing s with
  | nil => simp [revFrom, endAt]
  | cons e p ih =>
    rcases e with ⟨k, v⟩
    simp [revFrom, endAt, ih, List.append_assoc]

theorem endAt_revFrom (s : S) (p : List (L × S)) :
    endAt (endAt s p) (revFrom s p) = s := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨k, v⟩
    simp [revFrom, endAt, endAt_append, ih]

theorem revFrom_involution (s : S) (p : List (L × S)) :
    revFrom (endAt s p) (revFrom s p) = p := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨k, v⟩
    simp [revFrom, endAt, revFrom_append, endAt_revFrom, ih]

theorem revFrom_vertices (s : S) (p : List (L × S)) :
    endAt s p :: (revFrom s p).map Prod.snd =
      (s :: p.map Prod.snd).reverse := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨k, v⟩
    calc
      endAt s ((k, v) :: p) :: (revFrom s ((k, v) :: p)).map Prod.snd =
          (endAt v p :: (revFrom v p).map Prod.snd) ++ [s] := by
            simp [endAt, revFrom]
      _ = (v :: p.map Prod.snd).reverse ++ [s] := by rw [ih v]
      _ = (s :: ((k, v) :: p).map Prod.snd).reverse := by simp

theorem revFrom_labels (s : S) (p : List (L × S)) :
    (revFrom s p).map Prod.fst = (p.map Prod.fst).reverse := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨k, v⟩
    simp [revFrom, ih]

def Legs (R : L → S → S → Prop) (s : S) : List (L × S) → Prop
  | [] => True
  | (k, v) :: r => R k s v ∧ Legs R v r

theorem legs_append (R : L → S → S → Prop) (s : S)
    (p q : List (L × S)) :
    Legs R s (p ++ q) ↔ Legs R s p ∧ Legs R (endAt s p) q := by
  induction p generalizing s with
  | nil => simp [Legs, endAt]
  | cons e p ih =>
    rcases e with ⟨k, v⟩
    simp [Legs, endAt, ih, and_assoc]

theorem legs_revFrom_iff (R : L → S → S → Prop)
    (symm : ∀ k a b, R k a b ↔ R k b a) (s : S)
    (p : List (L × S)) :
    Legs R (endAt s p) (revFrom s p) ↔ Legs R s p := by
  induction p generalizing s with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨k, v⟩
    change Legs R (endAt v p) (revFrom v p ++ [(k, s)]) ↔
      R k s v ∧ Legs R v p
    rw [legs_append, endAt_revFrom, ih]
    simp only [Legs, and_true]
    rw [symm k v s, and_comm]

/-- Delete the old pivot step from a prefix to u, insert a new step
to the old far endpoint z, then traverse the old suffix backwards. -/
def rotateSuffix (b : L) (u : S) (tail : List (L × S)) :
    List (L × S) := (b, endAt u tail) :: revFrom u tail

theorem rotate_vertices (b : L) (u : S) (tail : List (L × S)) :
    (rotateSuffix b u tail).map Prod.snd =
      (u :: tail.map Prod.snd).reverse := by
  exact revFrom_vertices u tail

theorem rotate_labels (b : L) (u : S) (tail : List (L × S)) :
    (rotateSuffix b u tail).map Prod.fst =
      b :: (tail.map Prod.fst).reverse := by
  simp [rotateSuffix, revFrom_labels]

theorem rotate_endpoint (w u : S) (b : L) (tail : List (L × S)) :
    endAt w (rotateSuffix b u tail) = u := by
  exact endAt_revFrom u tail

theorem rotate_legs (R : L → S → S → Prop)
    (symm : ∀ k a b, R k a b ↔ R k b a)
    (w u : S) (b : L) (tail : List (L × S)) :
    Legs R w (rotateSuffix b u tail) ↔
      R b w (endAt u tail) ∧ Legs R u tail := by
  simp only [rotateSuffix, Legs, legs_revFrom_iff R symm]

theorem rotate_back (a : L) (u : S) (tail : List (L × S)) :
    rotateSuffix a (endAt u tail) (revFrom u tail) = (a, u) :: tail := by
  simp [rotateSuffix, endAt_revFrom, revFrom_involution]

end FCSTParity
