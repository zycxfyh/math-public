/- NEW UNCOMPILED P042 exact SL(2,F3) model; no replacement group.
Each listed value is a native determinant-one 2x2 matrix. -/
import P042WordBall
namespace SL23Research
abbrev G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
def mk (a b c d : ZMod 3) (h : a*d-b*c=1) : G :=
  ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two] using h⟩
def enumerated : Fin 24 → G := ![
  mk 0 1 2 0 (by decide),
  mk 0 1 2 1 (by decide),
  mk 0 1 2 2 (by decide),
  mk 0 2 1 0 (by decide),
  mk 0 2 1 1 (by decide),
  mk 0 2 1 2 (by decide),
  mk 1 0 0 1 (by decide),
  mk 1 0 1 1 (by decide),
  mk 1 0 2 1 (by decide),
  mk 1 1 0 1 (by decide),
  mk 1 1 1 2 (by decide),
  mk 1 1 2 0 (by decide),
  mk 1 2 0 1 (by decide),
  mk 1 2 1 0 (by decide),
  mk 1 2 2 2 (by decide),
  mk 2 0 0 2 (by decide),
  mk 2 0 1 2 (by decide),
  mk 2 0 2 2 (by decide),
  mk 2 1 0 2 (by decide),
  mk 2 1 1 1 (by decide),
  mk 2 1 2 0 (by decide),
  mk 2 2 0 2 (by decide),
  mk 2 2 1 0 (by decide),
  mk 2 2 2 1 (by decide)]
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
/-- Exact cardinality via actual matrix subtype enumeration, not trusted index data. -/
theorem enum_surj : Function.Surjective enumerated := by
  unfold Function.Surjective
  decide +kernel
theorem enum_inj : Function.Injective enumerated := by
  unfold Function.Injective
  decide +kernel
theorem card_native : Fintype.card G = 24 := by
  exact (Fintype.card_congr (Equiv.ofBijective enumerated ⟨enum_inj,enum_surj⟩)).symm.trans (by simp)
def Q (g : G) : Prop := g^4=1
instance (g : G) : Decidable (Q g) := by unfold Q; infer_instance
theorem q_one : Q (1:G) := by simp [Q]
theorem q_mul : ∀ g h : G,Q g → Q h → Q (g*h) := by decide +kernel
theorem q_proper : ∃ g : G, ¬Q g := ⟨enumerated 2,by decide +kernel⟩
/-- No element outside the quartic kernel is central. -/
theorem outside_noncentral : ∀ g : G, ¬Q g → ∃ h : G,g*h≠h*g := by decide +kernel
def pairGood (g h : G) : Prop := Q g ∨ g*h=h*g ∨ ball (pairSet g h) 4=Finset.univ
instance (g h : G) : Decidable (pairGood g h) := by unfold pairGood; infer_instance
theorem Q_size : (Finset.univ.filter Q).card=8 := by decide +kernel
end SL23Research

