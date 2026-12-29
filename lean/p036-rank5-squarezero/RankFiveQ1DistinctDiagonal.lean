import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RankFiveQ1DistinctBlocks
variable {R:Type*} [Ring R]

/-- Any diagonal block X with XA=X² inherits nilpotence from A⁴=0.
This avoids invoking a common spectral basis. -/
theorem diagonal_square_zero (A X c:R)
    (hA:A*A*A*A=0) (hXA:X*A=X*X) (hquad:X*X=-(c*X))
    (cancel: c≠0→∀z:R,c*z=0→z=0) :
    X*X=0 := by
  have h5:X*X*X*X*X=0:=by
    calc
      _=X*X*X*(X*X):=by noncomm_ring
      _=X*X*X*(X*A):=by rw [hXA]
      _=X*X*(X*X)*A:=by noncomm_ring
      _=X*X*(X*A)*A:=by rw [hXA]
      _=X*(X*X)*A*A:=by noncomm_ring
      _=X*(X*A)*A*A:=by rw [hXA]
      _=(X*X)*A*A*A:=by noncomm_ring
      _=(X*A)*A*A*A:=by rw [hXA]
      _=X*(A*A*A*A):=by noncomm_ring
      _=0:=by rw [hA,mul_zero]
  by_cases h0:c=0
  · simpa [h0] using hquad
  · have strip (y:R) (hy:X*y=0) (hz:y=X*X*X*X∨y=X*X*X∨y=X*X∨y=X):True:=True.intro
    have h4:X*X*X*X=0:=by
      apply cancel h0
      have hh:-(c*(X*X*X*X))=0:=by
        calc
          _=(-(c*X))*X*X*X:=by noncomm_ring
          _=(X*X)*X*X*X:=by rw [←hquad]
          _=0:=h5
      exact neg_eq_zero.mp hh
    have h3:X*X*X=0:=by
      apply cancel h0
      have hh:-(c*(X*X*X))=0:=by
        calc
          _=(-(c*X))*X*X:=by noncomm_ring
          _=(X*X)*X*X:=by rw [←hquad]
          _=0:=h4
      exact neg_eq_zero.mp hh
    apply cancel h0
    have hh:-(c*(X*X))=0:=by
      calc
        _=(-(c*X))*X:=by noncomm_ring
        _=(X*X)*X:=by rw [←hquad]
        _=0:=h3
    exact neg_eq_zero.mp hh

end RankFiveQ1DistinctBlocks
