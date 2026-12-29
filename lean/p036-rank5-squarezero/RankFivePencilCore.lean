import Mathlib.Tactic.NoncommRing

namespace RankFivePencilCore
variable {R : Type*} [Ring R]

/-- The actual word-vanishing consequence of square/anticommutator
identities on the joint image of the two endomorphisms. This is ring
algebra, so it works in the native endomorphism ring. -/
def pick (A B : R) : Bool→R
  | false => A
  | true => B

private theorem front_square (x y z : R) (h : x*x*y=0) : x*x*y*z=0 := by
  rw [h,zero_mul]

private theorem middle_square (x y z : R) (h : y*y*z=0) : x*y*y*z=0 := by
  calc
    x*y*y*z = x*(y*y*z) := by noncomm_ring
    _ = 0 := by rw [h,mul_zero]

private theorem alternate (x y z : R) (h : (x*y+y*x)*x=0)
    (hh : x*x*z=0) : x*y*x*z=0 := by
  have he : x*y*x*z+y*(x*x*z)=0 := by
    calc
      _ = ((x*y+y*x)*x)*z := by noncomm_ring
      _ = 0 := by rw [h,zero_mul]
  simpa [hh] using he

/-- All words of length four vanish under the six cubic image identities. -/
theorem all_words_four (A B : R)
    (hAAA : A*A*A=0) (hAAB : A*A*B=0)
    (hBBA : B*B*A=0) (hBBB : B*B*B=0)
    (hCA : (A*B+B*A)*A=0) (hCB : (A*B+B*A)*B=0) :
    ∀a b c d : Bool,pick A B a*pick A B b*pick A B c*pick A B d=0 := by
  have hCB' : (B*A+A*B)*B=0 := by simpa only [add_comm] using hCB
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [pick]
  all_goals first
    | exact front_square _ _ _ hAAA
    | exact front_square _ _ _ hAAB
    | exact front_square _ _ _ hBBA
    | exact front_square _ _ _ hBBB
    | exact middle_square _ _ _ hAAA
    | exact middle_square _ _ _ hAAB
    | exact middle_square _ _ _ hBBA
    | exact middle_square _ _ _ hBBB
    | exact alternate _ _ _ hCA hAAA
    | exact alternate _ _ _ hCA hAAB
    | exact alternate _ _ _ hCB' hBBA
    | exact alternate _ _ _ hCB' hBBB

/-- Evaluating D²A=D²B=0 at β=0,+1,−1 produces all six
cubic identities (doubling must be injective). -/
theorem cubic_pencil_tests (A B : R) (htwo : ∀x : R,x+x=0→x=0)
    (h0A : B*B*A=0) (h0B : B*B*B=0)
    (hpA : (B+A)*(B+A)*A=0) (hmA : (B-A)*(B-A)*A=0)
    (hpB : (B+A)*(B+A)*B=0) (hmB : (B-A)*(B-A)*B=0) :
    ∀a b c d : Bool,pick A B a*pick A B b*pick A B c*pick A B d=0 := by
  have hAAA : A*A*A=0 := htwo _ (by
    calc
      A*A*A+A*A*A =
        (B+A)*(B+A)*A+(B-A)*(B-A)*A-(B*B*A+B*B*A) := by noncomm_ring
      _ = 0 := by rw [hpA,hmA,h0A];simp)
  have hAAB : A*A*B=0 := htwo _ (by
    calc
      A*A*B+A*A*B =
        (B+A)*(B+A)*B+(B-A)*(B-A)*B-(B*B*B+B*B*B) := by noncomm_ring
      _ = 0 := by rw [hpB,hmB,h0B];simp)
  have hCA : (A*B+B*A)*A=0 := by
    calc
      _ = (B+A)*(B+A)*A-B*B*A-A*A*A := by noncomm_ring
      _ = 0 := by rw [hpA,h0A,hAAA];simp
  have hCB : (A*B+B*A)*B=0 := by
    calc
      _ = (B+A)*(B+A)*B-B*B*B-A*A*B := by noncomm_ring
      _ = 0 := by rw [hpB,h0B,hAAB];simp
  exact all_words_four A B hAAA hAAB h0A h0B hCA hCB

/-- For a square-zero linear pencil, all words of length three vanish. -/
theorem square_pencil_tests (A B : R) (htwo : ∀x : R,x+x=0→x=0)
    (h0 : B*B=0) (hp : (B+A)*(B+A)=0) (hm : (B-A)*(B-A)=0) :
    ∀a b c : Bool,pick A B a*pick A B b*pick A B c=0 := by
  have hAA : A*A=0 := htwo _ (by
    calc
      A*A+A*A = (B+A)*(B+A)+(B-A)*(B-A)-(B*B+B*B) := by noncomm_ring
      _ = 0 := by rw [hp,hm,h0];simp)
  have hab : A*B+B*A=0 := by
    calc
      _ = (B+A)*(B+A)-A*A-B*B := by noncomm_ring
      _ = 0 := by rw [hp,hAA,h0];simp
  have hABA : A*B*A=0 := by
    calc
      _ = (A*B+B*A)*A - B*(A*A) := by noncomm_ring
      _ = 0 := by rw [hab,hAA];simp
  have hBAB : B*A*B=0 := by
    calc
      _ = (A*B+B*A)*B - A*(B*B) := by noncomm_ring
      _ = 0 := by rw [hab,h0];simp
  intro a b c
  cases a <;> cases b <;> cases c <;> simp only [pick]
  all_goals first
    | exact hABA
    | exact hBAB
    | rw [hAA,zero_mul]
    | rw [h0,zero_mul]
    | rw [mul_assoc,hAA,mul_zero]
    | rw [mul_assoc,h0,mul_zero]

/-- From a cube-zero operator T and X (I+T)=0, one obtains X=0 without
any division/invertible API. In the nonzero-ε case normalize A by α/ε. -/
theorem cancel_one_plus_cube_nilpotent {X T : R} (hT : T*T*T=0)
    (h : X*(1+T)=0) : X=0 := by
  have hpoly : (1+T)*(1-T+T*T)=1 := by
    calc
      _ = 1+T*T*T := by noncomm_ring
      _ = 1 := by rw [hT,add_zero]
  calc
    X = X*1 := by rw [mul_one]
    _ = X*((1+T)*(1-T+T*T)) := by rw [hpoly]
    _ = (X*(1+T))*(1-T+T*T) := by rw [mul_assoc]
    _ = 0 := by rw [h,zero_mul]

#print axioms all_words_four
#print axioms cubic_pencil_tests
#print axioms square_pencil_tests
#print axioms cancel_one_plus_cube_nilpotent
end RankFivePencilCore
