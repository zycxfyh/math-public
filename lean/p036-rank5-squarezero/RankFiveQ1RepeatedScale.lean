import RankFiveQ1RepeatedLongWords

noncomputable section
namespace RankFiveQ1RepeatedScale
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

def seedY2 (A N:E)(k₂ l₂:K)(v w:W):Fin 4→W:=
  ![(2:K) • v,k₂ • v+(4:K) • N v+(2:K) • w,(4:K) • A v+l₂ • w+(2:K) • N w,(2:K) • A w]

def seedRows2 (A N:E)(k₂ l₂:K)(v w:W):Fin 6→W:=
  let C:=N*A+A*N
  let y:=seedY2 A N k₂ l₂ v w
  ![N (N (y 0)),N (N (y 1))+C (y 0),
    N (N (y 2))+C (y 1)+A (A (y 0)),
    N (N (y 3))+C (y 2)+A (A (y 1)),
    C (y 3)+A (A (y 2)),A (A (y 3))]

theorem doubled_rows (A N:E)(k l:K)(v w:W)
    (h:∀i:Fin 6,seedRows A N k l v w i=0):
    ∀i:Fin 6,seedRows2 A N (2*k) (2*l) v w i=0 := by
  intro i
  have hh:=h i
  have he:seedRows2 A N (2*k) (2*l) v w i=(2:K) • seedRows A N k l v w i:=by
    fin_cases i <;>
      simp [seedRows2,seedY2,seedRows,seedY,Module.End.mul_apply,LinearMap.add_apply,map_add,map_smul,smul_add,smul_smul] <;> module
  rw [he,hh,smul_zero]

/-- The actual rescaling (N_old=s N,A_old=s² A) removes the shift
coefficient s. Preserve each homogeneous full coefficient. -/
theorem scale_relations (A N:E)(s d:K)(hs:s≠0)
    (h:Relations (s^2 • A) (s • N) s (s*d)):
    Relations A N 1 d := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply LinearMap.ext
    intro x
  · have hh:=congrArg (fun f:E=>f x) h.N4
    simp only [Module.End.mul_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_smul,smul_smul] at hh ⊢
    apply (smul_eq_zero.mp (show s^4 • N (N (N (N x)))=0 from by linear_combination (norm:=module) hh)).resolve_left (pow_ne_zero _ hs)
  · have hh:=congrArg (fun f:E=>f x) h.A4
    simp only [Module.End.mul_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_smul,smul_smul] at hh ⊢
    apply (smul_eq_zero.mp (show s^8 • A (A (A (A x)))=0 from by linear_combination (norm:=module) hh)).resolve_left (pow_ne_zero _ hs)
  · have hh:=congrArg (fun f:E=>f x) h.R2
    simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,smul_smul,one_smul] at hh ⊢
    apply (smul_eq_zero.mp (show s^4 • (N (N (A x))+N (N (N x))+(2:K) • N (N (N (N x))))=0 from by linear_combination (norm:=module) hh)).resolve_left (pow_ne_zero _ hs)
  · have hh:=congrArg (fun f:E=>f x) h.R3
    simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,smul_smul,one_smul] at hh ⊢
    apply (smul_right_injective W (pow_ne_zero 5 hs))
    linear_combination (norm:=module) hh
  · have hh:=congrArg (fun f:E=>f x) h.R4
    simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,smul_smul,one_smul] at hh ⊢
    apply (smul_right_injective W (pow_ne_zero 6 hs))
    linear_combination (norm:=module) hh
  · have hh:=congrArg (fun f:E=>f x) h.R5
    simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,smul_smul,one_smul] at hh ⊢
    apply (smul_right_injective W (pow_ne_zero 7 hs))
    linear_combination (norm:=module) hh

theorem scale_seed_rows (A N:E)(s k l:K)(hs:s≠0)(v w:W)
    (h:∀i:Fin 6,seedRows (s^2 • A) (s • N) (s*k) (s*l) v (s • w) i=0):
    ∀i:Fin 6,seedRows A N k l v w i=0 := by
  intro i
  have hh:=h i
  have he:seedRows (s^2 • A) (s • N) (s*k) (s*l) v (s • w) i=
      s^(i.val+2) • seedRows A N k l v w i:=by
    fin_cases i <;>
      simp [seedRows,seedY,Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_add,smul_smul] <;> module
  rw [he] at hh
  exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hs)

/-- Count both letters exactly in every word. Used for rescaling the
proofs back to the actual original operators, no enumeration. -/
theorem scale_two_words (A N:E)(a b:K)(l:List Bool):
    word (a • A) (b • N) l=(a^(l.count true)*b^(l.count false)) • word A N l:=by
  induction l with
  | nil=>simp [word]
  | cons i l ih =>
    cases i
    · have ht:(false::l).count true=l.count true:=by simp
      have hf:(false::l).count false=l.count false+1:=by simp
      rw [ht,hf]
      change (b • N)*word (a • A) (b • N) l=(a^(l.count true)*b^(l.count false+1)) • (N*word A N l)
      rw [ih]; ext x
      simp [Module.End.mul_apply,LinearMap.smul_apply,map_smul,smul_smul,pow_succ] <;> module
    · have ht:(true::l).count true=l.count true+1:=by simp
      have hf:(true::l).count false=l.count false:=by simp
      rw [ht,hf]
      change (a • A)*word (a • A) (b • N) l=(a^(l.count true+1)*b^(l.count false)) • (A*word A N l)
      rw [ih]; ext x
      simp [Module.End.mul_apply,LinearMap.smul_apply,map_smul,smul_smul,pow_succ] <;> module

#print axioms doubled_rows
#print axioms scale_relations
#print axioms scale_seed_rows
#print axioms scale_two_words
end RankFiveQ1RepeatedScale
