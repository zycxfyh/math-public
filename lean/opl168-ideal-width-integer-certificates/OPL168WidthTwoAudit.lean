import OPL168WidthTwo
import Mathlib.Tactic.NormNum
open OPL168

-- Two literal columns, any rational height data (including ties).
def sampleX (i : Fin 3) : ℚ := if i=2 then 1 else 0
example (y : Fin 3 → ℚ) :
    ∃ z : Fin 3 → ℕ, (∀ i, z i < 3) ∧
      (∀ i j, SignEq (y j-y i) ((z j:ℚ)-(z i:ℚ))) ∧
      (∀ i j k, SignEq (orient (sampleX i,y i) (sampleX j,y j) (sampleX k,y k))
        (orient (sampleX i,z i) (sampleX j,z j) (sampleX k,z k))) :=
  width_two_rank_compression sampleX y 0 1
    (by intro i; by_cases h : i=2 <;> simp [sampleX,h])

-- The analogous compression fails for three distinct columns:
-- original heights 0,1,4 become ranks 0,1,2.
example : ¬ SignEq (orient (0,0) (1,1) (2,4))
    (orient (0,0) (1,1) (2,2)) := by norm_num [SignEq,orient]

#print axioms signEq_mul
#print axioms orient_two_columns
#print axioms heightRank_lt
#print axioms heightRank_lt_iff
#print axioms heightRank_sign
#print axioms width_two_rank_compression
