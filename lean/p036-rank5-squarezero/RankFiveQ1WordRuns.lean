import RankFiveQ1ShiftWords
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace RankFiveQ1WordRuns
open RankFiveQ1DoubleWord
variable {R:Type*} [Ring R]

theorem first_A (l:List Bool)(h:1≤l.count true):
    ∃n:ℕ,∃t:List Bool,l=List.replicate n false++true::t := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    cases b
    · obtain ⟨n,u,hu⟩:=ih (by simpa using h)
      exact ⟨n+1,u,by rw [hu,List.replicate_succ,List.cons_append]⟩
    · exact ⟨0,t,by simp⟩

theorem false_count (n:ℕ):(List.replicate n false).count true=0:=by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih]

theorem block_count (n:ℕ)(t:List Bool):
    (List.replicate n false++true::t).count true=t.count true+1:=by
  simp [List.count_append,false_count]

theorem run_word (A B:R)(n:ℕ): word A B (List.replicate n false)=B^n:=by
  induction n with
  | zero => simp [word]
  | succ n ih => simp [List.replicate_succ,word,letter,ih,pow_succ']

/-- Four marked A letters, with the three exact B run lengths between,
suffice for arbitrary longer words; no finite truncation assumption. -/
theorem four_run_zero (A B:R)
    (h:∀i j k:ℕ,A*B^i*A*B^j*A*B^k*A=0)
    (l:List Bool)(hl:4≤l.count true):word A B l=0:=by
  obtain ⟨n,t,ht⟩:=first_A l (by omega)
  rw [ht,block_count] at hl
  obtain ⟨i,u,hu⟩:=first_A t (by omega)
  rw [hu,block_count] at hl
  obtain ⟨j,v,hv⟩:=first_A u (by omega)
  rw [hv,block_count] at hl
  obtain ⟨k,w,hw⟩:=first_A v (by omega)
  rw [ht,hu,hv,hw]
  simp only [word_append,word,letter,ite_true,run_word]
  calc
    _=B^n*(A*B^i*A*B^j*A*B^k*A)*word A B w:=by noncomm_ring
    _=0:=by rw [h,mul_zero,zero_mul]

#print axioms four_run_zero
end RankFiveQ1WordRuns
