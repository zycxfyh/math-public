import RankFiveQ1DoubleWord
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace RankFiveQ1ShiftWords
open RankFiveQ1DoubleWord
variable {R:Type*} [Ring R]

theorem anticommute_powers (A N:R)(hNA:N*A=-(A*N))(k:ℕ) :
    ∃T:R,(T=N∨T=-N) ∧ N*A^k=A^k*T := by
  induction k with
  | zero => exact ⟨N,Or.inl rfl,by simp⟩
  | succ k ih =>
    obtain ⟨T,hT,he⟩:=ih
    rcases hT with hT|hT
    · subst T
      refine ⟨-N,Or.inr rfl,?_⟩
      calc
        _=(N*A^k)*A:=by rw [pow_succ]; noncomm_ring
        _=(A^k*N)*A:=by rw [he]
        _=A^k*(N*A):=by noncomm_ring
        _=_:=by rw [hNA,pow_succ]; noncomm_ring
    · subst T
      refine ⟨N,Or.inl rfl,?_⟩
      calc
        _=(N*A^k)*A:=by rw [pow_succ]; noncomm_ring
        _=(A^k*(-N))*A:=by rw [he]
        _=-(A^k*(N*A)):=by noncomm_ring
        _=_:=by rw [hNA,pow_succ]; noncomm_ring

theorem anticommute_word_left (A N:R)(hNA:N*A=-(A*N))(l:List Bool) :
    ∃T:R,word A N l=A^(l.count true)*T := by
  induction l with
  | nil => exact ⟨1,by simp [word]⟩
  | cons i l ih =>
    obtain ⟨T,he⟩:=ih
    cases i
    · obtain ⟨U,_,hU⟩:=anticommute_powers A N hNA (l.count true)
      refine ⟨U*T,?_⟩
      change N*word A N l=A^(l.count true)*(U*T)
      rw [he,←mul_assoc,hU,mul_assoc]
    · refine ⟨T,?_⟩
      have hh:(true::l).count true=l.count true+1:=by simp
      rw [hh]
      change A*word A N l=A^(l.count true+1)*T
      rw [he,pow_succ']
      noncomm_ring

theorem anti_four_A (A N:R)(hNA:N*A=-(A*N))(hA:A^4=0)
    (l:List Bool)(hl:4≤l.count true):word A N l=0:=by
  obtain ⟨T,hT⟩:=anticommute_word_left A N hNA l
  obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le hl
  rw [hT,hm,pow_add,hA,zero_mul,zero_mul]

section End
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
/-- Shifted B letters are either a scalar or N. Induct on the
unexpanded suffix while keeping the already expanded prefix. No
exponential expansion or executable checker is used. -/
theorem shifted_word_zero (A N B:Module.End K W)(b:K)
    (hB:B=b • (1:Module.End K W)+N)(k:ℕ)
    (hz:∀l:List Bool,k≤l.count true→word A N l=0)
    (l:List Bool)(hl:k≤l.count true):word A B l=0 := by
  have full (p l:List Bool) (h:k≤(p++l).count true):
      word A N p * word A B l=0 := by
    induction l generalizing p with
    | nil =>
      simp at h
      simpa [word] using hz p h
    | cons i l ih =>
      have hp:k≤((p++[i])++l).count true:=by simpa [List.append_assoc] using h
      have hpn:word A N (p++[i])*word A B l=0:=ih (p++[i]) hp
      rw [word_append] at hpn
      cases i
      · have h0:k≤(p++l).count true:=by
          simp only [List.count_append] at h ⊢
          simpa using h
        have hh:=ih p h0
        have hn:word A N p*N*word A B l=0:=by
          simpa [word,letter] using hpn
        change word A N p*(B*word A B l)=0

        have hsc:word A N p*((b • (1:Module.End K W))*word A B l)=
            b • (word A N p*word A B l):=by
          ext x
          simp [Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply,map_smul]
        calc
          _=word A N p*((b • (1:Module.End K W)+N)*word A B l):=congrArg (fun T=>word A N p*(T*word A B l)) hB
          _=word A N p*((b • (1:Module.End K W))*word A B l)+word A N p*(N*word A B l):=by rw [add_mul,mul_add]
          _=0:=by rw [hsc,hh,smul_zero,←mul_assoc,hn,add_zero]
      · have ha:word A N p*A*word A B l=0:=by
          simpa [word,letter] using hpn
        change word A N p*(A*word A B l)=0
        rwa [←mul_assoc]
  simpa [word] using full [] l (by simpa using hl)

#print axioms anti_four_A
#print axioms shifted_word_zero
end End
end RankFiveQ1ShiftWords
