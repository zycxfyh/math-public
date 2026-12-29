import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatedTransport
open RankFiveQ1RepeatedFullFacts RankFiveQ1RepeatedScale
open RankFiveQ1DoubleWord
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem shifted_seed_zero (A N B:E)(b:K)(hB:B=b • 1+N)(w:W)(k:ℕ)
    (hz:∀l:List Bool,k≤l.count true→word A N l w=0)
    (l:List Bool)(hl:k≤l.count true):word A B l w=0 := by
  have full (p l:List Bool)(h:k≤(p++l).count true):
      word A N p (word A B l w)=0:=by
    induction l generalizing p with
    | nil =>
      simp at h
      simpa [word] using hz p h
    | cons i l ih =>
      have hp:k≤((p++[i])++l).count true:=by simpa [List.append_assoc] using h
      have hpn:=ih (p++[i]) hp
      rw [word_append] at hpn
      cases i
      · have h0:k≤(p++l).count true:=by simpa [List.count_append] using h
        have hh:=ih p h0
        have hn:word A N p (N (word A B l w))=0:=by
          simpa only [word,letter,Module.End.mul_apply,Module.End.one_apply,ite_false,Bool.false_eq_true] using hpn
        change word A N p (B (word A B l w))=0
        rw [show B (word A B l w)=b • word A B l w+N (word A B l w) from by rw [hB]; rfl]
        rw [map_add,map_smul,hh,hn,smul_zero,add_zero]
      · have ha:word A N p (A (word A B l w))=0:=by
          simpa only [word,letter,Module.End.mul_apply,Module.End.one_apply,ite_true] using hpn
        exact ha
  simpa [word] using full [] l (by simpa using hl)

theorem normalized_scale (A N:E)(s d k t:K)(hs:s≠0)
    (v w:W)(rel:Relations A N s (s*d))
    (hy:∀i:Fin 6,seedRows A N (s*k) (s*t) v w i=0)
    (long:∀l:List Bool,7≤l.length→word A N l=0):
    let a:=(s^2)⁻¹ • A
    let n:=s⁻¹ • N
    let z:=s⁻¹ • w
    Relations a n 1 d ∧
    (∀i:Fin 6,seedRows2 a n (2*k) (2*t) v z i=0) ∧
    (∀l:List Bool,7≤l.length→word a n l=0) := by
  let a:=(s^2)⁻¹ • A
  let n:=s⁻¹ • N
  let z:=s⁻¹ • w
  have ha:s^2 • a=A:=by simp [a,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hs)]
  have hn:s • n=N:=by simp [n,smul_smul,mul_inv_cancel₀ hs]
  have hz:s • z=w:=by simp [z,smul_smul,mul_inv_cancel₀ hs]
  have hr:Relations (s^2 • a) (s • n) s (s*d):=by rwa [ha,hn]
  have hy':∀i:Fin 6,seedRows (s^2 • a) (s • n) (s*k) (s*t) v (s • z) i=0:=by rwa [ha,hn,hz]
  exact ⟨scale_relations a n s d hs hr,
    doubled_rows a n k t v z (scale_seed_rows a n s k t hs v z hy'),fun l hl=>by
      change word ((s^2)⁻¹ • A) (s⁻¹ • N) l=0
      rw [scale_two_words,long l hl,smul_zero]⟩

theorem transport_scale (A N B:E)(b s:K)(hs:s≠0)(hB:B=b • 1+N)(w:W)(k q:ℕ)
    (op:∀l:List Bool,k≤l.count true→word ((s^2)⁻¹ • A) (s⁻¹ • N) l=0)
    (seed:∀l:List Bool,q≤l.count true→word ((s^2)⁻¹ • A) (s⁻¹ • N) l (s⁻¹ • w)=0):
    (∀l:List Bool,k≤l.count true→word A B l=0) ∧
    (∀l:List Bool,q≤l.count true→word A B l w=0) := by
  have hscale(l:List Bool):((s^2)⁻¹)^(l.count true)*(s⁻¹)^(l.count false)≠0:=
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hs))) (pow_ne_zero _ (inv_ne_zero hs))
  have op'(l:List Bool)(hl:k≤l.count true):word A N l=0:=by
    have h:=op l hl
    rw [scale_two_words] at h
    exact (smul_eq_zero.mp h).resolve_left (hscale l)
  have seed'(l:List Bool)(hl:q≤l.count true):word A N l w=0:=by
    have h:=seed l hl
    rw [scale_two_words,LinearMap.smul_apply,map_smul,smul_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero (hscale l) (inv_ne_zero hs))
  exact ⟨RankFiveQ1ShiftWords.shifted_word_zero A N B b hB k op',
    shifted_seed_zero A N B b hB w q seed'⟩

#print axioms shifted_seed_zero
#print axioms normalized_scale
#print axioms transport_scale
end RankFiveQ1RepeatedTransport
