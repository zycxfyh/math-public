import RankFiveQ1RepeatedTransport
import RankFiveQ1RepeatSZeroCoverage
import RankFiveQ1RepeatD0Coverage
import RankFiveQ1RepeatD2Coverage
import RankFiveQ1MinCentralCoverage
import RankFiveQ1MinD0Coverage
import RankFiveQ1MinFlag
import RankFiveQ1IdempotentImage

noncomputable section
namespace RankFiveQ1IdempotentRepeated
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveBlockModel RankFiveRelationBridge RankFiveQ1SpectralSquare
open RankFiveQ1RepeatedFullFacts RankFiveQ1RepeatedLongWords RankFiveQ1RepeatedTransport RankFiveQ1RepeatedScale
open RankFiveQ1RepeatedNonzeroFour RankFiveQ1DoubleWord RankFiveQ1ShiftWords
open RankFiveQ1MinWordClosure RankFiveQ1MinFlag RankFiveFullFlag
open RankFiveQ1NormalizeWords RankFiveSharpThreeNormalize RankFiveAmbientCoordinates RankFiveAmbientRank
open RankFiveQ1IdempotentImage
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

/-- Actual normalized idempotent gives cubic word bounds in every repeated branch, with no dimension hypothesis. -/
theorem normalized_repeated_three_idempotent [IsAlgClosed K] [Infinite K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hi:HasIdempotent m)(ha:d.a=1)(hd:d.d0=0)(hTwo:(2:K)≠0)(hThree:(3:K)≠0)(hA:FourZero d.A)
    (q2 q1 q0 b:K)(hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(2*b))(hq:q1+d.ε*(q2+d.ε)=b*b):
    (∀l:List Bool,3≤l.count true→word d.A d.B l=0) ∧
    (∀l:List Bool,2≤l.count true→word d.A d.B l d.w0=0) := by
  let A:=d.A
  let B:=d.B
  let ε:=d.ε
  let N:=B-b • (1:E)
  let δ:K:=(b-ε)*(2*b-1)
  let s:K:=4*b-2*ε-1
  let t:K:=4*b-2
  let v:=d.v
  let w:=d.w0
  have hB:B=b • (1:E)+N:=by dsimp [N]; abel
  have hnon:d.a≠0:=by rw [ha]; exact one_ne_zero
  have haf:Affine A B 1 ε (-(2*b)) (b*b):=by
    have h:=affine_of_coordinates d q2 q1 q0 hnon hc
    rw [ha,hq,hp] at h
    exact h
  obtain ⟨hv,hy⟩:=first_coefficients d ha hd q2 q1 q0 hc
  rw [hq,hp] at hv hy
  have hP2:=spectral_square m d ht hg hd (-(2*b)) (b*b) haf hv hy
  by_cases hδ:δ=0
  · have rel:Relations A N s t:=full_relations A B ε b hδ haf hA hP2
    have long:∀l:List Bool,7≤l.length→word A N l=0:=
      seven_raw_zero A B ε b hTwo hδ haf hA hP2
    obtain ⟨hsi,t0,himg⟩:=normalized_image m d ht ha hd hTwo hi
    have g:Gen A N v w:=shifted_gen A B N b hB v w (fun S hs hv' hw'=>generated_W m d ht hg hd S hs hv' hw')
    have seeds:∀i:Fin 6,seedRows A N (2*b-1) (b+ε-1) v w i=0:=
      source_rows d b q2 q1 q0 ha hd hc hp hq
    by_cases hs:s=0
    · have hb:b+b=1:=by
        rcases mul_eq_zero.mp hδ with h|h
        · have he:b=ε:=sub_eq_zero.mp h
          dsimp [s] at hs
          rw [←he] at hs
          linear_combination hs
        · linear_combination h
      have he:ε=b:=by
        dsimp [s] at hs
        apply (mul_left_cancel₀ hTwo)
        linear_combination -hs+hb
      exfalso
      apply hsi
      change 1-2*ε=0
      rw [he]
      linear_combination -hb
    · let a:=(s^2)⁻¹ • A
      let n:=s⁻¹ • N
      let z:=s⁻¹ • w
      by_cases hb:2*b-1=0
      · let l:K:=(b+ε-1)/s
        have ht0:t=s*0:=by dsimp [t]; linear_combination 2*hb
        have hkl:s*l=b+ε-1:=by dsimp [l]; field_simp [hs]
        have hll:2*l= -1:=by
          apply (mul_left_cancel₀ hs)
          calc
            _=2*(s*l):=by ring
            _=2*(b+ε-1):=by rw [hkl]
            _=s*(-1):=by dsimp [s]; linear_combination 3*hb
        have rel':Relations A N s (s*0):=ht0 ▸ rel
        have hy':∀i:Fin 6,seedRows A N (s*0) (s*l) v w i=0:=by simpa [hb,hkl] using seeds
        obtain ⟨hr,hy2,hLong⟩:=normalized_scale A N s 0 0 l hs v w rel' hy' long
        have hy2':∀i:Fin 6,seedRows2 a n 0 (-1) v z i=0:=by simpa [a,n,z,hll] using hy2
        have hbhalf:b=1/2:=by apply mul_left_cancel₀ hTwo;rw [show (2:K)*(1/2)=1 from by field_simp [hTwo]];linear_combination hb
        have hss:s=1-2*ε:=by dsimp [s];linear_combination 2*hb
        have hscaled:z+(2:K) • v=n t0+a t0:=by
          change s⁻¹ • w+(2:K) • v=(s⁻¹ • N) t0+((s^2)⁻¹ • A) t0
          simpa [A,B,N,w,v,hbhalf,hss] using scaled_image A B v w t0 s hs (by
            simpa [A,B,w,v,hss] using himg)
        have g':Gen a n v z:=scaled_gen A N s hs v w g
        obtain ⟨h3,h2⟩:=RankFiveQ1IdempotentD0.sharp_three_words a n hr v z t0 hy2' hscaled hTwo g' hLong
        exact transport_scale A N B b s hs hB w 3 2 h3 h2
      · have hbe:b=ε:=sub_eq_zero.mp ((mul_eq_zero.mp hδ).resolve_right hb)
        have hk:2*b-1=s*1:=by dsimp [s]; rw [←hbe]; ring
        have hl:b+ε-1=s*1:=by rw [←hbe]; linear_combination hk
        have ht2:t=s*2:=by dsimp [s,t]; rw [←hbe]; ring
        have rel':Relations A N s (s*2):=ht2 ▸ rel
        have hy':∀i:Fin 6,seedRows A N (s*1) (s*1) v w i=0:=by simpa [hk,hl] using seeds
        obtain ⟨hr,hy2,hLong⟩:=normalized_scale A N s 2 1 1 hs v w rel' hy' long
        have hy2':∀i:Fin 6,seedRows2 a n 2 2 v z i=0:=by simpa [a,n,z] using hy2
        exact transport_scale A N B b s hs hB w 3 2
          (RankFiveQ1RepeatD2Coverage.operator_all a n hr hLong hTwo)
          (RankFiveQ1RepeatD2Coverage.source_all a n hr hLong v z hy2' hTwo)
  · have h2:=nonzero_two_words A B ε b hTwo hThree hδ haf hA hP2
    exact ⟨fun l hl=>h2 l (by omega),fun l hl=>by rw [h2 l (by omega),LinearMap.zero_apply]⟩

#print axioms normalized_repeated_three_idempotent
end RankFiveQ1IdempotentRepeated
