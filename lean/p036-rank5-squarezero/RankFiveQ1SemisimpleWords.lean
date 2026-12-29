import RankFiveQ1SemisimpleSeed

noncomputable section
namespace RankFiveQ1SemisimpleWords
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1DistinctProjection RankFiveQ1SemisimpleCore RankFiveQ1SemisimpleSeed
open RankFiveQ1RestrictedAlternating RankFiveQ1ThreeContinuation RankFiveQ1DistinctSeedWords
open RankFiveQ1WordRuns RankFiveQ1SixWords RankFiveQ1DoubleWord RankFiveQ1DistinctWordTheorem
open RankFiveBlockModel RankFiveRelationBridge RankFiveQ1SpectralSquare
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_two_words (A B:E)(w:W)
    (h:∀i j:ℕ,(A*B^i*A*B^j) w=0)
    (l:List Bool)(hl:2≤l.count true):word A B l w=0 := by
  obtain ⟨p,q,hpq,hq⟩:=split_count l 2 hl
  obtain ⟨n,t,ht⟩:=first_A q (by omega)
  rw [ht,block_count] at hq
  obtain ⟨i,u,hu⟩:=first_A t (by omega)
  rw [hu,block_count] at hq
  have hz:u.count true=0:=by omega
  have hlast:=all_false u hz
  rw [hpq,ht,hu,hlast]
  simp only [word_append,word,letter,ite_true,run_word]
  have he:word A B p*(B^n*(A*(B^i*(A*B^u.length))))=
      (word A B p*B^n)*(A*B^i*A*B^u.length):=by noncomm_ring
  rw [he,Module.End.mul_apply,h,map_zero]

theorem all_words [Infinite K] [FiniteDimensional K W]
    (A B:E)(ε r s:K)(hrs:r≠s)(hTwo:(2:K)≠0)
    (hp:∀x,quad B (-(r+s)) (r*s) x=0)
    (ha:Affine A B 1 ε (-(r+s)) (r*s))(hA:FourZero A)
    (v w:W)
    (h1:crossLinear A B (-(r+s)) v=0)
    (h2:crossLinear A B (-(r+s)) ((2:K) • B v-v+w)+A (A v)=0)
    (h3:crossLinear A B (-(r+s)) (B w+(ε-1) • w+(2:K) • A v)+
      A (A ((2:K) • B v-v+w))=0)
    (h4:crossLinear A B (-(r+s)) (A w)+A (A (B w+(ε-1) • w+(2:K) • A v))=0):
    (∀l:List Bool,3≤l.count true→word A B l=0) ∧
    (∀l:List Bool,2≤l.count true→word A B l w=0) := by
  let T:=pair B r s hrs hp
  let P:=T.P
  let Q:=T.Q
  let U:=P*A*Q
  let V:=Q*A*P
  have H:=core A B ε r s hrs T hp ha hA
  have cube:=cube_zero A B ε r s hrs T H
  obtain ⟨hSwP,hSwQ⟩:=source_square A B ε r s hrs hTwo T H v w h1 h2 h3 h4
  obtain ⟨_,_,hAP,hAQ⟩:=restricted_alternating A B ε r s hrs T hp ha hA
  have hpq:P+Q=1:=by ext x; exact T.sum x
  have hUU:U*U=0:=by ext x; change P (A (Q (P (A (Q x)))))=0;rw [T.QP,map_zero,map_zero]
  have hVV:V*V=0:=by ext x; change Q (A (P (Q (A (P x)))))=0;rw [T.PQ,map_zero,map_zero]
  have hPV:P*V=0:=by ext x; change P (Q (A (P x)))=0; exact T.PQ _
  have hPU:P*U=U:=by ext x; change P (P (A (Q x)))=P (A (Q x)); exact T.PP _
  have hgen(i j:ℕ)(x:W):A ((B^i) (A ((B^j) (A x))))=0:=by
    have gate(i j:Bool):A ((if i then P else Q) (A ((if j then P else Q) (A x))))=0:=
      three_gate A P Q U V hpq hAP hAQ hVV hUU hPV hPU x (cube x) i j
    have gPP:A (T.P (A (T.P (A x))))=0:=gate true true
    have gPQ:A (T.P (A (T.Q (A x))))=0:=gate true false
    have gQP:A (T.Q (A (T.P (A x))))=0:=gate false true
    have gQQ:A (T.Q (A (T.Q (A x))))=0:=gate false false
    simp only [pair_pow B r s T,map_add,map_smul]
    simp [gPP,gPQ,gQP,gQQ]
  have hseed(i j:ℕ):(A*B^i*A*B^j) w=0:=by
    have gPP:A (T.P (A (T.P w)))=0:=two_gate A P Q U V hpq hAP hAQ hPV hPU (P w) hSwP true
    have gQP:A (T.Q (A (T.P w)))=0:=two_gate A P Q U V hpq hAP hAQ hPV hPU (P w) hSwP false
    have gPQ:A (T.P (A (T.Q w)))=0:=two_gate A P Q U V hpq hAP hAQ hPV hPU (Q w) hSwQ true
    have gQQ:A (T.Q (A (T.Q w)))=0:=two_gate A P Q U V hpq hAP hAQ hPV hPU (Q w) hSwQ false
    change A ((B^i) (A ((B^j) w)))=0
    simp only [pair_pow B r s T,map_add,map_smul]
    simp [gPP,gQP,gPQ,gQQ]
  refine ⟨?_,source_two_words A B w hseed⟩
  intro l hl
  ext x
  exact three_word_zero A B x (fun i j k=>hgen i j ((B^k) x)) l hl

/-- Actual normalized source constraints from the original cubic
relation with P(B)=0, not a hypothetical source polynomial. -/
theorem normalized [Infinite K] [FiniteDimensional K W]
    (d:Data K W)(r s q2 q1 q0:K)(hrs:r≠s)(hTwo:(2:K)≠0)
    (ha:d.a=1)(hd:d.d0=0)(hA:FourZero d.A)
    (hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(r+s))(hq:q1+d.ε*(q2+d.ε)=r*s)
    (hP:∀x,quad d.B (-(r+s)) (r*s) x=0):
    (∀l:List Bool,3≤l.count true→word d.A d.B l=0) ∧
    (∀l:List Bool,2≤l.count true→word d.A d.B l d.w0=0) := by
  have hnon:d.a≠0:=by rw [ha]; exact one_ne_zero
  have haf:Affine d.A d.B 1 d.ε (-(r+s)) (r*s):=by
    have h:=affine_of_coordinates d q2 q1 q0 hnon hc
    rw [ha,hq,hp] at h
    exact h
  have h(t:K):∑i,t^i.val • tailCoeffs d (-(r+s)) (r*s) i=0:=by
    rw [tail_expand,←normalized_tail d ha hd t,←hp,←hq]
    exact quad_tail_zero d q2 q1 q0 hnon hc t 0
  have h1:=coefficients_zero _ h 1
  have h2:=coefficients_zero _ h 2
  have h3:=coefficients_zero _ h 3
  have h4:=coefficients_zero _ h 4
  change quad d.B (-(r+s)) (r*s) (y1 d)+mixed d (-(r+s)) d.v=0 at h1
  change quad d.B (-(r+s)) (r*s) (y2 d)+mixed d (-(r+s)) (y1 d)+d.A (d.A d.v)=0 at h2
  change quad d.B (-(r+s)) (r*s) (y3 d)+mixed d (-(r+s)) (y2 d)+d.A (d.A (y1 d))=0 at h3
  change mixed d (-(r+s)) (y3 d)+d.A (d.A (y2 d))=0 at h4
  rw [hP,zero_add] at h1 h2 h3
  exact all_words d.A d.B d.ε r s hrs hTwo hP haf hA d.v d.w0 h1 h2 h3 h4

#print axioms source_two_words
#print axioms all_words
#print axioms normalized
end RankFiveQ1SemisimpleWords
