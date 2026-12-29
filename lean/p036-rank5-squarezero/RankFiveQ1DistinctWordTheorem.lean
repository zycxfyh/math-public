import RankFiveQ1DistinctSeedWords
import RankFiveQ1NormalizeWords

noncomputable section
namespace RankFiveQ1DistinctWordTheorem
open RankFiveAffineRelation RankFiveInvariantTransfer RankFiveQ1RestrictedCoefficients
open RankFiveQ1DistinctGlobalWords RankFiveQ1DistinctSeedWords RankFiveQ1DistinctTail
open RankFiveQ1SpectralSquare RankFiveQ1DoubleWord RankFiveQ1WordRuns RankFiveQ1SixWords
open RankFiveAmbientCoordinates RankFiveAmbientRank RankFiveBlockModel RankFiveRelationBridge
open RankFiveQ1NormalizeWords RankFiveSharpThreeNormalize
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem all_false (l:List Bool)(h:l.count true=0):l=List.replicate l.length false:=by
  induction l with
  | nil => rfl
  | cons b t ih =>
    cases b
    · have hh:t.count true=0:=by simpa using h
      change false::t=false::List.replicate t.length false; exact congrArg (List.cons false) (ih hh)
    · simp at h

theorem three_word_zero (A B:E)(w:W)
    (h:∀i j k:ℕ,(A*B^i*A*B^j*A*B^k) w=0)
    (l:List Bool)(hl:3≤l.count true):word A B l w=0 := by
  obtain ⟨p,q,hpq,hq⟩:=split_count l 3 hl
  obtain ⟨n,t,ht⟩:=first_A q (by omega)
  rw [ht,block_count] at hq
  obtain ⟨i,u,hu⟩:=first_A t (by omega)
  rw [hu,block_count] at hq
  obtain ⟨j,v,hv⟩:=first_A u (by omega)
  rw [hv,block_count] at hq
  have hz:v.count true=0:=by omega
  have hlast:=all_false v hz
  rw [hpq,ht,hu,hv,hlast]
  simp only [word_append,word,letter,ite_true,run_word]
  have he:word A B p*(B^n*(A*(B^i*(A*(B^j*(A*B^v.length))))))=
      (word A B p*B^n)*(A*B^i*A*B^j*A*B^v.length):=by noncomm_ring
  rw [he,Module.End.mul_apply,h,map_zero]

theorem normalized_words [Infinite K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (ha:d.a=1)(hd:d.d0=0)(hTwo:(2:K)≠0)(hA:FourZero d.A)
    (q2 q1 q0 r s:K)(hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(r+s))(hq:q1+d.ε*(q2+d.ε)=r*s)(hrs:r≠s):
    (∀l:List Bool,4≤l.count true→word d.A d.B l=0) ∧
    (∀l:List Bool,3≤l.count true→word d.A d.B l d.w0=0) := by
  have hnon:d.a≠0:=by rw [ha]; exact one_ne_zero
  have haf:Affine d.A d.B 1 d.ε (-(r+s)) (r*s):=by
    have h:=affine_of_coordinates d q2 q1 q0 hnon hc; rw [ha,hq,hp] at h; exact h
  obtain ⟨hv,hy⟩:=first_coefficients d ha hd q2 q1 q0 hc
  rw [hq,hp] at hv hy
  have hP2:=spectral_square m d ht hg hd (-(r+s)) (r*s) haf hv hy
  obtain ⟨hv',hy1,hy3,hw⟩:=source_coefficients d r s q2 q1 q0 ha hd hc hp hq
  exact ⟨distinct_full_four_words d.A d.B d.ε r s hrs hTwo haf hA hP2,
    three_word_zero d.A d.B d.w0 (seed_three_runs d.A d.B d.ε r s hrs hTwo haf hA hP2 d.v d.w0 hv' hy1 hy3 hw)⟩

/-- True original q1 table, rank and monogenicity; the chosen train
cubic relation has distinct quadratic roots. Normalize using the actual
same-algebra linear equivalence, then transport every word and seed. -/
theorem original_distinct_words [Infinite K] [FiniteDimensional K W]
    (m:Mul K (Space K W))(d:Data K W)(ht:Table m d)(hg:Generated m)
    (hr:RankAtMostFive m weight)(hTwo:(2:K)≠0)
    (q2 q1 q0 r s:K)(hc:CubicRelation d q2 q1 q0)
    (hp:q2+d.ε=-(r+s))(hq:q1+d.ε*(q2+d.ε)=r*s)(hrs:r≠s):
    (∀l:List Bool,4≤l.count true→word d.A d.B l=0) ∧
    (∀l:List Bool,3≤l.count true→word d.A d.B l d.w0=0) := by
  have han:=scalar_a_nonzero m d ht hg
  have hA:=train_four_zero m d ht hTwo (rank_pad m weight hr)
  let nd:=RankFiveSharpThreeNormalize.normalize d
  let nm:=pull m (frame d han)
  have hAn:FourZero nd.A:=by
    intro x
    simp [nd,RankFiveSharpThreeNormalize.normalize,LinearMap.smul_apply,map_smul,smul_smul,hA x]
  obtain ⟨h4,h3⟩:=normalized_words nm nd (pull_table m d ht han) (pull_generated m d hg han)
    rfl rfl hTwo hAn q2 q1 q0 r s (normalize_relation d han q2 q1 q0 hc) hp hq hrs
  have h4':∀l:List Bool,4≤l.count true→word d.A d.B l=0:=by
    intro l hl
    have hh:=h4 l hl
    change word (d.a • d.A) d.B l=0 at hh
    rw [scale_word] at hh
    exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ han)
  refine ⟨h4',?_⟩
  intro l hl
  have hh:=h3 l hl
  change word (d.a • d.A) d.B l (d.a^2 • d.w0+(2*d.a) • d.A d.d0)=0 at hh
  rw [scale_word,LinearMap.smul_apply] at hh
  have hh':word d.A d.B l (d.a^2 • d.w0+(2*d.a) • d.A d.d0)=0:=(smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ han)
  have hcnt:4≤(l++[true]).count true:=by simp [List.count_append]; omega
  have hhA:word d.A d.B l (d.A d.d0)=0:=by
    have he:=congrArg (fun f:E=>f d.d0) (h4' (l++[true]) hcnt)
    rw [word_append] at he
    simpa [word,letter,Module.End.mul_apply] using he
  rw [map_add,map_smul,map_smul,hhA,smul_zero,add_zero] at hh'
  exact (smul_eq_zero.mp hh').resolve_left (pow_ne_zero _ han)

#print axioms three_word_zero
#print axioms normalized_words
#print axioms original_distinct_words
end RankFiveQ1DistinctWordTheorem
