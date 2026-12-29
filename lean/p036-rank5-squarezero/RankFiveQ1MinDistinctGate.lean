import RankFiveQ1SemisimpleWords
import RankFiveQ1DistinctNilPart

noncomputable section
namespace RankFiveQ1MinDistinctGate
open RankFiveQ1DoubleWord RankFiveQ1SixWords RankFiveQ1WordRuns RankFiveQ1SemisimpleWords
open RankFiveQ1DistinctWordTheorem RankFiveQ1ThreeContinuation RankFiveQ1GeneralizedProjection RankFiveQ1DistinctNilPart
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

/-- All powers of B reduce to the two root tags after any A, and four
root/nil tags on the rightmost seed. Thus the exact short path
identities suffice for all raw word lengths. -/
theorem lift_gates (A B:E)(r s:K)(T:Projections B r s)
    (hJJ:T.J*T.J=0)(hJA:∀x,T.J (A x)=0)(w:W)
    (g:∀i j:Bool,∀x,A ((if i then T.P else T.Q) (A ((if j then T.P else T.Q) (A x))))=0)
    (h:∀i j:Bool,A ((if i then T.P else T.Q) (A ((if j then T.P else T.Q) w)))=0)
    (hn:∀i j:Bool,A ((if i then T.P else T.Q) (A ((if j then T.P else T.Q) (T.J w))))=0):
    (∀l:List Bool,3≤l.count true→word A B l=0)∧
    (∀l:List Bool,2≤l.count true→word A B l w=0):=by
  have gPP(x:W):A (T.P (A (T.P (A x))))=0:=g true true x
  have gPQ(x:W):A (T.P (A (T.Q (A x))))=0:=g true false x
  have gQP(x:W):A (T.Q (A (T.P (A x))))=0:=g false true x
  have gQQ(x:W):A (T.Q (A (T.Q (A x))))=0:=g false false x
  have g1(n:ℕ)(x:W):∃a b:K,(B^n) (A x)=a • T.P (A x)+b • T.Q (A x):=by
    obtain ⟨a,b,c,d,eq⟩:=power_split B r s T hJJ n
    refine ⟨a,b,?_⟩
    rw [eq]
    simp [LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,hJA]
  have hgen(i j:ℕ)(x:W):A ((B^i) (A ((B^j) (A x))))=0:=by
    obtain ⟨a,b,eq⟩:=g1 i ((B^j) (A x))
    obtain ⟨c,d,eq'⟩:=g1 j x
    rw [eq,eq']
    simp [map_add,map_smul,gPP,gPQ,gQP,gQQ]
  have hs(i j:ℕ):(A*B^i*A*B^j) w=0:=by
    change A ((B^i) (A ((B^j) w)))=0
    obtain ⟨a,b,eq⟩:=g1 i ((B^j) w)
    obtain ⟨c,d,e,f,eq'⟩:=power_split B r s T hJJ j
    rw [eq,eq']
    have hPP:A (T.P (A (T.P w)))=0:=h true true
    have hPQ:A (T.P (A (T.Q w)))=0:=h true false
    have hQP:A (T.Q (A (T.P w)))=0:=h false true
    have hQQ:A (T.Q (A (T.Q w)))=0:=h false false
    have nPP:A (T.P (A (T.P (T.J w))))=0:=hn true true
    have nPQ:A (T.P (A (T.Q (T.J w))))=0:=hn true false
    have nQP:A (T.Q (A (T.P (T.J w))))=0:=hn false true
    have nQQ:A (T.Q (A (T.Q (T.J w))))=0:=hn false false
    simp [LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,map_add,map_smul,hPP,hPQ,hQP,hQQ,nPP,nPQ,nQP,nQQ]
  refine ⟨?_,source_two_words A B w hs⟩
  intro l hl
  ext x
  exact three_word_zero A B x (fun i j k=>hgen i j ((B^k) x)) l hl

#print axioms lift_gates
end RankFiveQ1MinDistinctGate