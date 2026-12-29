import RankFiveQ1RepeatedScale
import RankFiveQ1RepeatD2SourcePart18
import RankFiveQ1RepeatD2SourcePart19
import RankFiveQ1RepeatD2SourcePart20
import RankFiveQ1RepeatD2SourcePart21
import RankFiveQ1RepeatD2SourcePart22
import RankFiveQ1RepeatD2SourcePart23
import RankFiveQ1RepeatD2SourcePart24
import RankFiveQ1RepeatD2SourcePart25
import RankFiveQ1RepeatD2SourcePart26
import RankFiveQ1RepeatD2SourcePart27

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_ANAN (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,false]) w=0 := by
  change (word A N [true,false,true,false]) w=0
  have p0:=source_ANAN_part0 A N rel long v w hy hTwo
  have p1:=source_ANAN_part1 A N rel long v w hy hTwo
  have p2:=source_ANAN_part2 A N rel long v w hy hTwo
  have p3:=source_ANAN_part3 A N rel long v w hy hTwo
  have p4:=source_ANAN_part4 A N rel long v w hy hTwo
  have p5:=source_ANAN_part5 A N rel long v w hy hTwo
  have p6:=source_ANAN_part6 A N rel long v w hy hTwo
  have p7:=source_ANAN_part7 A N rel long v w hy hTwo
  have p8:=source_ANAN_part8 A N rel long v w hy hTwo
  have p9:=source_ANAN_part9 A N rel long v w hy hTwo
  have p10:=source_ANAN_part10 A N rel long v w hy hTwo
  have p11:=source_ANAN_part11 A N rel long v w hy hTwo
  have h:(4:K) • ((word A N [true,false,true,false]) w)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11
  have hFour:(4:K)≠0:=by
    have e:(4:K)=2*2:=by ring
    rw [e]; exact mul_ne_zero hTwo hTwo
  exact (smul_eq_zero.mp h).resolve_left hFour

#print axioms source_ANAN

theorem source_ANNA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,true]) w=0 := by
  change (word A N [true,false,false,true]) w=0
  have p0:=source_ANNA_part0 A N rel long v w hy hTwo
  have p1:=source_ANNA_part1 A N rel long v w hy hTwo
  have p2:=source_ANNA_part2 A N rel long v w hy hTwo
  have p3:=source_ANNA_part3 A N rel long v w hy hTwo
  have p4:=source_ANNA_part4 A N rel long v w hy hTwo
  have p5:=source_ANNA_part5 A N rel long v w hy hTwo
  have p6:=source_ANNA_part6 A N rel long v w hy hTwo
  have h:(4:K) • ((word A N [true,false,false,true]) w)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4 + p5 + p6
  have hFour:(4:K)≠0:=by
    have e:(4:K)=2*2:=by ring
    rw [e]; exact mul_ne_zero hTwo hTwo
  exact (smul_eq_zero.mp h).resolve_left hFour

#print axioms source_ANNA

end RankFiveQ1RepeatD2Cert
