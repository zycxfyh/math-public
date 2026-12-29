import RankFiveQ1RepeatedScale
import RankFiveQ1RepeatD2SourcePart10
import RankFiveQ1RepeatD2SourcePart11
import RankFiveQ1RepeatD2SourcePart12
import RankFiveQ1RepeatD2SourcePart13
import RankFiveQ1RepeatD2SourcePart14
import RankFiveQ1RepeatD2SourcePart15
import RankFiveQ1RepeatD2SourcePart16
import RankFiveQ1RepeatD2SourcePart17
import RankFiveQ1RepeatD2SourcePart18

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_ANA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true]) w=0 := by
  change (word A N [true,false,true]) w=0
  have p0:=source_ANA_part0 A N rel long v w hy hTwo
  have p1:=source_ANA_part1 A N rel long v w hy hTwo
  have p2:=source_ANA_part2 A N rel long v w hy hTwo
  have p3:=source_ANA_part3 A N rel long v w hy hTwo
  have p4:=source_ANA_part4 A N rel long v w hy hTwo
  have p5:=source_ANA_part5 A N rel long v w hy hTwo
  have p6:=source_ANA_part6 A N rel long v w hy hTwo
  have p7:=source_ANA_part7 A N rel long v w hy hTwo
  have p8:=source_ANA_part8 A N rel long v w hy hTwo
  have p9:=source_ANA_part9 A N rel long v w hy hTwo
  have p10:=source_ANA_part10 A N rel long v w hy hTwo
  have p11:=source_ANA_part11 A N rel long v w hy hTwo
  have p12:=source_ANA_part12 A N rel long v w hy hTwo
  have h:(4:K) • ((word A N [true,false,true]) w)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12
  have hFour:(4:K)≠0:=by
    have e:(4:K)=2*2:=by ring
    rw [e]; exact mul_ne_zero hTwo hTwo
  exact (smul_eq_zero.mp h).resolve_left hFour

#print axioms source_ANA

theorem source_AANN (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,false]) w=0 := by
  change (word A N [true,true,false,false]) w=0
  have p0:=source_AANN_part0 A N rel long v w hy hTwo
  have p1:=source_AANN_part1 A N rel long v w hy hTwo
  have p2:=source_AANN_part2 A N rel long v w hy hTwo
  have p3:=source_AANN_part3 A N rel long v w hy hTwo
  have p4:=source_AANN_part4 A N rel long v w hy hTwo
  have p5:=source_AANN_part5 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4 + p5

#print axioms source_AANN

end RankFiveQ1RepeatD2Cert
