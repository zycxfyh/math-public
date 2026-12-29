import RankFiveQ1RepeatedScale
import RankFiveQ1RepeatD2SourcePart27
import RankFiveQ1RepeatD2SourcePart28
import RankFiveQ1RepeatD2SourcePart29
import RankFiveQ1RepeatD2SourcePart30
import RankFiveQ1RepeatD2SourcePart31

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_AANNN (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,false,false]) w=0 := by
  change (word A N [true,true,false,false,false]) w=0
  have p0:=source_AANNN_part0 A N rel long v w hy hTwo
  have p1:=source_AANNN_part1 A N rel long v w hy hTwo
  have p2:=source_AANNN_part2 A N rel long v w hy hTwo
  have p3:=source_AANNN_part3 A N rel long v w hy hTwo
  have p4:=source_AANNN_part4 A N rel long v w hy hTwo
  have h:(2:K) • ((word A N [true,true,false,false,false]) w)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms source_AANNN

theorem source_ANANN (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,false,false]) w=0 := by
  change (word A N [true,false,true,false,false]) w=0
  have p0:=source_ANANN_part0 A N rel long v w hy hTwo
  have p1:=source_ANANN_part1 A N rel long v w hy hTwo
  have p2:=source_ANANN_part2 A N rel long v w hy hTwo
  have p3:=source_ANANN_part3 A N rel long v w hy hTwo
  have p4:=source_ANANN_part4 A N rel long v w hy hTwo
  have h:(2:K) • ((word A N [true,false,true,false,false]) w)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms source_ANANN

end RankFiveQ1RepeatD2Cert
