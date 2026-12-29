import RankFiveQ1RepeatedScale
import RankFiveQ1RepeatD2SourcePart32

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_ANNANN (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,true,false,false]) w=0 := by
  change (word A N [true,false,false,true,false,false]) w=0
  have p0:=source_ANNANN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANNANN

theorem source_ANNNAN (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,false,true,false]) w=0 := by
  change (word A N [true,false,false,false,true,false]) w=0
  have p0:=source_ANNNAN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANNNAN

end RankFiveQ1RepeatD2Cert
