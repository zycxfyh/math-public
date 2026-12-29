import RankFiveQ1RepeatedScale
import RankFiveQ1RepeatD2SourcePart31
import RankFiveQ1RepeatD2SourcePart32

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_AANNNN (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,false,false,false]) w=0 := by
  change (word A N [true,true,false,false,false,false]) w=0
  have p0:=source_AANNNN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_AANNNN

theorem source_ANANNN (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,false,false,false]) w=0 := by
  change (word A N [true,false,true,false,false,false]) w=0
  have p0:=source_ANANNN_part0 A N rel long v w hy hTwo
  have h:(2:K) • ((word A N [true,false,true,false,false,false]) w)=0:=by
    linear_combination (norm:=module) p0
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms source_ANANNN

end RankFiveQ1RepeatD2Cert
