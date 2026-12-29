import RankFiveQ1RepeatedScale
import RankFiveQ1RepeatD0SourcePart1
import RankFiveQ1RepeatD0SourcePart2
import RankFiveQ1RepeatD0SourcePart3
import RankFiveQ1RepeatD0SourcePart4
import RankFiveQ1RepeatD0SourcePart5
import RankFiveQ1RepeatD0SourcePart6
import RankFiveQ1RepeatD0SourcePart7
import RankFiveQ1RepeatD0SourcePart8
import RankFiveQ1RepeatD0SourcePart9
import RankFiveQ1RepeatD0SourcePart10
import RankFiveQ1RepeatD0SourcePart11
import RankFiveQ1RepeatD0SourcePart12
import RankFiveQ1RepeatD0SourcePart13
import RankFiveQ1RepeatD0SourcePart14
import RankFiveQ1RepeatD0SourcePart15
import RankFiveQ1RepeatD0SourcePart16
import RankFiveQ1RepeatD0SourcePart17
import RankFiveQ1RepeatD0SourcePart18
import RankFiveQ1RepeatD0SourcePart19
import RankFiveQ1RepeatD0SourcePart20
import RankFiveQ1RepeatD0SourcePart21

noncomputable section
namespace RankFiveQ1RepeatD0Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_AAA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,true]) w=0 := by
  change (word A N [true,true,true]) w=0
  have p0:=source_AAA_part0 A N rel long v w hy hTwo
  have p1:=source_AAA_part1 A N rel long v w hy hTwo
  have p2:=source_AAA_part2 A N rel long v w hy hTwo
  have p3:=source_AAA_part3 A N rel long v w hy hTwo
  have p4:=source_AAA_part4 A N rel long v w hy hTwo
  have p5:=source_AAA_part5 A N rel long v w hy hTwo
  have p6:=source_AAA_part6 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4 + p5 + p6

#print axioms source_AAA

theorem source_AAAN (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,true,false]) w=0 := by
  change (word A N [true,true,true,false]) w=0
  have p0:=source_AAAN_part0 A N rel long v w hy hTwo
  have p1:=source_AAAN_part1 A N rel long v w hy hTwo
  have p2:=source_AAAN_part2 A N rel long v w hy hTwo
  have p3:=source_AAAN_part3 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0 + p1 + p2 + p3

#print axioms source_AAAN

theorem source_AANA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,true]) w=0 := by
  change (word A N [true,true,false,true]) w=0
  have p0:=source_AANA_part0 A N rel long v w hy hTwo
  have p1:=source_AANA_part1 A N rel long v w hy hTwo
  have p2:=source_AANA_part2 A N rel long v w hy hTwo
  have p3:=source_AANA_part3 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0 + p1 + p2 + p3

#print axioms source_AANA

theorem source_ANAA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,true]) w=0 := by
  change (word A N [true,false,true,true]) w=0
  have p0:=source_ANAA_part0 A N rel long v w hy hTwo
  have p1:=source_ANAA_part1 A N rel long v w hy hTwo
  have p2:=source_ANAA_part2 A N rel long v w hy hTwo
  have p3:=source_ANAA_part3 A N rel long v w hy hTwo
  have p4:=source_ANAA_part4 A N rel long v w hy hTwo
  have p5:=source_ANAA_part5 A N rel long v w hy hTwo
  have p6:=source_ANAA_part6 A N rel long v w hy hTwo
  have p7:=source_ANAA_part7 A N rel long v w hy hTwo
  have p8:=source_ANAA_part8 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8

#print axioms source_ANAA

theorem source_AAANN (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,true,false,false]) w=0 := by
  change (word A N [true,true,true,false,false]) w=0
  have p0:=source_AAANN_part0 A N rel long v w hy hTwo
  have p1:=source_AAANN_part1 A N rel long v w hy hTwo
  have p2:=source_AAANN_part2 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0 + p1 + p2

#print axioms source_AAANN

theorem source_AANAN (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,true,false]) w=0 := by
  change (word A N [true,true,false,true,false]) w=0
  have p0:=source_AANAN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_AANAN

theorem source_AANNA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,false,true]) w=0 := by
  change (word A N [true,true,false,false,true]) w=0
  have p0:=source_AANNA_part0 A N rel long v w hy hTwo
  have p1:=source_AANNA_part1 A N rel long v w hy hTwo
  have p2:=source_AANNA_part2 A N rel long v w hy hTwo
  have p3:=source_AANNA_part3 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0 + p1 + p2 + p3

#print axioms source_AANNA

theorem source_ANAAN (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,true,false]) w=0 := by
  change (word A N [true,false,true,true,false]) w=0
  have p0:=source_ANAAN_part0 A N rel long v w hy hTwo
  have p1:=source_ANAAN_part1 A N rel long v w hy hTwo
  have p2:=source_ANAAN_part2 A N rel long v w hy hTwo
  have p3:=source_ANAAN_part3 A N rel long v w hy hTwo
  have h:(2:K) • ((word A N [true,false,true,true,false]) w)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms source_ANAAN

theorem source_ANANA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,false,true]) w=0 := by
  change (word A N [true,false,true,false,true]) w=0
  have p0:=source_ANANA_part0 A N rel long v w hy hTwo
  have p1:=source_ANANA_part1 A N rel long v w hy hTwo
  have p2:=source_ANANA_part2 A N rel long v w hy hTwo
  have p3:=source_ANANA_part3 A N rel long v w hy hTwo
  have h:(2:K) • ((word A N [true,false,true,false,true]) w)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms source_ANANA

theorem source_ANNAA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,true,true]) w=0 := by
  change (word A N [true,false,false,true,true]) w=0
  have p0:=source_ANNAA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANNAA

theorem source_AAANNN (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,true,false,false,false]) w=0 := by
  change (word A N [true,true,true,false,false,false]) w=0
  have p0:=source_AAANNN_part0 A N rel long v w hy hTwo
  have p1:=source_AAANNN_part1 A N rel long v w hy hTwo
  have p2:=source_AAANNN_part2 A N rel long v w hy hTwo
  have h:(2:K) • ((word A N [true,true,true,false,false,false]) w)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms source_AAANNN

theorem source_AANANN (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,true,false,false]) w=0 := by
  change (word A N [true,true,false,true,false,false]) w=0
  have p0:=source_AANANN_part0 A N rel long v w hy hTwo
  have p1:=source_AANANN_part1 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0 + p1

#print axioms source_AANANN

theorem source_AANNAN (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,false,true,false]) w=0 := by
  change (word A N [true,true,false,false,true,false]) w=0
  have p0:=source_AANNAN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_AANNAN

theorem source_AANNNA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,false,false,true]) w=0 := by
  change (word A N [true,true,false,false,false,true]) w=0
  have p0:=source_AANNNA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_AANNNA

theorem source_ANAANN (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,true,false,false]) w=0 := by
  change (word A N [true,false,true,true,false,false]) w=0
  have p0:=source_ANAANN_part0 A N rel long v w hy hTwo
  have p1:=source_ANAANN_part1 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0 + p1

#print axioms source_ANAANN

theorem source_ANANAN (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,false,true,false]) w=0 := by
  change (word A N [true,false,true,false,true,false]) w=0
  have p0:=source_ANANAN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANANAN

theorem source_ANANNA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,false,false,true]) w=0 := by
  change (word A N [true,false,true,false,false,true]) w=0
  have p0:=source_ANANNA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANANNA

theorem source_ANNAAN (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,true,true,false]) w=0 := by
  change (word A N [true,false,false,true,true,false]) w=0
  have p0:=source_ANNAAN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANNAAN

theorem source_ANNANA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,true,false,true]) w=0 := by
  change (word A N [true,false,false,true,false,true]) w=0
  have p0:=source_ANNANA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANNANA

theorem source_ANNNAA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,false,true,true]) w=0 := by
  change (word A N [true,false,false,false,true,true]) w=0
  have p0:=source_ANNNAA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANNNAA

end RankFiveQ1RepeatD0Cert
