import RankFiveQ1RepeatedLongWords
import RankFiveQ1RepeatSZeroSourcePart1
import RankFiveQ1RepeatSZeroSourcePart2
import RankFiveQ1RepeatSZeroSourcePart3
import RankFiveQ1RepeatSZeroSourcePart4

noncomputable section
namespace RankFiveQ1RepeatSZeroCert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord 
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_AAA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,true]) w=0 := by
  change (word A N [true,true,true]) w=0
  have p0:=source_AAA_part0 A N rel long v w hy hTwo
  have p1:=source_AAA_part1 A N rel long v w hy hTwo
  have h:(2:K) • ((word A N [true,true,true]) w)=0:=by
    linear_combination (norm:=module) p0 + p1
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms source_AAA

theorem source_AAAN (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,true,false]) w=0 := by
  change (word A N [true,true,true,false]) w=0
  have p0:=source_AAAN_part0 A N rel long v w hy hTwo
  have h:(4:K) • ((word A N [true,true,true,false]) w)=0:=by
    linear_combination (norm:=module) p0
  have hFour:(4:K)≠0:=by
    have e:(4:K)=2*2:=by ring
    rw [e]; exact mul_ne_zero hTwo hTwo
  exact (smul_eq_zero.mp h).resolve_left hFour

#print axioms source_AAAN

theorem source_AANA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,true]) w=0 := by
  change (word A N [true,true,false,true]) w=0
  have p0:=source_AANA_part0 A N rel long v w hy hTwo
  have h:(4:K) • ((word A N [true,true,false,true]) w)=0:=by
    linear_combination (norm:=module) p0
  have hFour:(4:K)≠0:=by
    have e:(4:K)=2*2:=by ring
    rw [e]; exact mul_ne_zero hTwo hTwo
  exact (smul_eq_zero.mp h).resolve_left hFour

#print axioms source_AANA

theorem source_ANAA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,true]) w=0 := by
  change (word A N [true,false,true,true]) w=0
  have p0:=source_ANAA_part0 A N rel long v w hy hTwo
  have p1:=source_ANAA_part1 A N rel long v w hy hTwo
  have h:(2:K) • ((word A N [true,false,true,true]) w)=0:=by
    linear_combination (norm:=module) p0 + p1
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms source_ANAA

theorem source_AAANN (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,true,false,false]) w=0 := by
  change (word A N [true,true,true,false,false]) w=0
  have p0:=source_AAANN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_AAANN

theorem source_AANAN (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,true,false]) w=0 := by
  change (word A N [true,true,false,true,false]) w=0
  have p0:=source_AANAN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_AANAN

theorem source_AANNA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,false,true]) w=0 := by
  change (word A N [true,true,false,false,true]) w=0
  have p0:=source_AANNA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_AANNA

theorem source_ANAAN (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,true,false]) w=0 := by
  change (word A N [true,false,true,true,false]) w=0
  have p0:=source_ANAAN_part0 A N rel long v w hy hTwo
  have h:(4:K) • ((word A N [true,false,true,true,false]) w)=0:=by
    linear_combination (norm:=module) p0
  have hFour:(4:K)≠0:=by
    have e:(4:K)=2*2:=by ring
    rw [e]; exact mul_ne_zero hTwo hTwo
  exact (smul_eq_zero.mp h).resolve_left hFour

#print axioms source_ANAAN

theorem source_ANANA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,false,true]) w=0 := by
  change (word A N [true,false,true,false,true]) w=0
  have p0:=source_ANANA_part0 A N rel long v w hy hTwo
  have h:(4:K) • ((word A N [true,false,true,false,true]) w)=0:=by
    linear_combination (norm:=module) p0
  have hFour:(4:K)≠0:=by
    have e:(4:K)=2*2:=by ring
    rw [e]; exact mul_ne_zero hTwo hTwo
  exact (smul_eq_zero.mp h).resolve_left hFour

#print axioms source_ANANA

theorem source_ANNAA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,true,true]) w=0 := by
  change (word A N [true,false,false,true,true]) w=0
  have p0:=source_ANNAA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANNAA

theorem source_AAANNN (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,true,false,false,false]) w=0 := by
  change (word A N [true,true,true,false,false,false]) w=0
  have p0:=source_AAANNN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_AAANNN

theorem source_AANANN (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,true,false,false]) w=0 := by
  change (word A N [true,true,false,true,false,false]) w=0
  have p0:=source_AANANN_part0 A N rel long v w hy hTwo
  have h:(2:K) • ((word A N [true,true,false,true,false,false]) w)=0:=by
    linear_combination (norm:=module) p0
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms source_AANANN

theorem source_AANNAN (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,false,true,false]) w=0 := by
  change (word A N [true,true,false,false,true,false]) w=0
  have p0:=source_AANNAN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_AANNAN

theorem source_AANNNA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,true,false,false,false,true]) w=0 := by
  change (word A N [true,true,false,false,false,true]) w=0
  have p0:=source_AANNNA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_AANNNA

theorem source_ANAANN (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,true,false,false]) w=0 := by
  change (word A N [true,false,true,true,false,false]) w=0
  have p0:=source_ANAANN_part0 A N rel long v w hy hTwo
  have h:(2:K) • ((word A N [true,false,true,true,false,false]) w)=0:=by
    linear_combination (norm:=module) p0
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms source_ANAANN

theorem source_ANANAN (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,false,true,false]) w=0 := by
  change (word A N [true,false,true,false,true,false]) w=0
  have p0:=source_ANANAN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANANAN

theorem source_ANANNA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,true,false,false,true]) w=0 := by
  change (word A N [true,false,true,false,false,true]) w=0
  have p0:=source_ANANNA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANANNA

theorem source_ANNAAN (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,true,true,false]) w=0 := by
  change (word A N [true,false,false,true,true,false]) w=0
  have p0:=source_ANNAAN_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANNAAN

theorem source_ANNANA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,true,false,true]) w=0 := by
  change (word A N [true,false,false,true,false,true]) w=0
  have p0:=source_ANNANA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANNANA

theorem source_ANNNAA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0)
    (hTwo:(2:K)≠0):
    (word A N [true,false,false,false,true,true]) w=0 := by
  change (word A N [true,false,false,false,true,true]) w=0
  have p0:=source_ANNNAA_part0 A N rel long v w hy hTwo
  linear_combination (norm:=module) p0

#print axioms source_ANNNAA

end RankFiveQ1RepeatSZeroCert
