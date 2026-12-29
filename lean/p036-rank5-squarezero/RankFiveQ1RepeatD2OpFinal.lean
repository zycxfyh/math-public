import RankFiveQ1RepeatedScale
import RankFiveQ1RepeatD2OpPart1
import RankFiveQ1RepeatD2OpPart2
import RankFiveQ1RepeatD2OpPart3
import RankFiveQ1RepeatD2OpPart4
import RankFiveQ1RepeatD2OpPart5
import RankFiveQ1RepeatD2OpPart6
import RankFiveQ1RepeatD2OpPart7
import RankFiveQ1RepeatD2OpPart8
import RankFiveQ1RepeatD2OpPart9
import RankFiveQ1RepeatD2OpPart10
import RankFiveQ1RepeatD2OpPart11
import RankFiveQ1RepeatD2OpPart12
import RankFiveQ1RepeatD2OpPart13

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem op_AAA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,true,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,true,true]) x=0
  have p0:=op_AAA_part0 A N rel long hTwo x
  have p1:=op_AAA_part1 A N rel long hTwo x
  have p2:=op_AAA_part2 A N rel long hTwo x
  have p3:=op_AAA_part3 A N rel long hTwo x
  have p4:=op_AAA_part4 A N rel long hTwo x
  have p5:=op_AAA_part5 A N rel long hTwo x
  have h:(4:K) • ((word A N [true,true,true]) x)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4 + p5
  have hFour:(4:K)≠0:=by
    have e:(4:K)=2*2:=by ring
    rw [e]; exact mul_ne_zero hTwo hTwo
  exact (smul_eq_zero.mp h).resolve_left hFour

#print axioms op_AAA

theorem op_AANA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,true,false,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,true,false,true]) x=0
  have p0:=op_AANA_part0 A N rel long hTwo x
  have p1:=op_AANA_part1 A N rel long hTwo x
  have p2:=op_AANA_part2 A N rel long hTwo x
  have p3:=op_AANA_part3 A N rel long hTwo x
  have p4:=op_AANA_part4 A N rel long hTwo x
  have h:(2:K) • ((word A N [true,true,false,true]) x)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms op_AANA

theorem op_ANAA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,false,true,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,false,true,true]) x=0
  have p0:=op_ANAA_part0 A N rel long hTwo x
  have p1:=op_ANAA_part1 A N rel long hTwo x
  have p2:=op_ANAA_part2 A N rel long hTwo x
  have p3:=op_ANAA_part3 A N rel long hTwo x
  have p4:=op_ANAA_part4 A N rel long hTwo x
  have p5:=op_ANAA_part5 A N rel long hTwo x
  have h:(4:K) • ((word A N [true,false,true,true]) x)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4 + p5
  have hFour:(4:K)≠0:=by
    have e:(4:K)=2*2:=by ring
    rw [e]; exact mul_ne_zero hTwo hTwo
  exact (smul_eq_zero.mp h).resolve_left hFour

#print axioms op_ANAA

theorem op_AANNA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,true,false,false,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,true,false,false,true]) x=0
  have p0:=op_AANNA_part0 A N rel long hTwo x
  have p1:=op_AANNA_part1 A N rel long hTwo x
  have p2:=op_AANNA_part2 A N rel long hTwo x
  have p3:=op_AANNA_part3 A N rel long hTwo x
  have p4:=op_AANNA_part4 A N rel long hTwo x
  have h:(2:K) • ((word A N [true,true,false,false,true]) x)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms op_AANNA

theorem op_ANANA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,false,true,false,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,false,true,false,true]) x=0
  have p0:=op_ANANA_part0 A N rel long hTwo x
  have p1:=op_ANANA_part1 A N rel long hTwo x
  have p2:=op_ANANA_part2 A N rel long hTwo x
  have p3:=op_ANANA_part3 A N rel long hTwo x
  have p4:=op_ANANA_part4 A N rel long hTwo x
  have h:(2:K) • ((word A N [true,false,true,false,true]) x)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2 + p3 + p4
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms op_ANANA

theorem op_ANNAA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,false,false,true,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,false,false,true,true]) x=0
  have p0:=op_ANNAA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_ANNAA

theorem op_AANNNA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,true,false,false,false,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,true,false,false,false,true]) x=0
  have p0:=op_AANNNA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_AANNNA

theorem op_ANANNA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,false,true,false,false,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,false,true,false,false,true]) x=0
  have p0:=op_ANANNA_part0 A N rel long hTwo x
  have h:(2:K) • ((word A N [true,false,true,false,false,true]) x)=0:=by
    linear_combination (norm:=module) p0
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms op_ANANNA

theorem op_ANNANA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,false,false,true,false,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,false,false,true,false,true]) x=0
  have p0:=op_ANNANA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_ANNANA

theorem op_ANNNAA (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,false,false,false,true,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,false,false,false,true,true]) x=0
  have p0:=op_ANNNAA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_ANNNAA

end RankFiveQ1RepeatD2Cert
