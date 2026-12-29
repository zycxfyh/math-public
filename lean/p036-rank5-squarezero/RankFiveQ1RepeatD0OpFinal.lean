import RankFiveQ1RepeatedScale
import RankFiveQ1RepeatD0OpPart1
import RankFiveQ1RepeatD0OpPart2
import RankFiveQ1RepeatD0OpPart3
import RankFiveQ1RepeatD0OpPart4
import RankFiveQ1RepeatD0OpPart5
import RankFiveQ1RepeatD0OpPart6

noncomputable section
namespace RankFiveQ1RepeatD0Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem op_AAAA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,true,true,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,true,true,true]) x=0
  have p0:=op_AAAA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_AAAA

theorem op_AAANA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,true,true,false,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,true,true,false,true]) x=0
  have p0:=op_AAANA_part0 A N rel long hTwo x
  have p1:=op_AAANA_part1 A N rel long hTwo x
  have p2:=op_AAANA_part2 A N rel long hTwo x
  linear_combination (norm:=module) p0 + p1 + p2

#print axioms op_AAANA

theorem op_AANAA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,true,false,true,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,true,false,true,true]) x=0
  have p0:=op_AANAA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_AANAA

theorem op_ANAAA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,false,true,true,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,false,true,true,true]) x=0
  have p0:=op_ANAAA_part0 A N rel long hTwo x
  have p1:=op_ANAAA_part1 A N rel long hTwo x
  have p2:=op_ANAAA_part2 A N rel long hTwo x
  have h:(2:K) • ((word A N [true,false,true,true,true]) x)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms op_ANAAA

theorem op_AAANNA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,true,true,false,false,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,true,true,false,false,true]) x=0
  have p0:=op_AAANNA_part0 A N rel long hTwo x
  have p1:=op_AAANNA_part1 A N rel long hTwo x
  have p2:=op_AAANNA_part2 A N rel long hTwo x
  have h:(2:K) • ((word A N [true,true,true,false,false,true]) x)=0:=by
    linear_combination (norm:=module) p0 + p1 + p2
  exact (smul_eq_zero.mp h).resolve_left hTwo

#print axioms op_AAANNA

theorem op_AANANA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,true,false,true,false,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,true,false,true,false,true]) x=0
  have p0:=op_AANANA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_AANANA

theorem op_AANNAA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,true,false,false,true,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,true,false,false,true,true]) x=0
  have p0:=op_AANNAA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_AANNAA

theorem op_ANAANA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,false,true,true,false,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,false,true,true,false,true]) x=0
  have p0:=op_ANAANA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_ANAANA

theorem op_ANANAA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,false,true,false,true,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,false,true,false,true,true]) x=0
  have p0:=op_ANANAA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_ANANAA

theorem op_ANNAAA (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):
    word A N [true,false,false,true,true,true]=0 := by
  apply LinearMap.ext
  intro x
  change (word A N [true,false,false,true,true,true]) x=0
  have p0:=op_ANNAAA_part0 A N rel long hTwo x
  linear_combination (norm:=module) p0

#print axioms op_ANNAAA

end RankFiveQ1RepeatD0Cert
