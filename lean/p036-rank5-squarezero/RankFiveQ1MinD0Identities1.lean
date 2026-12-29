import RankFiveQ1RepeatedScale
import RankFiveQ1MinD0Rows1
import RankFiveQ1MinD0Rows2
import RankFiveQ1MinD0Rows3
import RankFiveQ1MinD0Rows4
import RankFiveQ1MinD0Rows5
noncomputable section
namespace RankFiveQ1MinD0
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem norm_AAAAv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,true,true]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_AAAAv

theorem norm_AAAAw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,true,true]) w)=0 := by
  have h0:=row1 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_AAAAw

theorem norm_AAANv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,true,false]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row2 A N rel long v w hy
  linear_combination (norm:=module) (-1:K) • h0 + (1:K) • h1
#print axioms norm_AAANv

theorem norm_AAANw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,true,false]) w)=0 := by
  have h0:=row1 A N rel long v w hy
  have h1:=row3 A N rel long v w hy
  linear_combination (norm:=module) (-1:K) • h0 + (1:K) • h1
#print axioms norm_AAANw

theorem norm_AANAv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,false,true]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row4 A N rel long v w hy
  linear_combination (norm:=module) (-1:K) • h0 + (1:K) • h1
#print axioms norm_AANAv

theorem norm_AANAw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,false,true]) w)=0 := by
  have h0:=row1 A N rel long v w hy
  have h1:=row5 A N rel long v w hy
  linear_combination (norm:=module) (-1:K) • h0 + (1:K) • h1
#print axioms norm_AANAw

theorem norm_AANNv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,false,false]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row6 A N rel long v w hy
  have h2:=row2 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (1:K) • h1 + (-1:K) • h2
#print axioms norm_AANNv

theorem norm_AANNw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,false,false]) w)=0 := by
  have h0:=row1 A N rel long v w hy
  have h1:=row7 A N rel long v w hy
  have h2:=row3 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (1:K) • h1 + (-1:K) • h2
#print axioms norm_AANNw

end RankFiveQ1MinD0
