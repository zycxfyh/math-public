import RankFiveQ1RepeatedScale
import RankFiveQ1MinCentralRows1
import RankFiveQ1MinCentralRows2
import RankFiveQ1MinCentralRows3
import RankFiveQ1MinCentralRows4
import RankFiveQ1MinCentralRows5
noncomputable section
namespace RankFiveQ1MinCentral
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem norm_ANAAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true,true]) v)=0 := by
  have h0:=row10 A N rel long v w hy
  have h1:=row2 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (-1:K) • h1
#print axioms norm_ANAAv

theorem norm_ANAAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true,true]) w)=0 := by
  have h0:=row11 A N rel long v w hy
  have h1:=row6 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (-1:K) • h1
#print axioms norm_ANAAw

theorem norm_ANANv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true,false]) v) + (-1:K) • ((word A N [false,true,true]) w)=0 := by
  have h0:=row14 A N rel long v w hy
  have h1:=row15 A N rel long v w hy
  have h2:=row16 A N rel long v w hy
  have h3:=row17 A N rel long v w hy
  have h4:=row18 A N rel long v w hy
  have h5:=row19 A N rel long v w hy
  have h6:=row20 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (1:K) • h1 + (-1:K) • h2 + (1:K) • h3 + (1:K) • h4 + (1:K) • h5 + (1:K) • h6
#print axioms norm_ANANv

theorem norm_ANANw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true,false]) w)=0 := by
  have h0:=row21 A N rel long v w hy
  have h1:=row2 A N rel long v w hy
  have h2:=row22 A N rel long v w hy
  have h3:=row23 A N rel long v w hy
  have h4:=row24 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (1:K) • h1 + (-1:K) • h2 + (1:K) • h3 + (-1:K) • h4
#print axioms norm_ANANw

theorem norm_ANNAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false,true]) v)=0 := by
  have h0:=row25 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_ANNAv

theorem norm_ANNAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false,true]) w)=0 := by
  have h0:=row26 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_ANNAw

theorem norm_ANNNv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false,false]) v)=0 := by
  have h0:=row27 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_ANNNv

theorem norm_ANNNw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false,false]) w) + (1:K) • ((word A N [false,true,true]) w)=0 := by
  have h0:=row28 A N rel long v w hy
  have h1:=row14 A N rel long v w hy
  have h2:=row15 A N rel long v w hy
  have h3:=row25 A N rel long v w hy
  have h4:=row16 A N rel long v w hy
  have h5:=row17 A N rel long v w hy
  have h6:=row18 A N rel long v w hy
  have h7:=row19 A N rel long v w hy
  have h8:=row20 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (-1:K) • h1 + (-1:K) • h2 + (-1:K) • h3 + (1:K) • h4 + (-1:K) • h5 + (-1:K) • h6 + (-1:K) • h7 + (-1:K) • h8
#print axioms norm_ANNNw

end RankFiveQ1MinCentral
