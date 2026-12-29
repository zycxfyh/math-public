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
theorem norm_AAAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,true]) v)=0 := by
  have h0:=row25 A N rel long v w hy
  have h1:=row12 A N rel long v w hy
  have h2:=row34 A N rel long v w hy
  have h3:=row14 A N rel long v w hy
  have h4:=row15 A N rel long v w hy
  linear_combination (norm:=module) (-2:K) • h0 + (-2:K) • h1 + (1:K) • h2 + (-2:K) • h3 + (-2:K) • h4
#print axioms norm_AAAv

theorem norm_AAAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (2:K) • ((word A N [true,true,true]) w)=0 := by
  have h0:=row26 A N rel long v w hy
  have h1:=row13 A N rel long v w hy
  have h2:=row3 A N rel long v w hy
  have h3:=row5 A N rel long v w hy
  have h4:=row2 A N rel long v w hy
  have h5:=row4 A N rel long v w hy
  have h6:=row35 A N rel long v w hy
  have h7:=row10 A N rel long v w hy
  have h8:=row23 A N rel long v w hy
  have h9:=row21 A N rel long v w hy
  linear_combination (norm:=module) (-4:K) • h0 + (-4:K) • h1 + (2:K) • h2 + (1:K) • h3 + (2:K) • h4 + (2:K) • h5 + (2:K) • h6 + (-4:K) • h7 + (-4:K) • h8 + (-4:K) • h9
#print axioms norm_AAAw

theorem norm_AANv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,false]) v) + (1:K) • ((word A N [true,true]) w)=0 := by
  have h0:=row36 A N rel long v w hy
  have h1:=row31 A N rel long v w hy
  have h2:=row37 A N rel long v w hy
  have h3:=row29 A N rel long v w hy
  have h4:=row30 A N rel long v w hy
  have h5:=row38 A N rel long v w hy
  have h6:=row27 A N rel long v w hy
  have h7:=row39 A N rel long v w hy
  have h8:=row33 A N rel long v w hy
  linear_combination (norm:=module) (-1:K) • h0 + (3:K) • h1 + (-1:K) • h2 + (4:K) • h3 + (3:K) • h4 + (1:K) • h5 + (4:K) • h6 + (-1:K) • h7 + (1:K) • h8
#print axioms norm_AANv

theorem norm_AANw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,false]) w)=0 := by
  have h0:=row16 A N rel long v w hy
  have h1:=row40 A N rel long v w hy
  have h2:=row34 A N rel long v w hy
  have h3:=row41 A N rel long v w hy
  have h4:=row17 A N rel long v w hy
  have h5:=row28 A N rel long v w hy
  have h6:=row14 A N rel long v w hy
  have h7:=row15 A N rel long v w hy
  have h8:=row18 A N rel long v w hy
  have h9:=row25 A N rel long v w hy
  have h10:=row19 A N rel long v w hy
  have h11:=row20 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (1:K) • h1 + (-1:K) • h2 + (-1:K) • h3 + (1:K) • h4 + (1:K) • h5 + (-1:K) • h6 + (-1:K) • h7 + (1:K) • h8 + (-1:K) • h9 + (1:K) • h10 + (1:K) • h11
#print axioms norm_AANw

theorem norm_ANAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true]) v) + (-1:K) • ((word A N [false,true,false]) w)=0 := by
  have h0:=row27 A N rel long v w hy
  have h1:=row37 A N rel long v w hy
  have h2:=row39 A N rel long v w hy
  have h3:=row42 A N rel long v w hy
  have h4:=row33 A N rel long v w hy
  have h5:=row30 A N rel long v w hy
  have h6:=row31 A N rel long v w hy
  linear_combination (norm:=module) (-2:K) • h0 + (1:K) • h1 + (-1:K) • h2 + (1:K) • h3 + (-1:K) • h4 + (1:K) • h5 + (1:K) • h6
#print axioms norm_ANAv

theorem norm_ANAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true]) w) + (1:K) • ((word A N [false,true,true]) w)=0 := by
  have h0:=row17 A N rel long v w hy
  have h1:=row28 A N rel long v w hy
  have h2:=row14 A N rel long v w hy
  have h3:=row15 A N rel long v w hy
  have h4:=row18 A N rel long v w hy
  have h5:=row25 A N rel long v w hy
  have h6:=row41 A N rel long v w hy
  have h7:=row19 A N rel long v w hy
  have h8:=row20 A N rel long v w hy
  linear_combination (norm:=module) (-2:K) • h0 + (-2:K) • h1 + (2:K) • h2 + (2:K) • h3 + (-2:K) • h4 + (2:K) • h5 + (1:K) • h6 + (-2:K) • h7 + (-2:K) • h8
#print axioms norm_ANAw

theorem norm_ANNv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false]) v)=0 := by
  have h0:=row43 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_ANNv

theorem norm_ANNw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false]) w) + (1:K) • ((word A N [false,true,false]) w) + (-1:K) • ((word A N [true,true]) w)=0 := by
  have h0:=row38 A N rel long v w hy
  have h1:=row36 A N rel long v w hy
  have h2:=row27 A N rel long v w hy
  have h3:=row39 A N rel long v w hy
  have h4:=row42 A N rel long v w hy
  have h5:=row31 A N rel long v w hy
  have h6:=row29 A N rel long v w hy
  have h7:=row30 A N rel long v w hy
  linear_combination (norm:=module) (-1:K) • h0 + (2:K) • h1 + (-4:K) • h2 + (2:K) • h3 + (-1:K) • h4 + (-4:K) • h5 + (-4:K) • h6 + (-4:K) • h7
#print axioms norm_ANNw

end RankFiveQ1MinCentral
