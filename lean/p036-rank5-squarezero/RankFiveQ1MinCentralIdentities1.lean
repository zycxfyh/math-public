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
theorem norm_AAAAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,true,true]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_AAAAv

theorem norm_AAAAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,true,true]) w)=0 := by
  have h0:=row1 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_AAAAw

theorem norm_AAANv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (4:K) • ((word A N [true,true,true,false]) v)=0 := by
  have h0:=row2 A N rel long v w hy
  have h1:=row3 A N rel long v w hy
  have h2:=row4 A N rel long v w hy
  have h3:=row5 A N rel long v w hy
  linear_combination (norm:=module) (-2:K) • h0 + (2:K) • h1 + (-2:K) • h2 + (1:K) • h3
#print axioms norm_AAANv

theorem norm_AAANw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (4:K) • ((word A N [true,true,true,false]) w)=0 := by
  have h0:=row6 A N rel long v w hy
  have h1:=row7 A N rel long v w hy
  have h2:=row8 A N rel long v w hy
  have h3:=row9 A N rel long v w hy
  linear_combination (norm:=module) (-2:K) • h0 + (2:K) • h1 + (-2:K) • h2 + (1:K) • h3
#print axioms norm_AAANw

theorem norm_AANAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (4:K) • ((word A N [true,true,false,true]) v)=0 := by
  have h0:=row5 A N rel long v w hy
  have h1:=row2 A N rel long v w hy
  have h2:=row3 A N rel long v w hy
  have h3:=row4 A N rel long v w hy
  have h4:=row10 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (2:K) • h1 + (-2:K) • h2 + (2:K) • h3 + (-4:K) • h4
#print axioms norm_AANAv

theorem norm_AANAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (4:K) • ((word A N [true,true,false,true]) w)=0 := by
  have h0:=row9 A N rel long v w hy
  have h1:=row6 A N rel long v w hy
  have h2:=row7 A N rel long v w hy
  have h3:=row8 A N rel long v w hy
  have h4:=row11 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (2:K) • h1 + (-2:K) • h2 + (2:K) • h3 + (-4:K) • h4
#print axioms norm_AANAw

theorem norm_AANNv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,false,false]) v)=0 := by
  have h0:=row12 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_AANNv

theorem norm_AANNw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (4:K) • ((word A N [true,true,false,false]) w)=0 := by
  have h0:=row13 A N rel long v w hy
  have h1:=row3 A N rel long v w hy
  have h2:=row5 A N rel long v w hy
  have h3:=row2 A N rel long v w hy
  have h4:=row4 A N rel long v w hy
  have h5:=row10 A N rel long v w hy
  linear_combination (norm:=module) (4:K) • h0 + (-2:K) • h1 + (-1:K) • h2 + (-2:K) • h3 + (-2:K) • h4 + (4:K) • h5
#print axioms norm_AANNw

end RankFiveQ1MinCentral
