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
theorem norm_NAAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,true]) v) + (1:K) • ((word A N [false,true,false]) w)=0 := by
  have h0:=row39 A N rel long v w hy
  have h1:=row42 A N rel long v w hy
  have h2:=row31 A N rel long v w hy
  have h3:=row29 A N rel long v w hy
  have h4:=row30 A N rel long v w hy
  have h5:=row33 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (-1:K) • h1 + (-3:K) • h2 + (-2:K) • h3 + (-3:K) • h4 + (1:K) • h5
#print axioms norm_NAAv

theorem norm_NANv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,false]) v) + (1:K) • ((word A N [false,true]) w) + (1:K) • ((word A N [true,false]) w) + (1:K) • ((word A N [true,true]) v)=0 := by
  have h0:=row44 A N rel long v w hy
  have h1:=row45 A N rel long v w hy
  have h2:=row46 A N rel long v w hy
  have h3:=row43 A N rel long v w hy
  have h4:=row32 A N rel long v w hy
  linear_combination (norm:=module) (-1:K) • h0 + (-1:K) • h1 + (1:K) • h2 + (-2:K) • h3 + (4:K) • h4
#print axioms norm_NANv

theorem norm_NNAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,true]) v)=0 := by
  have h0:=row32 A N rel long v w hy
  have h1:=row45 A N rel long v w hy
  linear_combination (norm:=module) (-2:K) • h0 + (1:K) • h1
#print axioms norm_NNAv

theorem norm_NNAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,true]) w)=0 := by
  have h0:=row33 A N rel long v w hy
  have h1:=row30 A N rel long v w hy
  have h2:=row31 A N rel long v w hy
  have h3:=row42 A N rel long v w hy
  linear_combination (norm:=module) (-2:K) • h0 + (2:K) • h1 + (2:K) • h2 + (1:K) • h3
#print axioms norm_NNAw

theorem norm_NNNv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,false]) v)=0 := by
  have h0:=row47 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NNNv

theorem norm_NNNw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,false]) w) + (-1:K) • ((word A N [false,true]) w) + (-1:K) • ((word A N [true,false]) w) + (-1:K) • ((word A N [true,true]) v)=0 := by
  have h0:=row46 A N rel long v w hy
  have h1:=row43 A N rel long v w hy
  have h2:=row44 A N rel long v w hy
  have h3:=row32 A N rel long v w hy
  linear_combination (norm:=module) (-1:K) • h0 + (2:K) • h1 + (2:K) • h2 + (-4:K) • h3
#print axioms norm_NNNw

end RankFiveQ1MinCentral
