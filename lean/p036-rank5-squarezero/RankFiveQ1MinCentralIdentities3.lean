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
theorem norm_NAAAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,true,true]) v)=0 := by
  have h0:=row2 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NAAAv

theorem norm_NAAAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,true,true]) w)=0 := by
  have h0:=row6 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NAAAw

theorem norm_NAANv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,true,false]) v) + (1:K) • ((word A N [false,true,true]) w)=0 := by
  have h0:=row14 A N rel long v w hy
  have h1:=row16 A N rel long v w hy
  have h2:=row17 A N rel long v w hy
  have h3:=row18 A N rel long v w hy
  have h4:=row19 A N rel long v w hy
  have h5:=row20 A N rel long v w hy
  linear_combination (norm:=module) (-1:K) • h0 + (1:K) • h1 + (-1:K) • h2 + (-1:K) • h3 + (-1:K) • h4 + (-1:K) • h5
#print axioms norm_NAANv

theorem norm_NAANw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,true,false]) w)=0 := by
  have h0:=row22 A N rel long v w hy
  have h1:=row2 A N rel long v w hy
  have h2:=row23 A N rel long v w hy
  have h3:=row24 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (-1:K) • h1 + (-1:K) • h2 + (1:K) • h3
#print axioms norm_NAANw

theorem norm_NANAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,false,true]) v)=0 := by
  have h0:=row14 A N rel long v w hy
  have h1:=row18 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (-1:K) • h1
#print axioms norm_NANAv

theorem norm_NANAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,false,true]) w)=0 := by
  have h0:=row23 A N rel long v w hy
  have h1:=row24 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (-1:K) • h1
#print axioms norm_NANAw

theorem norm_NANNv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,false,false]) v)=0 := by
  have h0:=row29 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NANNv

theorem norm_NANNw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,false,false]) w) + (-1:K) • ((word A N [false,true,true]) w)=0 := by
  have h0:=row19 A N rel long v w hy
  have h1:=row18 A N rel long v w hy
  have h2:=row16 A N rel long v w hy
  have h3:=row17 A N rel long v w hy
  have h4:=row20 A N rel long v w hy
  linear_combination (norm:=module) (2:K) • h0 + (2:K) • h1 + (-1:K) • h2 + (1:K) • h3 + (1:K) • h4
#print axioms norm_NANNw

end RankFiveQ1MinCentral
