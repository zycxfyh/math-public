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
theorem norm_NNAAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,true,true]) v)=0 := by
  have h0:=row18 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NNAAv

theorem norm_NNAAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,true,true]) w)=0 := by
  have h0:=row24 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NNAAw

theorem norm_NNANv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,true,false]) v)=0 := by
  have h0:=row30 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NNANv

theorem norm_NNANw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,true,false]) w)=0 := by
  have h0:=row20 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NNANw

theorem norm_NNNAv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,false,true]) v)=0 := by
  have h0:=row31 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NNNAv

theorem norm_NNNAw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,false,true]) w)=0 := by
  have h0:=row17 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NNNAw

theorem norm_NNNNv (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,false,false]) v)=0 := by
  have h0:=row32 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0
#print axioms norm_NNNNv

theorem norm_NNNNw (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,false,false]) w)=0 := by
  have h0:=row33 A N rel long v w hy
  have h1:=row30 A N rel long v w hy
  have h2:=row31 A N rel long v w hy
  linear_combination (norm:=module) (1:K) • h0 + (-1:K) • h1 + (-1:K) • h2
#print axioms norm_NNNNw

end RankFiveQ1MinCentral
