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
theorem norm_ANAAv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true,true]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row4 A N rel long v w hy
  have h3:=row6 A N rel long v w hy
  have h4:=row7 A N rel long v w hy
  have h5:=row8 A N rel long v w hy
  have h6:=row9 A N rel long v w hy
  have h7:=row10 A N rel long v w hy
  have h8:=row11 A N rel long v w hy
  have h9:=row2 A N rel long v w hy
  have h10:=row3 A N rel long v w hy
  have h11:=row12 A N rel long v w hy
  have h12:=row13 A N rel long v w hy
  have h13:=row14 A N rel long v w hy
  have h14:=row15 A N rel long v w hy
  have h15:=row16 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [true,false,true,true]) v))=0:=by
    linear_combination (norm:=module) (8:K) • h0 + (-8:K) • h1 + (-6:K) • h2 + (-6:K) • h3 + (-4:K) • h4 + (6:K) • h5 + (4:K) • h6 + (6:K) • h7 + (4:K) • h8 + (6:K) • h9 + (8:K) • h10 + (-1:K) • h11 + (-2:K) • h12 + (-3:K) • h13 + (-3:K) • h14 + (-2:K) • h15
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_ANAAv

theorem norm_ANAAw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true,true]) w)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row5 A N rel long v w hy
  have h3:=row3 A N rel long v w hy
  have h4:=row12 A N rel long v w hy
  have h5:=row13 A N rel long v w hy
  have hh:(4:K) • ((1:K) • ((word A N [true,false,true,true]) w))=0:=by
    linear_combination (norm:=module) (-8:K) • h0 + (8:K) • h1 + (-4:K) • h2 + (-4:K) • h3 + (1:K) • h4 + (2:K) • h5
  have hk:(4:K)≠0:=by convert mul_ne_zero hTwo hTwo using 1 <;> ring
  exact (smul_eq_zero.mp hh).resolve_left hk
#print axioms norm_ANAAw

theorem norm_ANANv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true,false]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row4 A N rel long v w hy
  have h3:=row6 A N rel long v w hy
  have h4:=row7 A N rel long v w hy
  have h5:=row8 A N rel long v w hy
  have h6:=row9 A N rel long v w hy
  have h7:=row10 A N rel long v w hy
  have h8:=row11 A N rel long v w hy
  have h9:=row2 A N rel long v w hy
  have h10:=row3 A N rel long v w hy
  have h11:=row12 A N rel long v w hy
  have h12:=row13 A N rel long v w hy
  have h13:=row14 A N rel long v w hy
  have h14:=row15 A N rel long v w hy
  have h15:=row16 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [true,false,true,false]) v))=0:=by
    linear_combination (norm:=module) (-8:K) • h0 + (8:K) • h1 + (4:K) • h2 + (4:K) • h3 + (4:K) • h4 + (-6:K) • h5 + (-4:K) • h6 + (-4:K) • h7 + (-4:K) • h8 + (-4:K) • h9 + (-8:K) • h10 + (1:K) • h11 + (2:K) • h12 + (3:K) • h13 + (3:K) • h14 + (2:K) • h15
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_ANANv

theorem norm_ANANw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true,false]) w)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row7 A N rel long v w hy
  have h3:=row11 A N rel long v w hy
  have h4:=row3 A N rel long v w hy
  have h5:=row12 A N rel long v w hy
  have h6:=row13 A N rel long v w hy
  have hh:(4:K) • ((1:K) • ((word A N [true,false,true,false]) w))=0:=by
    linear_combination (norm:=module) (8:K) • h0 + (-8:K) • h1 + (-4:K) • h2 + (4:K) • h3 + (8:K) • h4 + (-1:K) • h5 + (-2:K) • h6
  have hk:(4:K)≠0:=by convert mul_ne_zero hTwo hTwo using 1 <;> ring
  exact (smul_eq_zero.mp hh).resolve_left hk
#print axioms norm_ANANw

theorem norm_ANNAv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false,true]) v)=0 := by
  have h0:=row8 A N rel long v w hy
  have h1:=row14 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [true,false,false,true]) v))=0:=by
    linear_combination (norm:=module) (2:K) • h0 + (-1:K) • h1
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_ANNAv

theorem norm_ANNAw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false,true]) w)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row4 A N rel long v w hy
  have h3:=row6 A N rel long v w hy
  have h4:=row7 A N rel long v w hy
  have h5:=row8 A N rel long v w hy
  have h6:=row9 A N rel long v w hy
  have h7:=row10 A N rel long v w hy
  have h8:=row11 A N rel long v w hy
  have h9:=row2 A N rel long v w hy
  have h10:=row3 A N rel long v w hy
  have h11:=row12 A N rel long v w hy
  have h12:=row13 A N rel long v w hy
  have h13:=row14 A N rel long v w hy
  have h14:=row15 A N rel long v w hy
  have h15:=row16 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [true,false,false,true]) w))=0:=by
    linear_combination (norm:=module) (-8:K) • h0 + (8:K) • h1 + (4:K) • h2 + (4:K) • h3 + (4:K) • h4 + (-4:K) • h5 + (-2:K) • h6 + (-4:K) • h7 + (-4:K) • h8 + (-4:K) • h9 + (-8:K) • h10 + (1:K) • h11 + (2:K) • h12 + (2:K) • h13 + (2:K) • h14 + (2:K) • h15
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_ANNAw

theorem norm_ANNNv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false,false]) v)=0 := by
  have h0:=row14 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [true,false,false,false]) v))=0:=by
    linear_combination (norm:=module) (1:K) • h0
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_ANNNv

theorem norm_ANNNw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false,false]) w)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row4 A N rel long v w hy
  have h3:=row6 A N rel long v w hy
  have h4:=row7 A N rel long v w hy
  have h5:=row8 A N rel long v w hy
  have h6:=row9 A N rel long v w hy
  have h7:=row10 A N rel long v w hy
  have h8:=row11 A N rel long v w hy
  have h9:=row2 A N rel long v w hy
  have h10:=row3 A N rel long v w hy
  have h11:=row12 A N rel long v w hy
  have h12:=row13 A N rel long v w hy
  have h13:=row14 A N rel long v w hy
  have h14:=row15 A N rel long v w hy
  have h15:=row16 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [true,false,false,false]) w))=0:=by
    linear_combination (norm:=module) (8:K) • h0 + (-8:K) • h1 + (-4:K) • h2 + (-4:K) • h3 + (-4:K) • h4 + (4:K) • h5 + (4:K) • h6 + (4:K) • h7 + (4:K) • h8 + (4:K) • h9 + (8:K) • h10 + (-1:K) • h11 + (-2:K) • h12 + (-2:K) • h13 + (-2:K) • h14 + (-2:K) • h15
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_ANNNw

end RankFiveQ1MinD0
