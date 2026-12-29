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
theorem norm_NAAAv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,true,true]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row17 A N rel long v w hy
  have h3:=row4 A N rel long v w hy
  have h4:=row6 A N rel long v w hy
  have h5:=row7 A N rel long v w hy
  have h6:=row8 A N rel long v w hy
  have h7:=row9 A N rel long v w hy
  have h8:=row10 A N rel long v w hy
  have h9:=row11 A N rel long v w hy
  have h10:=row2 A N rel long v w hy
  have h11:=row3 A N rel long v w hy
  have h12:=row12 A N rel long v w hy
  have h13:=row13 A N rel long v w hy
  have h14:=row14 A N rel long v w hy
  have h15:=row15 A N rel long v w hy
  have h16:=row16 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [false,true,true,true]) v))=0:=by
    linear_combination (norm:=module) (-4:K) • h0 + (8:K) • h1 + (1:K) • h2 + (4:K) • h3 + (6:K) • h4 + (4:K) • h5 + (-6:K) • h6 + (-4:K) • h7 + (-6:K) • h8 + (-4:K) • h9 + (-8:K) • h10 + (-8:K) • h11 + (1:K) • h12 + (2:K) • h13 + (3:K) • h14 + (3:K) • h15 + (2:K) • h16
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_NAAAv

theorem norm_NAAAw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,true,true]) w)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row18 A N rel long v w hy
  have h2:=row12 A N rel long v w hy
  have h3:=row13 A N rel long v w hy
  have hh:(4:K) • ((1:K) • ((word A N [false,true,true,true]) w))=0:=by
    linear_combination (norm:=module) (8:K) • h0 + (2:K) • h1 + (-1:K) • h2 + (-2:K) • h3
  have hk:(4:K)≠0:=by convert mul_ne_zero hTwo hTwo using 1 <;> ring
  exact (smul_eq_zero.mp hh).resolve_left hk
#print axioms norm_NAAAw

theorem norm_NAANv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,true,false]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row17 A N rel long v w hy
  have h3:=row19 A N rel long v w hy
  have h4:=row20 A N rel long v w hy
  have h5:=row4 A N rel long v w hy
  have h6:=row21 A N rel long v w hy
  have h7:=row22 A N rel long v w hy
  have h8:=row6 A N rel long v w hy
  have h9:=row7 A N rel long v w hy
  have h10:=row8 A N rel long v w hy
  have h11:=row9 A N rel long v w hy
  have h12:=row10 A N rel long v w hy
  have h13:=row11 A N rel long v w hy
  have h14:=row2 A N rel long v w hy
  have h15:=row3 A N rel long v w hy
  have h16:=row23 A N rel long v w hy
  have h17:=row24 A N rel long v w hy
  have h18:=row12 A N rel long v w hy
  have h19:=row13 A N rel long v w hy
  have h20:=row14 A N rel long v w hy
  have h21:=row15 A N rel long v w hy
  have h22:=row16 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [false,true,true,false]) v))=0:=by
    linear_combination (norm:=module) (4:K) • h0 + (-8:K) • h1 + (-1:K) • h2 + (2:K) • h3 + (2:K) • h4 + (-2:K) • h5 + (2:K) • h6 + (2:K) • h7 + (-4:K) • h8 + (-4:K) • h9 + (4:K) • h10 + (4:K) • h11 + (4:K) • h12 + (4:K) • h13 + (6:K) • h14 + (8:K) • h15 + (-2:K) • h16 + (-2:K) • h17 + (-1:K) • h18 + (-2:K) • h19 + (-3:K) • h20 + (-3:K) • h21 + (-2:K) • h22
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_NAANv

theorem norm_NAANw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,true,false]) w)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row18 A N rel long v w hy
  have h2:=row25 A N rel long v w hy
  have h3:=row26 A N rel long v w hy
  have h4:=row5 A N rel long v w hy
  have h5:=row27 A N rel long v w hy
  have h6:=row28 A N rel long v w hy
  have h7:=row7 A N rel long v w hy
  have h8:=row9 A N rel long v w hy
  have h9:=row11 A N rel long v w hy
  have h10:=row3 A N rel long v w hy
  have h11:=row29 A N rel long v w hy
  have h12:=row30 A N rel long v w hy
  have h13:=row12 A N rel long v w hy
  have h14:=row13 A N rel long v w hy
  have hh:(4:K) • ((1:K) • ((word A N [false,true,true,false]) w))=0:=by
    linear_combination (norm:=module) (-8:K) • h0 + (-2:K) • h1 + (4:K) • h2 + (4:K) • h3 + (4:K) • h4 + (4:K) • h5 + (4:K) • h6 + (4:K) • h7 + (-4:K) • h8 + (-4:K) • h9 + (-4:K) • h10 + (-4:K) • h11 + (-4:K) • h12 + (1:K) • h13 + (2:K) • h14
  have hk:(4:K)≠0:=by convert mul_ne_zero hTwo hTwo using 1 <;> ring
  exact (smul_eq_zero.mp hh).resolve_left hk
#print axioms norm_NAANw

theorem norm_NANAv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,false,true]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row17 A N rel long v w hy
  have h2:=row20 A N rel long v w hy
  have h3:=row4 A N rel long v w hy
  have h4:=row8 A N rel long v w hy
  have h5:=row2 A N rel long v w hy
  have h6:=row14 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [false,true,false,true]) v))=0:=by
    linear_combination (norm:=module) (-4:K) • h0 + (-1:K) • h1 + (2:K) • h2 + (2:K) • h3 + (-2:K) • h4 + (2:K) • h5 + (1:K) • h6
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_NANAv

theorem norm_NANAw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,false,true]) w)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row18 A N rel long v w hy
  have h3:=row26 A N rel long v w hy
  have h4:=row4 A N rel long v w hy
  have h5:=row5 A N rel long v w hy
  have h6:=row6 A N rel long v w hy
  have h7:=row7 A N rel long v w hy
  have h8:=row8 A N rel long v w hy
  have h9:=row9 A N rel long v w hy
  have h10:=row10 A N rel long v w hy
  have h11:=row11 A N rel long v w hy
  have h12:=row2 A N rel long v w hy
  have h13:=row3 A N rel long v w hy
  have h14:=row12 A N rel long v w hy
  have h15:=row13 A N rel long v w hy
  have h16:=row14 A N rel long v w hy
  have h17:=row15 A N rel long v w hy
  have h18:=row16 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [false,true,false,true]) w))=0:=by
    linear_combination (norm:=module) (8:K) • h0 + (-12:K) • h1 + (-1:K) • h2 + (2:K) • h3 + (-4:K) • h4 + (2:K) • h5 + (-4:K) • h6 + (-4:K) • h7 + (4:K) • h8 + (2:K) • h9 + (4:K) • h10 + (4:K) • h11 + (4:K) • h12 + (10:K) • h13 + (-1:K) • h14 + (-2:K) • h15 + (-2:K) • h16 + (-2:K) • h17 + (-2:K) • h18
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_NANAw

theorem norm_NANNv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,false,false]) v)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row17 A N rel long v w hy
  have h2:=row19 A N rel long v w hy
  have h3:=row20 A N rel long v w hy
  have h4:=row4 A N rel long v w hy
  have h5:=row21 A N rel long v w hy
  have h6:=row8 A N rel long v w hy
  have h7:=row2 A N rel long v w hy
  have h8:=row23 A N rel long v w hy
  have h9:=row24 A N rel long v w hy
  have h10:=row14 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [false,true,false,false]) v))=0:=by
    linear_combination (norm:=module) (4:K) • h0 + (1:K) • h1 + (-2:K) • h2 + (-2:K) • h3 + (-2:K) • h4 + (-2:K) • h5 + (2:K) • h6 + (-2:K) • h7 + (2:K) • h8 + (2:K) • h9 + (-1:K) • h10
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_NANNv

theorem norm_NANNw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,false,false]) w)=0 := by
  have h0:=row0 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row18 A N rel long v w hy
  have h3:=row25 A N rel long v w hy
  have h4:=row26 A N rel long v w hy
  have h5:=row4 A N rel long v w hy
  have h6:=row5 A N rel long v w hy
  have h7:=row27 A N rel long v w hy
  have h8:=row6 A N rel long v w hy
  have h9:=row7 A N rel long v w hy
  have h10:=row8 A N rel long v w hy
  have h11:=row9 A N rel long v w hy
  have h12:=row10 A N rel long v w hy
  have h13:=row11 A N rel long v w hy
  have h14:=row2 A N rel long v w hy
  have h15:=row3 A N rel long v w hy
  have h16:=row29 A N rel long v w hy
  have h17:=row30 A N rel long v w hy
  have h18:=row12 A N rel long v w hy
  have h19:=row13 A N rel long v w hy
  have h20:=row14 A N rel long v w hy
  have h21:=row15 A N rel long v w hy
  have h22:=row16 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [false,true,false,false]) w))=0:=by
    linear_combination (norm:=module) (-8:K) • h0 + (12:K) • h1 + (1:K) • h2 + (-2:K) • h3 + (-2:K) • h4 + (4:K) • h5 + (-2:K) • h6 + (-2:K) • h7 + (4:K) • h8 + (4:K) • h9 + (-4:K) • h10 + (-2:K) • h11 + (-4:K) • h12 + (-4:K) • h13 + (-4:K) • h14 + (-10:K) • h15 + (2:K) • h16 + (2:K) • h17 + (1:K) • h18 + (2:K) • h19 + (2:K) • h20 + (2:K) • h21 + (2:K) • h22
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_NANNw

end RankFiveQ1MinD0
