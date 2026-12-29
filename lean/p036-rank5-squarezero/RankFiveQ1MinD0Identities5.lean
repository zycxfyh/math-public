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
theorem norm_AAAv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (4:K) • ((word A N [true,true,true]) v) + (-1:K) • ((word A N [true,true]) w)=0 := by
  have h0:=row32 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row33 A N rel long v w hy
  have h3:=row34 A N rel long v w hy
  have h4:=row35 A N rel long v w hy
  have h5:=row36 A N rel long v w hy
  have h6:=row37 A N rel long v w hy
  have h7:=row38 A N rel long v w hy
  have h8:=row18 A N rel long v w hy
  have h9:=row25 A N rel long v w hy
  have h10:=row26 A N rel long v w hy
  have h11:=row5 A N rel long v w hy
  have h12:=row27 A N rel long v w hy
  have h13:=row28 A N rel long v w hy
  have h14:=row7 A N rel long v w hy
  have h15:=row9 A N rel long v w hy
  have h16:=row3 A N rel long v w hy
  have h17:=row29 A N rel long v w hy
  have h18:=row30 A N rel long v w hy
  have h19:=row39 A N rel long v w hy
  have h20:=row12 A N rel long v w hy
  have h21:=row40 A N rel long v w hy
  have h22:=row41 A N rel long v w hy
  have h23:=row42 A N rel long v w hy
  have h24:=row43 A N rel long v w hy
  have h25:=row44 A N rel long v w hy
  have h26:=row45 A N rel long v w hy
  have h27:=row46 A N rel long v w hy
  linear_combination (norm:=module) (-4:K) • h0 + (12:K) • h1 + (4:K) • h2 + (2:K) • h3 + (4:K) • h4 + (2:K) • h5 + (4:K) • h6 + (2:K) • h7 + (4:K) • h8 + (-8:K) • h9 + (-8:K) • h10 + (-8:K) • h11 + (-4:K) • h12 + (-4:K) • h13 + (-4:K) • h14 + (4:K) • h15 + (-4:K) • h16 + (8:K) • h17 + (4:K) • h18 + (1:K) • h19 + (-1:K) • h20 + (-2:K) • h21 + (-2:K) • h22 + (-2:K) • h23 + (-2:K) • h24 + (-2:K) • h25 + (-2:K) • h26 + (-2:K) • h27
#print axioms norm_AAAv

theorem norm_AAAw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,true]) w)=0 := by
  have h0:=row12 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [true,true,true]) w))=0:=by
    linear_combination (norm:=module) (1:K) • h0
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_AAAw

theorem norm_AANv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (-4:K) • ((word A N [true,true,false]) v) + (-1:K) • ((word A N [true,true]) w)=0 := by
  have h0:=row31 A N rel long v w hy
  have h1:=row32 A N rel long v w hy
  have h2:=row0 A N rel long v w hy
  have h3:=row1 A N rel long v w hy
  have h4:=row33 A N rel long v w hy
  have h5:=row34 A N rel long v w hy
  have h6:=row35 A N rel long v w hy
  have h7:=row36 A N rel long v w hy
  have h8:=row38 A N rel long v w hy
  have h9:=row17 A N rel long v w hy
  have h10:=row18 A N rel long v w hy
  have h11:=row19 A N rel long v w hy
  have h12:=row25 A N rel long v w hy
  have h13:=row20 A N rel long v w hy
  have h14:=row26 A N rel long v w hy
  have h15:=row4 A N rel long v w hy
  have h16:=row5 A N rel long v w hy
  have h17:=row21 A N rel long v w hy
  have h18:=row27 A N rel long v w hy
  have h19:=row22 A N rel long v w hy
  have h20:=row28 A N rel long v w hy
  have h21:=row6 A N rel long v w hy
  have h22:=row7 A N rel long v w hy
  have h23:=row8 A N rel long v w hy
  have h24:=row9 A N rel long v w hy
  have h25:=row2 A N rel long v w hy
  have h26:=row3 A N rel long v w hy
  have h27:=row23 A N rel long v w hy
  have h28:=row29 A N rel long v w hy
  have h29:=row24 A N rel long v w hy
  have h30:=row30 A N rel long v w hy
  have h31:=row39 A N rel long v w hy
  have h32:=row12 A N rel long v w hy
  have h33:=row40 A N rel long v w hy
  have h34:=row41 A N rel long v w hy
  have h35:=row42 A N rel long v w hy
  have h36:=row43 A N rel long v w hy
  have h37:=row44 A N rel long v w hy
  have h38:=row45 A N rel long v w hy
  have h39:=row46 A N rel long v w hy
  linear_combination (norm:=module) (8:K) • h0 + (-4:K) • h1 + (-24:K) • h2 + (12:K) • h3 + (4:K) • h4 + (2:K) • h5 + (4:K) • h6 + (2:K) • h7 + (2:K) • h8 + (-8:K) • h9 + (4:K) • h10 + (16:K) • h11 + (-8:K) • h12 + (16:K) • h13 + (-8:K) • h14 + (16:K) • h15 + (-8:K) • h16 + (8:K) • h17 + (-4:K) • h18 + (8:K) • h19 + (-4:K) • h20 + (8:K) • h21 + (-4:K) • h22 + (-8:K) • h23 + (4:K) • h24 + (8:K) • h25 + (-4:K) • h26 + (-16:K) • h27 + (8:K) • h28 + (-8:K) • h29 + (4:K) • h30 + (1:K) • h31 + (-1:K) • h32 + (-2:K) • h33 + (-2:K) • h34 + (-2:K) • h35 + (-2:K) • h36 + (-2:K) • h37 + (-2:K) • h38 + (-2:K) • h39
#print axioms norm_AANv

theorem norm_AANw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,true,false]) w)=0 := by
  have h0:=row32 A N rel long v w hy
  have h1:=row1 A N rel long v w hy
  have h2:=row38 A N rel long v w hy
  have h3:=row18 A N rel long v w hy
  have h4:=row25 A N rel long v w hy
  have h5:=row26 A N rel long v w hy
  have h6:=row5 A N rel long v w hy
  have h7:=row27 A N rel long v w hy
  have h8:=row28 A N rel long v w hy
  have h9:=row7 A N rel long v w hy
  have h10:=row9 A N rel long v w hy
  have h11:=row3 A N rel long v w hy
  have h12:=row29 A N rel long v w hy
  have h13:=row30 A N rel long v w hy
  have h14:=row12 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [true,true,false]) w))=0:=by
    linear_combination (norm:=module) (-4:K) • h0 + (12:K) • h1 + (2:K) • h2 + (4:K) • h3 + (-8:K) • h4 + (-8:K) • h5 + (-8:K) • h6 + (-4:K) • h7 + (-4:K) • h8 + (-4:K) • h9 + (4:K) • h10 + (-4:K) • h11 + (8:K) • h12 + (4:K) • h13 + (-1:K) • h14
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_AANw

theorem norm_ANAv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (-4:K) • ((word A N [true,false,true]) v) + (-1:K) • ((word A N [true,true]) w)=0 := by
  have h0:=row31 A N rel long v w hy
  have h1:=row32 A N rel long v w hy
  have h2:=row0 A N rel long v w hy
  have h3:=row1 A N rel long v w hy
  have h4:=row33 A N rel long v w hy
  have h5:=row34 A N rel long v w hy
  have h6:=row35 A N rel long v w hy
  have h7:=row36 A N rel long v w hy
  have h8:=row37 A N rel long v w hy
  have h9:=row38 A N rel long v w hy
  have h10:=row17 A N rel long v w hy
  have h11:=row18 A N rel long v w hy
  have h12:=row19 A N rel long v w hy
  have h13:=row25 A N rel long v w hy
  have h14:=row20 A N rel long v w hy
  have h15:=row26 A N rel long v w hy
  have h16:=row4 A N rel long v w hy
  have h17:=row5 A N rel long v w hy
  have h18:=row21 A N rel long v w hy
  have h19:=row27 A N rel long v w hy
  have h20:=row22 A N rel long v w hy
  have h21:=row28 A N rel long v w hy
  have h22:=row6 A N rel long v w hy
  have h23:=row7 A N rel long v w hy
  have h24:=row8 A N rel long v w hy
  have h25:=row9 A N rel long v w hy
  have h26:=row10 A N rel long v w hy
  have h27:=row11 A N rel long v w hy
  have h28:=row2 A N rel long v w hy
  have h29:=row3 A N rel long v w hy
  have h30:=row23 A N rel long v w hy
  have h31:=row29 A N rel long v w hy
  have h32:=row24 A N rel long v w hy
  have h33:=row30 A N rel long v w hy
  have h34:=row39 A N rel long v w hy
  have h35:=row12 A N rel long v w hy
  have h36:=row40 A N rel long v w hy
  have h37:=row41 A N rel long v w hy
  have h38:=row42 A N rel long v w hy
  have h39:=row47 A N rel long v w hy
  have h40:=row13 A N rel long v w hy
  have h41:=row43 A N rel long v w hy
  have h42:=row44 A N rel long v w hy
  have h43:=row45 A N rel long v w hy
  have h44:=row46 A N rel long v w hy
  have h45:=row14 A N rel long v w hy
  have h46:=row15 A N rel long v w hy
  have h47:=row16 A N rel long v w hy
  linear_combination (norm:=module) (-8:K) • h0 + (-4:K) • h1 + (40:K) • h2 + (-36:K) • h3 + (4:K) • h4 + (2:K) • h5 + (4:K) • h6 + (2:K) • h7 + (8:K) • h8 + (2:K) • h9 + (8:K) • h10 + (4:K) • h11 + (-16:K) • h12 + (-8:K) • h13 + (-16:K) • h14 + (-8:K) • h15 + (-32:K) • h16 + (-8:K) • h17 + (-8:K) • h18 + (-4:K) • h19 + (-8:K) • h20 + (-4:K) • h21 + (-40:K) • h22 + (-20:K) • h23 + (56:K) • h24 + (36:K) • h25 + (48:K) • h26 + (32:K) • h27 + (56:K) • h28 + (44:K) • h29 + (16:K) • h30 + (8:K) • h31 + (8:K) • h32 + (4:K) • h33 + (1:K) • h34 + (-1:K) • h35 + (-2:K) • h36 + (-4:K) • h37 + (-6:K) • h38 + (-8:K) • h39 + (-16:K) • h40 + (-2:K) • h41 + (-2:K) • h42 + (-2:K) • h43 + (-2:K) • h44 + (-20:K) • h45 + (-16:K) • h46 + (-8:K) • h47
#print axioms norm_ANAv

theorem norm_ANAw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,true]) w)=0 := by
  have h0:=row32 A N rel long v w hy
  have h1:=row0 A N rel long v w hy
  have h2:=row1 A N rel long v w hy
  have h3:=row38 A N rel long v w hy
  have h4:=row18 A N rel long v w hy
  have h5:=row25 A N rel long v w hy
  have h6:=row26 A N rel long v w hy
  have h7:=row4 A N rel long v w hy
  have h8:=row5 A N rel long v w hy
  have h9:=row27 A N rel long v w hy
  have h10:=row28 A N rel long v w hy
  have h11:=row6 A N rel long v w hy
  have h12:=row7 A N rel long v w hy
  have h13:=row8 A N rel long v w hy
  have h14:=row9 A N rel long v w hy
  have h15:=row10 A N rel long v w hy
  have h16:=row11 A N rel long v w hy
  have h17:=row2 A N rel long v w hy
  have h18:=row3 A N rel long v w hy
  have h19:=row29 A N rel long v w hy
  have h20:=row30 A N rel long v w hy
  have h21:=row47 A N rel long v w hy
  have h22:=row13 A N rel long v w hy
  have h23:=row14 A N rel long v w hy
  have h24:=row15 A N rel long v w hy
  have h25:=row16 A N rel long v w hy
  linear_combination (norm:=module) (2:K) • h0 + (4:K) • h1 + (-16:K) • h2 + (-1:K) • h3 + (-2:K) • h4 + (4:K) • h5 + (4:K) • h6 + (-4:K) • h7 + (4:K) • h8 + (2:K) • h9 + (2:K) • h10 + (-8:K) • h11 + (-2:K) • h12 + (8:K) • h13 + (4:K) • h14 + (8:K) • h15 + (6:K) • h16 + (12:K) • h17 + (12:K) • h18 + (-4:K) • h19 + (-2:K) • h20 + (-1:K) • h21 + (-3:K) • h22 + (-4:K) • h23 + (-4:K) • h24 + (-2:K) • h25
#print axioms norm_ANAw

theorem norm_ANNv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [true,false,false]) v)=0 := by
  have h0:=row40 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [true,false,false]) v))=0:=by
    linear_combination (norm:=module) (1:K) • h0
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_ANNv

theorem norm_ANNw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (2:K) • ((word A N [true,false,false]) w) + (-1:K) • ((word A N [true,true]) w)=0 := by
  have h0:=row32 A N rel long v w hy
  have h1:=row0 A N rel long v w hy
  have h2:=row1 A N rel long v w hy
  have h3:=row33 A N rel long v w hy
  have h4:=row34 A N rel long v w hy
  have h5:=row35 A N rel long v w hy
  have h6:=row36 A N rel long v w hy
  have h7:=row37 A N rel long v w hy
  have h8:=row38 A N rel long v w hy
  have h9:=row18 A N rel long v w hy
  have h10:=row25 A N rel long v w hy
  have h11:=row26 A N rel long v w hy
  have h12:=row4 A N rel long v w hy
  have h13:=row5 A N rel long v w hy
  have h14:=row27 A N rel long v w hy
  have h15:=row28 A N rel long v w hy
  have h16:=row6 A N rel long v w hy
  have h17:=row7 A N rel long v w hy
  have h18:=row8 A N rel long v w hy
  have h19:=row9 A N rel long v w hy
  have h20:=row10 A N rel long v w hy
  have h21:=row11 A N rel long v w hy
  have h22:=row2 A N rel long v w hy
  have h23:=row3 A N rel long v w hy
  have h24:=row29 A N rel long v w hy
  have h25:=row30 A N rel long v w hy
  have h26:=row39 A N rel long v w hy
  have h27:=row12 A N rel long v w hy
  have h28:=row40 A N rel long v w hy
  have h29:=row41 A N rel long v w hy
  have h30:=row42 A N rel long v w hy
  have h31:=row47 A N rel long v w hy
  have h32:=row13 A N rel long v w hy
  have h33:=row43 A N rel long v w hy
  have h34:=row44 A N rel long v w hy
  have h35:=row45 A N rel long v w hy
  have h36:=row46 A N rel long v w hy
  have h37:=row14 A N rel long v w hy
  have h38:=row15 A N rel long v w hy
  have h39:=row16 A N rel long v w hy
  linear_combination (norm:=module) (-4:K) • h0 + (8:K) • h1 + (-12:K) • h2 + (4:K) • h3 + (2:K) • h4 + (4:K) • h5 + (2:K) • h6 + (4:K) • h7 + (2:K) • h8 + (4:K) • h9 + (-8:K) • h10 + (-8:K) • h11 + (-8:K) • h12 + (-8:K) • h13 + (-4:K) • h14 + (-4:K) • h15 + (-16:K) • h16 + (-12:K) • h17 + (24:K) • h18 + (20:K) • h19 + (24:K) • h20 + (16:K) • h21 + (32:K) • h22 + (20:K) • h23 + (8:K) • h24 + (4:K) • h25 + (1:K) • h26 + (-1:K) • h27 + (-2:K) • h28 + (-2:K) • h29 + (-4:K) • h30 + (-4:K) • h31 + (-8:K) • h32 + (-2:K) • h33 + (-2:K) • h34 + (-2:K) • h35 + (-2:K) • h36 + (-12:K) • h37 + (-8:K) • h38 + (-4:K) • h39
#print axioms norm_ANNw

end RankFiveQ1MinD0
