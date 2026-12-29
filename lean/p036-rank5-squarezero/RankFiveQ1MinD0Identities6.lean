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
theorem norm_NAAv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (-4:K) • ((word A N [false,true,true]) v) + (-1:K) • ((word A N [true,true]) w)=0 := by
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
  linear_combination (norm:=module) (8:K) • h0 + (4:K) • h1 + (-72:K) • h2 + (-4:K) • h3 + (-24:K) • h4 + (-14:K) • h5 + (-24:K) • h6 + (-14:K) • h7 + (-24:K) • h8 + (-14:K) • h9 + (-20:K) • h10 + (-20:K) • h11 + (40:K) • h12 + (40:K) • h13 + (40:K) • h14 + (40:K) • h15 + (56:K) • h16 + (40:K) • h17 + (24:K) • h18 + (28:K) • h19 + (24:K) • h20 + (28:K) • h21 + (56:K) • h22 + (44:K) • h23 + (-64:K) • h24 + (-44:K) • h25 + (-48:K) • h26 + (-32:K) • h27 + (-48:K) • h28 + (-36:K) • h29 + (-32:K) • h30 + (-24:K) • h31 + (-16:K) • h32 + (-12:K) • h33 + (1:K) • h34 + (7:K) • h35 + (12:K) • h36 + (12:K) • h37 + (10:K) • h38 + (8:K) • h39 + (16:K) • h40 + (12:K) • h41 + (12:K) • h42 + (10:K) • h43 + (6:K) • h44 + (20:K) • h45 + (16:K) • h46 + (8:K) • h47
#print axioms norm_NAAv

theorem norm_NAAw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,true,true]) w)=0 := by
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
  have h26:=row12 A N rel long v w hy
  have h27:=row40 A N rel long v w hy
  have h28:=row41 A N rel long v w hy
  have h29:=row42 A N rel long v w hy
  have h30:=row47 A N rel long v w hy
  have h31:=row13 A N rel long v w hy
  have h32:=row43 A N rel long v w hy
  have h33:=row44 A N rel long v w hy
  have h34:=row45 A N rel long v w hy
  have h35:=row46 A N rel long v w hy
  have h36:=row14 A N rel long v w hy
  have h37:=row15 A N rel long v w hy
  have h38:=row16 A N rel long v w hy
  linear_combination (norm:=module) (2:K) • h0 + (-4:K) • h1 + (4:K) • h2 + (-2:K) • h3 + (-1:K) • h4 + (-2:K) • h5 + (-1:K) • h6 + (-2:K) • h7 + (-1:K) • h8 + (-2:K) • h9 + (4:K) • h10 + (4:K) • h11 + (4:K) • h12 + (4:K) • h13 + (2:K) • h14 + (2:K) • h15 + (8:K) • h16 + (6:K) • h17 + (-8:K) • h18 + (-8:K) • h19 + (-8:K) • h20 + (-6:K) • h21 + (-12:K) • h22 + (-8:K) • h23 + (-4:K) • h24 + (-2:K) • h25 + (1:K) • h26 + (1:K) • h27 + (1:K) • h28 + (1:K) • h29 + (1:K) • h30 + (3:K) • h31 + (1:K) • h32 + (1:K) • h33 + (1:K) • h34 + (1:K) • h35 + (4:K) • h36 + (4:K) • h37 + (2:K) • h38
#print axioms norm_NAAw

theorem norm_NANv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (2:K) • ((word A N [false,true,false]) v) + (-1:K) • ((word A N [true,true]) w)=0 := by
  have h0:=row31 A N rel long v w hy
  have h1:=row0 A N rel long v w hy
  have h2:=row1 A N rel long v w hy
  have h3:=row33 A N rel long v w hy
  have h4:=row34 A N rel long v w hy
  have h5:=row35 A N rel long v w hy
  have h6:=row36 A N rel long v w hy
  have h7:=row37 A N rel long v w hy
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
  linear_combination (norm:=module) (8:K) • h0 + (-24:K) • h1 + (-20:K) • h2 + (-10:K) • h3 + (-6:K) • h4 + (-8:K) • h5 + (-6:K) • h6 + (-8:K) • h7 + (-6:K) • h8 + (-8:K) • h9 + (-8:K) • h10 + (16:K) • h11 + (16:K) • h12 + (16:K) • h13 + (16:K) • h14 + (16:K) • h15 + (16:K) • h16 + (8:K) • h17 + (12:K) • h18 + (8:K) • h19 + (12:K) • h20 + (8:K) • h21 + (12:K) • h22 + (-8:K) • h23 + (-4:K) • h24 + (8:K) • h25 + (4:K) • h26 + (-16:K) • h27 + (-8:K) • h28 + (-8:K) • h29 + (-4:K) • h30 + (1:K) • h31 + (3:K) • h32 + (4:K) • h33 + (4:K) • h34 + (2:K) • h35 + (5:K) • h36 + (5:K) • h37 + (4:K) • h38 + (2:K) • h39
#print axioms norm_NANv

theorem norm_NANw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (-2:K) • ((word A N [false,true,false]) w) + (-1:K) • ((word A N [true,true]) w)=0 := by
  have h0:=row32 A N rel long v w hy
  have h1:=row0 A N rel long v w hy
  have h2:=row1 A N rel long v w hy
  have h3:=row36 A N rel long v w hy
  have h4:=row38 A N rel long v w hy
  have h5:=row18 A N rel long v w hy
  have h6:=row25 A N rel long v w hy
  have h7:=row26 A N rel long v w hy
  have h8:=row4 A N rel long v w hy
  have h9:=row5 A N rel long v w hy
  have h10:=row27 A N rel long v w hy
  have h11:=row28 A N rel long v w hy
  have h12:=row6 A N rel long v w hy
  have h13:=row7 A N rel long v w hy
  have h14:=row8 A N rel long v w hy
  have h15:=row9 A N rel long v w hy
  have h16:=row10 A N rel long v w hy
  have h17:=row11 A N rel long v w hy
  have h18:=row2 A N rel long v w hy
  have h19:=row3 A N rel long v w hy
  have h20:=row39 A N rel long v w hy
  have h21:=row12 A N rel long v w hy
  have h22:=row42 A N rel long v w hy
  have h23:=row47 A N rel long v w hy
  have h24:=row13 A N rel long v w hy
  have h25:=row14 A N rel long v w hy
  have h26:=row15 A N rel long v w hy
  have h27:=row16 A N rel long v w hy
  linear_combination (norm:=module) (-4:K) • h0 + (8:K) • h1 + (-28:K) • h2 + (-2:K) • h3 + (-2:K) • h4 + (-2:K) • h5 + (4:K) • h6 + (4:K) • h7 + (-8:K) • h8 + (4:K) • h9 + (4:K) • h10 + (4:K) • h11 + (-16:K) • h12 + (-4:K) • h13 + (24:K) • h14 + (16:K) • h15 + (24:K) • h16 + (16:K) • h17 + (32:K) • h18 + (24:K) • h19 + (1:K) • h20 + (1:K) • h21 + (-2:K) • h22 + (-4:K) • h23 + (-8:K) • h24 + (-12:K) • h25 + (-8:K) • h26 + (-4:K) • h27
#print axioms norm_NANw

theorem norm_NNAv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,true]) v)=0 := by
  have h0:=row31 A N rel long v w hy
  have h1:=row33 A N rel long v w hy
  have h2:=row43 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [false,false,true]) v))=0:=by
    linear_combination (norm:=module) (-4:K) • h0 + (2:K) • h1 + (-1:K) • h2
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_NNAv

theorem norm_NNAw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (2:K) • ((word A N [false,false,true]) w) + (-1:K) • ((word A N [true,true]) w)=0 := by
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
  have h26:=row2 A N rel long v w hy
  have h27:=row3 A N rel long v w hy
  have h28:=row23 A N rel long v w hy
  have h29:=row29 A N rel long v w hy
  have h30:=row24 A N rel long v w hy
  have h31:=row30 A N rel long v w hy
  have h32:=row39 A N rel long v w hy
  have h33:=row12 A N rel long v w hy
  have h34:=row40 A N rel long v w hy
  have h35:=row41 A N rel long v w hy
  have h36:=row42 A N rel long v w hy
  have h37:=row43 A N rel long v w hy
  have h38:=row44 A N rel long v w hy
  have h39:=row45 A N rel long v w hy
  have h40:=row46 A N rel long v w hy
  linear_combination (norm:=module) (8:K) • h0 + (-4:K) • h1 + (-24:K) • h2 + (-20:K) • h3 + (-8:K) • h4 + (-4:K) • h5 + (-8:K) • h6 + (-6:K) • h7 + (-8:K) • h8 + (-6:K) • h9 + (-8:K) • h10 + (-8:K) • h11 + (16:K) • h12 + (16:K) • h13 + (16:K) • h14 + (16:K) • h15 + (16:K) • h16 + (16:K) • h17 + (8:K) • h18 + (12:K) • h19 + (8:K) • h20 + (12:K) • h21 + (8:K) • h22 + (12:K) • h23 + (-8:K) • h24 + (-4:K) • h25 + (8:K) • h26 + (4:K) • h27 + (-16:K) • h28 + (-8:K) • h29 + (-8:K) • h30 + (-4:K) • h31 + (1:K) • h32 + (3:K) • h33 + (4:K) • h34 + (4:K) • h35 + (2:K) • h36 + (4:K) • h37 + (4:K) • h38 + (4:K) • h39 + (2:K) • h40
#print axioms norm_NNAw

theorem norm_NNNv (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (1:K) • ((word A N [false,false,false]) v)=0 := by
  have h0:=row43 A N rel long v w hy
  have hh:(2:K) • ((1:K) • ((word A N [false,false,false]) v))=0:=by
    linear_combination (norm:=module) (1:K) • h0
  exact (smul_eq_zero.mp hh).resolve_left hTwo
#print axioms norm_NNNv

theorem norm_NNNw (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) (hTwo:(2:K)≠0) :
    (-2:K) • ((word A N [false,false,false]) w) + (-1:K) • ((word A N [true,true]) w)=0 := by
  have h0:=row31 A N rel long v w hy
  have h1:=row0 A N rel long v w hy
  have h2:=row1 A N rel long v w hy
  have h3:=row33 A N rel long v w hy
  have h4:=row34 A N rel long v w hy
  have h5:=row35 A N rel long v w hy
  have h6:=row36 A N rel long v w hy
  have h7:=row37 A N rel long v w hy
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
  linear_combination (norm:=module) (8:K) • h0 + (-24:K) • h1 + (-20:K) • h2 + (-8:K) • h3 + (-6:K) • h4 + (-8:K) • h5 + (-6:K) • h6 + (-8:K) • h7 + (-6:K) • h8 + (-8:K) • h9 + (-8:K) • h10 + (16:K) • h11 + (16:K) • h12 + (16:K) • h13 + (16:K) • h14 + (16:K) • h15 + (16:K) • h16 + (8:K) • h17 + (12:K) • h18 + (8:K) • h19 + (12:K) • h20 + (8:K) • h21 + (12:K) • h22 + (-8:K) • h23 + (-4:K) • h24 + (8:K) • h25 + (4:K) • h26 + (-16:K) • h27 + (-8:K) • h28 + (-8:K) • h29 + (-4:K) • h30 + (1:K) • h31 + (3:K) • h32 + (4:K) • h33 + (4:K) • h34 + (2:K) • h35 + (4:K) • h36 + (4:K) • h37 + (4:K) • h38 + (2:K) • h39
#print axioms norm_NNNw

end RankFiveQ1MinD0
