import RankFiveQ1RepeatedScale
noncomputable section
namespace RankFiveQ1MinD0
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem row40 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (2:K) • ((word A N [true,false,false]) v)=0 := by
  have h:=congrArg (fun z:W=>(word A N [true]) z) (hy 0)
  have hh:(2:K) • ((word A N [true,false,false]) v)=0:=by
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row41 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (4:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,false,true]) v) + (2:K) • ((word A N [true,true,false]) v)=0 := by
  have h:=congrArg (fun z:W=>(word A N [true]) z) (hy 1)
  have hh:(4:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,false,true]) v) + (2:K) • ((word A N [true,true,false]) v)=0:=by
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row42 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (4:K) • ((word A N [true,false,false,true]) v) + (-1:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,false,false,false]) w) + (4:K) • ((word A N [true,false,true,false]) v) + (2:K) • ((word A N [true,false,true]) w) + (4:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false]) w) + (2:K) • ((word A N [true,true,true]) v)=0 := by
  have h:=congrArg (fun z:W=>(word A N [true]) z) (hy 2)
  have hh:(4:K) • ((word A N [true,false,false,true]) v) + (-1:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,false,false,false]) w) + (4:K) • ((word A N [true,false,true,false]) v) + (2:K) • ((word A N [true,false,true]) w) + (4:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false]) w) + (2:K) • ((word A N [true,true,true]) v)=0:=by
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row43 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (2:K) • ((word A N [false,false,false]) v)=0 := by
  have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 0)
  have hh:(2:K) • ((word A N [false,false,false]) v)=0:=by
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row44 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (4:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,true]) v) + (2:K) • ((word A N [false,true,false]) v)=0 := by
  have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 1)
  have hh:(4:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,true]) v) + (2:K) • ((word A N [false,true,false]) v)=0:=by
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row45 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (4:K) • ((word A N [false,false,false,true]) v) + (-1:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w) + (4:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true]) w) + (4:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false]) w) + (2:K) • ((word A N [false,true,true]) v)=0 := by
  have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 2)
  have hh:(4:K) • ((word A N [false,false,false,true]) v) + (-1:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w) + (4:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true]) w) + (4:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false]) w) + (2:K) • ((word A N [false,true,true]) v)=0:=by
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row46 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (2:K) • ((word A N [false,false,false,true]) w) + (4:K) • ((word A N [false,false,true,true]) v) + (-1:K) • ((word A N [false,false,true]) w) + (2:K) • ((word A N [false,false,true,false]) w) + (4:K) • ((word A N [false,true,false,true]) v) + (-1:K) • ((word A N [false,true,false]) w) + (2:K) • ((word A N [false,true,false,false]) w) + (4:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [false,true,true]) w)=0 := by
  have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 3)
  have hh:(2:K) • ((word A N [false,false,false,true]) w) + (4:K) • ((word A N [false,false,true,true]) v) + (-1:K) • ((word A N [false,false,true]) w) + (2:K) • ((word A N [false,false,true,false]) w) + (4:K) • ((word A N [false,true,false,true]) v) + (-1:K) • ((word A N [false,true,false]) w) + (2:K) • ((word A N [false,true,false,false]) w) + (4:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [false,true,true]) w)=0:=by
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row47 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (2:K) • ((word A N [true,false,false,true]) w) + (4:K) • ((word A N [true,false,true,true]) v) + (-1:K) • ((word A N [true,false,true]) w) + (2:K) • ((word A N [true,false,true,false]) w) + (4:K) • ((word A N [true,true,false,true]) v) + (-1:K) • ((word A N [true,true,false]) w) + (2:K) • ((word A N [true,true,false,false]) w) + (4:K) • ((word A N [true,true,true,false]) v) + (2:K) • ((word A N [true,true,true]) w)=0 := by
  have h:=congrArg (fun z:W=>(word A N [true]) z) (hy 3)
  have hh:(2:K) • ((word A N [true,false,false,true]) w) + (4:K) • ((word A N [true,false,true,true]) v) + (-1:K) • ((word A N [true,false,true]) w) + (2:K) • ((word A N [true,false,true,false]) w) + (4:K) • ((word A N [true,true,false,true]) v) + (-1:K) • ((word A N [true,true,false]) w) + (2:K) • ((word A N [true,true,false,false]) w) + (4:K) • ((word A N [true,true,true,false]) v) + (2:K) • ((word A N [true,true,true]) w)=0:=by
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

end RankFiveQ1MinD0
