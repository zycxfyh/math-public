import RankFiveQ1RepeatedScale
noncomputable section
namespace RankFiveQ1MinD0
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem row30 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (1:K) • ((word A N [false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,false]) w) + (1:K) • ((word A N [false,true,false,true]) w) + (1:K) • ((word A N [false,true,false,false]) w)=0 := by
  have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) w))) rel.R3
  have hh:(2:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,true,false,true]) w) + (1:K) • ((word A N [false,true,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false]) w)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  simpa only [(show (word A N [false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,true] (by decide))),(show (word A N [false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,false] (by decide))),(show (word A N [false,false,true,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,false] (by decide))),(show (word A N [false,true,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using hh

theorem row31 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (1:K) • ((word A N [false,false,false,false]) v)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.N4
  have hh:(1:K) • ((word A N [false,false,false,false]) v)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row32 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (1:K) • ((word A N [false,false,false,false]) w)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) w))) rel.N4
  have hh:(1:K) • ((word A N [false,false,false,false]) w)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row33 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (1:K) • ((word A N [false,false,true]) v) + (1:K) • ((word A N [false,false,false]) v) + (2:K) • ((word A N [false,false,false,false]) v)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.R2
  have hh:(1:K) • ((word A N [false,false,true]) v) + (1:K) • ((word A N [false,false,false]) v) + (2:K) • ((word A N [false,false,false,false]) v)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row34 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (1:K) • ((word A N [false,false,true]) w) + (1:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) w))) rel.R2
  have hh:(1:K) • ((word A N [false,false,true]) w) + (1:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row35 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (2:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false]) v) + (1:K) • ((word A N [false,true,true]) v) + (1:K) • ((word A N [false,true,false]) v) + (2:K) • ((word A N [false,true,false,false]) v) + (1:K) • ((word A N [true,false,true]) v) + (1:K) • ((word A N [true,false,false]) v) + (2:K) • ((word A N [true,false,false,false]) v)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.R3
  have hh:(2:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false]) v) + (1:K) • ((word A N [false,true,true]) v) + (1:K) • ((word A N [false,true,false]) v) + (2:K) • ((word A N [false,true,false,false]) v) + (1:K) • ((word A N [true,false,true]) v) + (1:K) • ((word A N [true,false,false]) v) + (2:K) • ((word A N [true,false,false,false]) v)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row36 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (2:K) • ((word A N [false,false,false,true]) w) + (2:K) • ((word A N [false,false,true,false]) w) + (1:K) • ((word A N [false,true,true]) w) + (1:K) • ((word A N [false,true,false]) w) + (2:K) • ((word A N [false,true,false,false]) w) + (1:K) • ((word A N [true,false,true]) w) + (1:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,false,false,false]) w)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) w))) rel.R3
  have hh:(2:K) • ((word A N [false,false,false,true]) w) + (2:K) • ((word A N [false,false,true,false]) w) + (1:K) • ((word A N [false,true,true]) w) + (1:K) • ((word A N [false,true,false]) w) + (2:K) • ((word A N [false,true,false,false]) w) + (1:K) • ((word A N [true,false,true]) w) + (1:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,false,false,false]) w)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row37 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (2:K) • ((word A N [false,false,true,true]) v) + (2:K) • ((word A N [false,true,false,true]) v) + (2:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false]) v) + (1:K) • ((word A N [true,true,true]) v) + (1:K) • ((word A N [true,true,false]) v) + (2:K) • ((word A N [true,true,false,false]) v)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.R4
  have hh:(2:K) • ((word A N [false,false,true,true]) v) + (2:K) • ((word A N [false,true,false,true]) v) + (2:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false]) v) + (1:K) • ((word A N [true,true,true]) v) + (1:K) • ((word A N [true,true,false]) v) + (2:K) • ((word A N [true,true,false,false]) v)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row38 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (2:K) • ((word A N [false,false,true,true]) w) + (2:K) • ((word A N [false,true,false,true]) w) + (2:K) • ((word A N [false,true,true,false]) w) + (2:K) • ((word A N [true,false,false,true]) w) + (2:K) • ((word A N [true,false,true,false]) w) + (1:K) • ((word A N [true,true,true]) w) + (1:K) • ((word A N [true,true,false]) w) + (2:K) • ((word A N [true,true,false,false]) w)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) w))) rel.R4
  have hh:(2:K) • ((word A N [false,false,true,true]) w) + (2:K) • ((word A N [false,true,false,true]) w) + (2:K) • ((word A N [false,true,true,false]) w) + (2:K) • ((word A N [true,false,false,true]) w) + (2:K) • ((word A N [true,false,true,false]) w) + (1:K) • ((word A N [true,true,true]) w) + (1:K) • ((word A N [true,true,false]) w) + (2:K) • ((word A N [true,true,false,false]) w)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row39 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0) :
    (2:K) • ((word A N [false,true,true]) w) + (2:K) • ((word A N [true,false,true]) w) + (4:K) • ((word A N [true,true,true]) v) + (-1:K) • ((word A N [true,true]) w) + (2:K) • ((word A N [true,true,false]) w)=0 := by
  have h:=congrArg (fun z:W=>(word A N []) z) (hy 4)
  have hh:(2:K) • ((word A N [false,true,true]) w) + (2:K) • ((word A N [true,false,true]) w) + (4:K) • ((word A N [true,true,true]) v) + (-1:K) • ((word A N [true,true]) w) + (2:K) • ((word A N [true,true,false]) w)=0:=by
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

end RankFiveQ1MinD0
