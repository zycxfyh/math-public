import RankFiveQ1RepeatedScale
noncomputable section
namespace RankFiveQ1MinCentral
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem row10 (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) :
    (1:K) • ((word A N [false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,true]) v)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.R3
  have hh:(1:K) • ((word A N [false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true]) v)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  simpa only [(show (word A N [false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,true] (by decide))),(show (word A N [false,false,true,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,true] (by decide))),(show (word A N [false,true,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,true] (by decide))),(show (word A N [true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using hh

theorem row11 (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) :
    (1:K) • ((word A N [false,true,true,true]) w) + (1:K) • ((word A N [true,false,true,true]) w)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) w))) rel.R3
  have hh:(1:K) • ((word A N [false,true,true,true]) w) + (1:K) • ((word A N [true,false,true,true]) w) + (2:K) • ((word A N [false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,true]) w)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  simpa only [(show (word A N [false,false,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,true] (by decide))),(show (word A N [false,false,true,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,true] (by decide))),(show (word A N [false,true,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,true] (by decide))),(show (word A N [true,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using hh

theorem row12 (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) :
    (1:K) • ((word A N [true,true,false,false]) v)=0 := by
  have h:=congrArg (fun z:W=>(word A N [true,true]) z) (hy 0)
  have hh:(1:K) • ((word A N [true,true,false,false]) v)=0:=by
    simp [seedRows,seedY,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row13 (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) :
    (1:K) • ((word A N [true,true,false,false]) w) + (1:K) • ((word A N [true,true,false,true]) v) + (1:K) • ((word A N [true,true,true,false]) v)=0 := by
  have h:=congrArg (fun z:W=>(word A N [true,true]) z) (hy 1)
  have hh:(2:K) • ((word A N [true,true,false,false,false]) v) + (1:K) • ((word A N [true,true,false,false]) w) + (1:K) • ((word A N [true,true,false,true]) v) + (1:K) • ((word A N [true,true,true,false]) v)=0:=by
    simp [seedRows,seedY,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  simpa only [(show (word A N [true,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using hh

theorem row14 (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) :
    (1:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,true]) v)=0 := by
  have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) v))) rel.R3
  have hh:(1:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false]) v)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  simpa only [(show (word A N [false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true] (by decide))),(show (word A N [false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false] (by decide))),(show (word A N [false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false] (by decide))),(show (word A N [false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using hh

theorem row15 (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) :
    (1:K) • ((word A N [false,true,true,false]) v) + (1:K) • ((word A N [true,false,true,false]) v)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.R3
  have hh:(1:K) • ((word A N [false,true,true,false]) v) + (1:K) • ((word A N [true,false,true,false]) v) + (2:K) • ((word A N [false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  simpa only [(show (word A N [false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false] (by decide))),(show (word A N [false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false] (by decide))),(show (word A N [false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false] (by decide))),(show (word A N [true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using hh

theorem row16 (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) :
    (1:K) • ((word A N [false,false,false,true]) w) + (1:K) • ((word A N [false,false,true,false]) w) + (2:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false]) w) + (2:K) • ((word A N [false,true,false,true]) v) + (2:K) • ((word A N [false,true,true,false]) v) + (1:K) • ((word A N [false,true,true]) w)=0 := by
  have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 3)
  have hh:(1:K) • ((word A N [false,false,false,true]) w) + (1:K) • ((word A N [false,false,true,false]) w) + (2:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false]) w) + (2:K) • ((word A N [false,true,false,true]) v) + (2:K) • ((word A N [false,true,true,false]) v) + (1:K) • ((word A N [false,true,true]) w)=0:=by
    simp [seedRows,seedY,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  exact hh

theorem row17 (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) :
    (1:K) • ((word A N [false,false,false,true]) w)=0 := by
  have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) w))) rel.R2
  have hh:(1:K) • ((word A N [false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false]) w)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  simpa only [(show (word A N [false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using hh

theorem row18 (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) :
    (1:K) • ((word A N [false,false,true,true]) v)=0 := by
  have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.R2
  have hh:(1:K) • ((word A N [false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  simpa only [(show (word A N [false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using hh

theorem row19 (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,5≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows A N 0 0 v w i=0) :
    (1:K) • ((word A N [false,true,false,false]) w) + (1:K) • ((word A N [false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false]) v)=0 := by
  have h:=congrArg (fun z:W=>(word A N [false,true]) z) (hy 1)
  have hh:(2:K) • ((word A N [false,true,false,false,false]) v) + (1:K) • ((word A N [false,true,false,false]) w) + (1:K) • ((word A N [false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false]) v)=0:=by
    simp [seedRows,seedY,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  simpa only [(show (word A N [false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using hh

end RankFiveQ1MinCentral
