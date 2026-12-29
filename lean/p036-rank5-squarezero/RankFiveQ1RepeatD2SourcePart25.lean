import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_ANNA_part1 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (23:K) • ((word A N [true,true,false,false,true,true]) v) + (26:K) • ((word A N [true,true,false,false,false,true]) v) + (-6:K) • ((word A N [false,false,false,false,true,true]) v) + (-6:K) • ((word A N [false,false,false,true,false,true]) v) + (-7:K) • ((word A N [false,false,false,true,true]) v) + (17:K) • ((word A N [false,false,true,true,true]) v) + (-3:K) • ((word A N [false,false,true,false,true]) v) + (36:K) • ((word A N [false,false,true,false,false,true]) v) + (7:K) • ((word A N [false,true,false,true,true]) v) + (-3:K) • ((word A N [false,true,false,false,true]) v) + (-6:K) • ((word A N [false,true,false,false,false,true]) v) + (-22:K) • ((word A N [false,false,false,false,false,true]) v) + (20:K) • ((word A N [false,false,true,false,true,true]) v) + (10:K) • ((word A N [false,true,true,true,true]) v) + (20:K) • ((word A N [false,true,false,false,true,true]) v) + (10:K) • ((word A N [true,false,true,true,true]) v) + (-9:K) • ((word A N [true,false,false,true,true]) v) + (53:K) • ((word A N [true,false,false,false,true,true]) v) + (-20:K) • ((word A N [false,false,true,true,true,true]) v) + (-1:K) • ((word A N [false,false,false,false,true]) v) + (-19:K) • ((word A N [true,false,false,false,true]) v) + (-163:K) • ((word A N [true,false,false,false,false,true]) v) + (3:K) • ((word A N [true,false,true,false,false,true]) v) + (3:K) • ((word A N [true,false,true,false,true,true]) v) + (3:K) • ((word A N [true,false,true,false,true,false]) v) + (-50:K) • ((word A N [true,false,false,true,false,true]) v) + (6:K) • ((word A N [true,false,false,true,true,true]) v) + (20:K) • ((word A N [true,false,false,true,false,false]) v) + (51:K) • ((word A N [true,false,true,false,false,false]) v) + (3:K) • ((word A N [true,true,false,true,false,false]) v) + (62:K) • ((word A N [true,true,false,false,false,false]) v) + (-55:K) • ((word A N [true,false,false,false,false,false]) v) + (3:K) • ((word A N [true,true,false,true,false,true]) v) + (17:K) • ((word A N [true,true,false,false,true,false]) v) + (54:K) • ((word A N [true,false,false,false,true,false]) v) + (27:K) • ((word A N [true,false,false,true,true,false]) v)=0 := by
  have r0:(1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(2:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r3
  have r4:(2:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,false,false,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,false,false,true,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r5
  have r6:(1:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r6
  have r7:(1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r7
  have r8:(2:K) • ((word A N [true,false,true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v) + (2:K) • ((word A N [true,false,true,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false,true]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,true,false] (by decide))),(show (word A N [true,false,true,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,true,false,false] (by decide))),(show (word A N [true,false,true,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r8
  have r9:(1:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(1:K) • ((word A N [true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(2:K) • ((word A N [true,false,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(2:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,false] (by decide))),(show (word A N [true,false,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,false] (by decide))),(show (word A N [true,false,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,false] (by decide))),(show (word A N [true,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r11
  have r12:(1:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r12
  have r13:(2:K) • ((word A N [true,false,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(2:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(2:K) • ((word A N [true,false,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(2:K) • ((word A N [true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,false] (by decide))),(show (word A N [true,false,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,false] (by decide))),(show (word A N [true,false,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,false] (by decide))),(show (word A N [true,false,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(2:K) • ((word A N [true,true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (2:K) • ((word A N [true,true,false,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(2:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,true,false] (by decide))),(show (word A N [true,true,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,true,false,false] (by decide))),(show (word A N [true,true,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(2:K) • ((word A N [true,false,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,true] (by decide))),(show (word A N [true,false,false,false,true,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r17
  linear_combination (norm:=module) (44:K) • row0 + (-3:K) • row1 + (42:K) • row2 + (-62:K) • row3 + (10:K) • row4 + (-20:K) • row5 + (-1:K) • row6 + (-19:K) • row7 + (-24:K) • row8 + (-125:K) • row9 + (-21:K) • row10 + (24:K) • row11 + (-55:K) • row12 + (24:K) • row13 + (38:K) • row14 + (27:K) • row15 + (-21:K) • row16 + (27:K) • row17

theorem source_ANNA_part2 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (10:K) • ((word A N [true,false,false,false,true]) v) + (16:K) • ((word A N [true,false,false,false,false]) v) + (83:K) • ((word A N [true,false,false,false,false,false]) v) + (5:K) • ((word A N [true,false,false,true,false]) v) + (16:K) • ((word A N [true,false,false,true]) v) + (8:K) • ((word A N [true,false,true,true]) v) + (8:K) • ((word A N [true,false,true,false]) v) + (5:K) • ((word A N [true,false,true,false,false]) v) + (8:K) • ((word A N [true,true,false,true]) v) + (8:K) • ((word A N [true,true,false,false]) v) + (15:K) • ((word A N [true,true,false,false,false]) v) + (-22:K) • ((word A N [true,false,false,false,false,true]) v) + (-22:K) • ((word A N [true,false,false,false,true,false]) v) + (21:K) • ((word A N [true,false,false,true,true]) v) + (-22:K) • ((word A N [true,false,false,true,false,false]) v) + (5:K) • ((word A N [true,false,true,false,true]) v) + (-53:K) • ((word A N [true,false,true,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (32:K) • ((word A N [true,false,false,false,true,true]) v) + (32:K) • ((word A N [true,false,false,true,false,true]) v) + (16:K) • ((word A N [true,false,true,true,true]) v) + (16:K) • ((word A N [true,true,false,true,true]) v) + (15:K) • ((word A N [true,true,false,false,true]) v) + (32:K) • ((word A N [true,true,false,false,false,true]) v) + (16:K) • ((word A N [false,true,true,true,true]) v) + (-2:K) • ((word A N [true,true,false,false,false,false]) v) + (13:K) • ((word A N [true,true,true,true,true]) v) + (-29:K) • ((word A N [false,false,true,false,false]) v) + (-29:K) • ((word A N [false,false,false,false,false]) v) + (42:K) • ((word A N [false,false,false,false,false,false]) v) + (-14:K) • ((word A N [false,true,false,false,true]) v) + (-16:K) • ((word A N [false,true,false,false,false]) v) + (-32:K) • ((word A N [false,true,false,false,false,false]) v) + (-15:K) • ((word A N [false,false,true,false,true]) v) + (33:K) • ((word A N [false,false,false,false,true]) v) + (-30:K) • ((word A N [false,false,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (6:K) • ((word A N [false,true,true,false,false,false]) v) + (-40:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,true,false,false]) v) + (4:K) • ((word A N [false,true,true,false,false,true]) v)=0 := by
  have r0:(1:K) • ((word A N [true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r0
  have r1:(2:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false]) v)=0:=by
    exact r1
  have r2:(2:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(2:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false]) v)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(2:K) • ((word A N [true,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [true,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [false,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,true,true,true,true]) v)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r6
  have r7:(1:K) • ((word A N [true,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [true,true,true,true,true]) v)=0:=by
    exact r7
  have r8:(1:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    exact r9
  have r10:(1:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r13
  have r14:(2:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (2:K) • ((word A N [false,true,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(2:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (2:K) • ((word A N [false,true,true,false,false,false]) v)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [false,false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [false,false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(1:K) • ((word A N [false,false,true,true,false,false]) v) + (1:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,false,false,true,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,false,true,true,false,false]) v) + (1:K) • ((word A N [false,false,false,true,false,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true,false,false] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(1:K) • ((word A N [false,true,true,false,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false,false]) v) + (2:K) • ((word A N [false,true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [false,true,true,false,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,true,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r17
  linear_combination (norm:=module) (16:K) • row0 + (8:K) • row1 + (-11:K) • row2 + (-31:K) • row3 + (16:K) • row4 + (16:K) • row5 + (-1:K) • row6 + (13:K) • row7 + (-29:K) • row8 + (142:K) • row9 + (-16:K) • row10 + (-15:K) • row11 + (48:K) • row12 + (51:K) • row13 + (1:K) • row14 + (-42:K) • row15 + (2:K) • row16 + (4:K) • row17

end RankFiveQ1RepeatD2Cert
