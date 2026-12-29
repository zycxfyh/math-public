import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_AA_part4 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-102:K) • ((word A N [true,true,false,false,false,true]) v) + (-51:K) • ((word A N [true,true,false,false,true,true]) v) + (-23:K) • ((word A N [true,true,false,false,true,false]) v) + (-17:K) • ((word A N [true,true,false,true,false,true]) v) + (-17:K) • ((word A N [true,true,false,true,false,false]) v) + (-17:K) • ((word A N [true,true,true,false,false,true]) v) + (-17:K) • ((word A N [true,true,true,false,false,false]) v) + (-17:K) • ((word A N [true,true,true,true,false,false]) v) + (-51:K) • ((word A N [true,true,true,true,false,true]) v) + (-6:K) • ((word A N [false,false,true,true,true,false]) v) + (-6:K) • ((word A N [false,true,false,true,true,false]) v) + (14:K) • ((word A N [false,true,true,true,false]) v) + (14:K) • ((word A N [true,false,true,true,false]) v) + (-3:K) • ((word A N [true,true,false,true,false]) v) + (52:K) • ((word A N [false,false,true,false,true,false]) v) + (46:K) • ((word A N [false,true,false,false,true,false]) v) + (52:K) • ((word A N [true,false,false,false,true,false]) v) + (40:K) • ((word A N [false,false,false,true,true,false]) v) + (40:K) • ((word A N [false,false,true,true,false]) v) + (20:K) • ((word A N [false,true,false,true,false]) v) + (20:K) • ((word A N [true,false,false,true,false]) v) + (-68:K) • ((word A N [false,false,true,false,true,true]) v) + (68:K) • ((word A N [false,false,true,true,true]) v) + (34:K) • ((word A N [false,true,false,true,true]) v) + (-34:K) • ((word A N [false,true,false,false,true,true]) v) + (34:K) • ((word A N [true,false,false,true,true]) v) + (68:K) • ((word A N [true,false,false,false,true,true]) v) + (-68:K) • ((word A N [false,false,true,true,true,true]) v) + (-136:K) • ((word A N [false,false,false,false,true,true]) v) + (-102:K) • ((word A N [false,true,false,false,false,true]) v) + (-6:K) • ((word A N [false,false,true,true,false,false]) v) + (-6:K) • ((word A N [false,true,false,true,false,false]) v) + (-6:K) • ((word A N [false,true,true,false,false,false]) v) + (-6:K) • ((word A N [false,true,true,false,false]) v) + (-6:K) • ((word A N [true,false,false,true,false,false]) v) + (-6:K) • ((word A N [true,false,true,false,false,false]) v) + (-6:K) • ((word A N [true,false,true,false,false]) v) + (-3:K) • ((word A N [true,true,true,false,false]) v) + (-3:K) • ((word A N [true,true,false,false,false]) v) + (-40:K) • ((word A N [true,true,false,false,false,false]) v) + (-34:K) • ((word A N [false,false,true,true,false,true]) v) + (-34:K) • ((word A N [false,true,false,true,false,true]) v) + (-34:K) • ((word A N [false,true,true,false,false,true]) v) + (-34:K) • ((word A N [false,true,true,false,true]) v) + (-34:K) • ((word A N [true,false,false,true,false,true]) v) + (-34:K) • ((word A N [true,false,true,false,false,true]) v) + (-34:K) • ((word A N [true,false,true,false,true]) v) + (-17:K) • ((word A N [true,true,true,false,true]) v) + (-17:K) • ((word A N [true,true,false,false,true]) v) + (-34:K) • ((word A N [false,true,false,true,true,true]) v) + (-34:K) • ((word A N [false,true,true,false,true,true]) v) + (-34:K) • ((word A N [true,false,false,true,true,true]) v) + (-34:K) • ((word A N [true,false,true,false,true,true]) v) + (-17:K) • ((word A N [true,true,true,true,true]) v) + (-17:K) • ((word A N [true,true,false,true,true]) v)=0 := by
  have r0:(2:K) • ((word A N [true,true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (2:K) • ((word A N [true,true,false,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,true,false] (by decide))),(show (word A N [true,true,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,true,false,false] (by decide))),(show (word A N [true,true,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [true,true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,true,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [true,true,true,true,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,true,true,true,false,false]) v)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,true,true,true,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,true,true,true,false,true]) v)=0:=by
    exact r3
  have r4:(2:K) • ((word A N [false,false,true,true,true,false]) v) + (2:K) • ((word A N [false,true,false,true,true,false]) v) + (2:K) • ((word A N [false,true,true,false,true,false]) v) + (2:K) • ((word A N [false,true,true,true,false]) v) + (2:K) • ((word A N [true,false,false,true,true,false]) v) + (2:K) • ((word A N [true,false,true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,true,false]) v) + (1:K) • ((word A N [true,true,true,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [false,false,true,true,true,false]) v) + (2:K) • ((word A N [false,true,false,true,true,false]) v) + (2:K) • ((word A N [false,true,true,false,true,false]) v) + (2:K) • ((word A N [false,true,true,true,false]) v) + (2:K) • ((word A N [true,false,false,true,true,false]) v) + (2:K) • ((word A N [true,false,true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,true,false]) v) + (1:K) • ((word A N [true,true,true,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,true,false]) v)=0:=by
    exact r4
  have r5:(2:K) • ((word A N [false,false,false,true,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [false,false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,true,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false,true,false] (by decide))),(show (word A N [false,false,true,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false,true,false] (by decide))),(show (word A N [false,true,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,true,false] (by decide))),(show (word A N [true,false,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r5
  have r6:(1:K) • ((word A N [true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,false,true,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(2:K) • ((word A N [false,false,false,true,true,false]) v) + (2:K) • ((word A N [false,false,true,false,true,false]) v) + (2:K) • ((word A N [false,false,true,true,false]) v) + (1:K) • ((word A N [false,true,true,true,false]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [false,false,false,true,true,false]) v) + (2:K) • ((word A N [false,false,true,false,true,false]) v) + (2:K) • ((word A N [false,false,true,true,false]) v) + (1:K) • ((word A N [false,true,true,true,false]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v)=0:=by
    exact r7
  have r8:(2:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,false,false,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,false,false,true,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(1:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [false,false,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,false]) (T ((word A N []) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,false,true,true,true,true]) v)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r12
  have r13:(2:K) • ((word A N [false,false,true,true,false,false]) v) + (2:K) • ((word A N [false,true,false,true,false,false]) v) + (2:K) • ((word A N [false,true,true,false,false,false]) v) + (2:K) • ((word A N [false,true,true,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,true,false,false]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(2:K) • ((word A N [false,false,true,true,false,false]) v) + (2:K) • ((word A N [false,true,false,true,false,false]) v) + (2:K) • ((word A N [false,true,true,false,false,false]) v) + (2:K) • ((word A N [false,true,true,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,true,false,false]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r13
  have r14:(2:K) • ((word A N [false,false,true,true,false,true]) v) + (2:K) • ((word A N [false,true,false,true,false,true]) v) + (2:K) • ((word A N [false,true,true,false,false,true]) v) + (2:K) • ((word A N [false,true,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(2:K) • ((word A N [false,false,true,true,false,true]) v) + (2:K) • ((word A N [false,true,false,true,false,true]) v) + (2:K) • ((word A N [false,true,true,false,false,true]) v) + (2:K) • ((word A N [false,true,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(1:K) • ((word A N [true,true,true,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [true,true,true,true,false]) v)=0:=by
    exact r16
  have r17:(2:K) • ((word A N [false,false,true,true,true,true]) v) + (2:K) • ((word A N [false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,true,true,false,true,true]) v) + (2:K) • ((word A N [false,true,true,true,true]) v) + (2:K) • ((word A N [true,false,false,true,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true,true]) v) + (2:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,true,true,true,true]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (2:K) • ((word A N [true,true,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [false,false,true,true,true,true]) v) + (2:K) • ((word A N [false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,true,true,false,true,true]) v) + (2:K) • ((word A N [false,true,true,true,true]) v) + (2:K) • ((word A N [true,false,false,true,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true,true]) v) + (2:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,true,true,true,true]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (2:K) • ((word A N [true,true,false,false,true,true]) v)=0:=by
    exact r17
  linear_combination (norm:=module) (-17:K) • row0 + (-17:K) • row1 + (-17:K) • row2 + (-51:K) • row3 + (-3:K) • row4 + (6:K) • row5 + (6:K) • row6 + (20:K) • row7 + (34:K) • row8 + (-68:K) • row9 + (-136:K) • row10 + (34:K) • row11 + (-102:K) • row12 + (-3:K) • row13 + (-17:K) • row14 + (-34:K) • row15 + (3:K) • row16 + (-17:K) • row17

theorem source_AA_part5 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (68:K) • ((word A N [false,false,true,true,true,true]) v) + (34:K) • ((word A N [false,true,false,true,true,true]) v) + (34:K) • ((word A N [true,false,true,true,true,true]) v) + (34:K) • ((word A N [true,false,false,true,true,true]) v) + (68:K) • ((word A N [false,false,true,false,true,true]) v) + (34:K) • ((word A N [false,true,true,false,true,true]) v) + (34:K) • ((word A N [false,true,false,false,true,true]) v) + (34:K) • ((word A N [true,false,true,false,true,true]) v) + (34:K) • ((word A N [true,false,false,false,true,true]) v) + (68:K) • ((word A N [true,true,false,false,true,true]) v) + (68:K) • ((word A N [true,true,false,false,false,true]) v) + (6:K) • ((word A N [true,true,false,false,true,false]) v) + (-20:K) • ((word A N [true,true,false,false,false,false]) v) + (17:K) • ((word A N [true,true,true,true,true]) v) + (2:K) • ((word A N [true,true,true,true]) v) + (4:K) • ((word A N [false,true,true,true]) v) + (4:K) • ((word A N [true,false,true,true]) v) + (4:K) • ((word A N [true,true,false,true]) v) + (14:K) • ((word A N [true,true,true,false]) v) + (4:K) • ((word A N [true,true,true]) v) + (20:K) • ((word A N [false,false,true,true,false]) v) + (20:K) • ((word A N [false,true,false,true,false]) v) + (20:K) • ((word A N [false,true,true,false,false]) v) + (10:K) • ((word A N [false,true,true,false]) v) + (20:K) • ((word A N [true,false,false,true,false]) v) + (20:K) • ((word A N [true,false,true,false,false]) v) + (10:K) • ((word A N [true,false,true,false]) v) + (10:K) • ((word A N [true,true,false,false]) v) + (7:K) • ((word A N [true,true,false,false,false]) v) + (-4:K) • ((word A N [false,false,false,false,false]) v) + (-13:K) • ((word A N [true,true,false,false,true]) v) + (-20:K) • ((word A N [false,false,false,true,false]) v) + (-20:K) • ((word A N [false,false,true,false,false]) v) + (-10:K) • ((word A N [false,false,true,false]) v) + (-10:K) • ((word A N [false,true,false,false]) v) + (-20:K) • ((word A N [false,true,false,false,false]) v) + (-10:K) • ((word A N [true,false,false,false]) v) + (-20:K) • ((word A N [true,false,false,false,false]) v) + (10:K) • ((word A N [false,false,false,false]) v) + (-8:K) • ((word A N [false,false,false]) w) + (-4:K) • ((word A N [false,false,false,false]) w) + (-4:K) • ((word A N [false,false,true]) v) + (-4:K) • ((word A N [false,false,true]) w) + (-8:K) • ((word A N [false,true,false]) v) + (-4:K) • ((word A N [false,true,false]) w) + (-4:K) • ((word A N [true,false,false]) w) + (-4:K) • ((word A N [true,true,false]) v) + (-4:K) • ((word A N [false,false]) w) + (-4:K) • ((word A N [false,true]) v) + (-4:K) • ((word A N [false,true]) w) + (-4:K) • ((word A N [true,false]) v) + (-4:K) • ((word A N [true,false]) w) + (-4:K) • ((word A N [true,true]) v)=0 := by
  have r0:(2:K) • ((word A N [false,false,false,true,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,true,true,true] (by decide))),(show (word A N [false,false,true,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,true,true,true] (by decide))),(show (word A N [false,true,false,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,true,true,true] (by decide))),(show (word A N [true,false,false,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(2:K) • ((word A N [false,false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false,true,true] (by decide))),(show (word A N [false,false,true,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false,true,true] (by decide))),(show (word A N [false,true,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,true,true] (by decide))),(show (word A N [true,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [false,true,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,true,true,true,true,true]) v)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(1:K) • ((word A N [true,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [true,true,true,true,true]) v)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,true,true,true]) v)=0:=by
    exact r6
  have r7:(2:K) • ((word A N [false,true,true,true]) v) + (2:K) • ((word A N [true,false,true,true]) v) + (2:K) • ((word A N [true,true,false,true]) v) + (2:K) • ((word A N [true,true,true,false]) v) + (2:K) • ((word A N [true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.R5
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [false,true,true,true]) v) + (2:K) • ((word A N [true,false,true,true]) v) + (2:K) • ((word A N [true,true,false,true]) v) + (2:K) • ((word A N [true,true,true,false]) v) + (2:K) • ((word A N [true,true,true]) v)=0:=by
    exact r7
  have r8:(2:K) • ((word A N [false,false,true,true,false]) v) + (2:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,true,false,false]) v) + (2:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false]) v) + (1:K) • ((word A N [true,true,true,false]) v) + (1:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [false,false,true,true,false]) v) + (2:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,true,false,false]) v) + (2:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false]) v) + (1:K) • ((word A N [true,true,true,false]) v) + (1:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false]) v)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    exact r9
  have r10:(1:K) • ((word A N [true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r10
  have r11:(2:K) • ((word A N [false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false]) v) + (1:K) • ((word A N [false,true,true,false]) v) + (1:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(2:K) • ((word A N [false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false]) v) + (1:K) • ((word A N [false,true,true,false]) v) + (1:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [false,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [false,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    exact r12
  have r13:(2:K) • ((word A N [true,false,false]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [true]) z) (hy 0)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row13:(2:K) • ((word A N [true,false,false]) v)=0:=by
    exact r13
  have r14:(4:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w) + (2:K) • ((word A N [false,false,true]) v) + (4:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true]) w) + (2:K) • ((word A N [false,true,false]) v) + (4:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false]) w) + (2:K) • ((word A N [false,true,true]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 2)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row14:(4:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w) + (2:K) • ((word A N [false,false,true]) v) + (4:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true]) w) + (2:K) • ((word A N [false,true,false]) v) + (4:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false]) w) + (2:K) • ((word A N [false,true,true]) v)=0:=by
    exact r14
  have r15:(2:K) • ((word A N [true,false,false]) v) + (4:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,false,true]) v) + (2:K) • ((word A N [true,true,false]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [true]) z) (hy 1)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row15:(2:K) • ((word A N [true,false,false]) v) + (4:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,false,true]) v) + (2:K) • ((word A N [true,true,false]) v)=0:=by
    exact r15
  have r16:(4:K) • ((word A N [false,false,true]) v) + (2:K) • ((word A N [false,false]) w) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,true]) v) + (4:K) • ((word A N [false,true,false]) v) + (2:K) • ((word A N [false,true]) w) + (2:K) • ((word A N [true,false]) v) + (4:K) • ((word A N [true,false,false]) v) + (2:K) • ((word A N [true,false]) w) + (2:K) • ((word A N [true,true]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N []) z) (hy 2)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row16:(4:K) • ((word A N [false,false,true]) v) + (2:K) • ((word A N [false,false]) w) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,true]) v) + (4:K) • ((word A N [false,true,false]) v) + (2:K) • ((word A N [false,true]) w) + (2:K) • ((word A N [true,false]) v) + (4:K) • ((word A N [true,false,false]) v) + (2:K) • ((word A N [true,false]) w) + (2:K) • ((word A N [true,true]) v)=0:=by
    exact r16
  have r17:(2:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true]) v) + (1:K) • ((word A N [false,true,true]) v) + (1:K) • ((word A N [false,true,false]) v) + (2:K) • ((word A N [false,true,false,false]) v) + (1:K) • ((word A N [true,false,true]) v) + (1:K) • ((word A N [true,false,false]) v) + (2:K) • ((word A N [true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true]) v) + (1:K) • ((word A N [false,true,true]) v) + (1:K) • ((word A N [false,true,false]) v) + (2:K) • ((word A N [false,true,false,false]) v) + (1:K) • ((word A N [true,false,true]) v) + (1:K) • ((word A N [true,false,false]) v) + (2:K) • ((word A N [true,false,false,false]) v)=0:=by
    exact r17
  linear_combination (norm:=module) (34:K) • row0 + (34:K) • row1 + (-34:K) • row2 + (68:K) • row3 + (6:K) • row4 + (17:K) • row5 + (2:K) • row6 + (2:K) • row7 + (10:K) • row8 + (-24:K) • row9 + (-13:K) • row10 + (-10:K) • row11 + (10:K) • row12 + (4:K) • row13 + (-2:K) • row14 + (-2:K) • row15 + (-2:K) • row16 + (4:K) • row17

theorem source_AA_part6 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-4:K) • ((word A N [false,false,true]) v) + (4:K) • ((word A N [false,false,false]) v) + (-8:K) • ((word A N [false,false,false,false]) v) + (-14:K) • ((word A N [false,true,true,true,false]) v) + (-14:K) • ((word A N [true,false,true,true,false]) v) + (-14:K) • ((word A N [true,true,false,true,false]) v) + (-14:K) • ((word A N [true,true,true,false,false]) v) + (-14:K) • ((word A N [true,true,true,false]) v) + (-112:K) • ((word A N [true,false,false,false,false,true]) v) + (4:K) • ((word A N [false,false]) w) + (4:K) • ((word A N [false,true]) v) + (4:K) • ((word A N [true,false]) v)=0 := by
  have r0:(1:K) • ((word A N [false,false,true]) v) + (1:K) • ((word A N [false,false,false]) v) + (2:K) • ((word A N [false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [false,false,true]) v) + (1:K) • ((word A N [false,false,false]) v) + (2:K) • ((word A N [false,false,false,false]) v)=0:=by
    exact r0
  have r1:(2:K) • ((word A N [false,true,true,true,false]) v) + (2:K) • ((word A N [true,false,true,true,false]) v) + (2:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,true,false,false]) v) + (2:K) • ((word A N [true,true,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.R5
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [false,true,true,true,false]) v) + (2:K) • ((word A N [true,false,true,true,false]) v) + (2:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,true,false,false]) v) + (2:K) • ((word A N [true,true,true,false]) v)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r2
  have r3:(2:K) • ((word A N [false,false]) v) + (4:K) • ((word A N [false,false,false]) v) + (2:K) • ((word A N [false,false]) w) + (2:K) • ((word A N [false,true]) v) + (2:K) • ((word A N [true,false]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N []) z) (hy 1)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false]) v) + (4:K) • ((word A N [false,false,false]) v) + (2:K) • ((word A N [false,false]) w) + (2:K) • ((word A N [false,true]) v) + (2:K) • ((word A N [true,false]) v)=0:=by
    exact r3
  have r4:(2:K) • ((word A N [false,false]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N []) z) (hy 0)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [false,false]) v)=0:=by
    exact r4
  linear_combination (norm:=module) (-4:K) • row0 + (-7:K) • row1 + (-112:K) • row2 + (2:K) • row3 + (-2:K) • row4

end RankFiveQ1RepeatD2Cert
