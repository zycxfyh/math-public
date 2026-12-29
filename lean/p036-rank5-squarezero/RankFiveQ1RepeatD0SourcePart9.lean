import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD0Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_ANAA_part4 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (16:K) • ((word A N [false,false,false,false,true,false]) v) + (40:K) • ((word A N [false,true,false,false,false,false]) v) + (8:K) • ((word A N [true,false,true,true,true,false]) v) + (24:K) • ((word A N [true,false,false,true,true,false]) v) + (8:K) • ((word A N [true,true,false,true,true,false]) v) + (8:K) • ((word A N [true,true,true,false,true,false]) v) + (8:K) • ((word A N [true,true,false,false,false,true]) v) + (8:K) • ((word A N [true,true,false,false,true,false]) v) + (-4:K) • ((word A N [true,true,false,true,true]) v) + (4:K) • ((word A N [true,true,false,true,false]) v) + (4:K) • ((word A N [true,true,true,false,true]) v) + (-4:K) • ((word A N [true,true,true,false,false]) v) + (8:K) • ((word A N [true,true,true,true,false,false]) v) + (16:K) • ((word A N [true,true,true,true,false,true]) v) + (-16:K) • ((word A N [true,false,false,false,false,true]) v) + (32:K) • ((word A N [true,false,false,false,true,false]) v) + (48:K) • ((word A N [true,false,false,false,false,false]) v) + (-8:K) • ((word A N [false,false,true,true,true,true]) v) + (8:K) • ((word A N [false,true,false,false,true,true]) v) + (8:K) • ((word A N [false,true,false,false,false,true]) v) + (8:K) • ((word A N [true,true,true,true,false]) v) + (16:K) • ((word A N [false,false,true,true,false,true]) v) + (16:K) • ((word A N [false,true,false,true,false,true]) v) + (16:K) • ((word A N [false,true,true,false,false,true]) v) + (16:K) • ((word A N [true,false,true,false,false,true]) v) + (8:K) • ((word A N [true,true,false,false,true]) v)=0 := by
  have r0:(2:K) • ((word A N [false,false,false,false,true,true,false]) v) + (2:K) • ((word A N [false,false,false,true,false,true,false]) v) + (1:K) • ((word A N [false,false,true,true,true,false]) v) + (1:K) • ((word A N [false,false,true,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false,true,false]) v) + (1:K) • ((word A N [false,true,false,true,true,false]) v) + (1:K) • ((word A N [false,true,false,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [false,false,true,true,true,false]) v) + (1:K) • ((word A N [false,false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,true,true,false]) v) + (1:K) • ((word A N [false,true,false,false,true,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true,true,false] (by decide))),(show (word A N [false,false,false,true,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false,true,false] (by decide))),(show (word A N [false,false,true,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false,true,false] (by decide))),(show (word A N [false,true,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [false,false,true,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,true,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false,true,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [false,false,false,true,true,false]) v) + (1:K) • ((word A N [false,false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,false,false,true,true,false]) v) + (1:K) • ((word A N [false,false,false,false,true,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(1:K) • ((word A N [false,false,true,true,true,false]) v) + (1:K) • ((word A N [false,false,false,true,true,false]) v) + (2:K) • ((word A N [false,false,false,false,true,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,false,true,true,true,false]) v) + (1:K) • ((word A N [false,false,false,true,true,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true,true,false] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(2:K) • ((word A N [false,false,false,true,true,true,false]) v) + (2:K) • ((word A N [false,false,true,false,true,true,false]) v) + (1:K) • ((word A N [false,true,true,true,true,false]) v) + (1:K) • ((word A N [false,true,false,true,true,false]) v) + (2:K) • ((word A N [false,true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,true,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,true,true,true,true,false]) v) + (1:K) • ((word A N [false,true,false,true,true,false]) v) + (1:K) • ((word A N [true,false,true,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,true,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,true,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,true,true,false] (by decide))),(show (word A N [false,false,true,false,true,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,true,true,false] (by decide))),(show (word A N [false,true,false,false,true,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,true,true,false] (by decide))),(show (word A N [true,false,false,false,true,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,true,false] (by decide))),smul_zero,zero_add,add_zero] using r5
  have r6:(1:K) • ((word A N [false,true,true,true,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,true,true,true,true,false]) v)=0:=by
    exact r6
  have r7:(2:K) • ((word A N [true,true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,true,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (2:K) • ((word A N [true,true,false,true,false,false,false]) v) + (1:K) • ((word A N [true,true,true,false,true,false]) v) + (1:K) • ((word A N [true,true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [true,true,false,true,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,true,false,true,false]) v) + (1:K) • ((word A N [true,true,true,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,true,false] (by decide))),(show (word A N [true,true,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,true,false,false] (by decide))),(show (word A N [true,true,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,true,false,false,false] (by decide))),(show (word A N [true,true,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(2:K) • ((word A N [true,true,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (1:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,true,false,true]) v) + (1:K) • ((word A N [true,true,true,false,false]) v) + (2:K) • ((word A N [true,true,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [true,true,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (1:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,true,false,true]) v) + (1:K) • ((word A N [true,true,true,false,false]) v) + (2:K) • ((word A N [true,true,true,false,false,false]) v)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [true,true,true,true,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [true,true,true,true,false,false]) v)=0:=by
    exact r9
  have r10:(1:K) • ((word A N [true,true,true,true,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [true,true,true,true,false,true]) v)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r11
  have r12:(1:K) • ((word A N [true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r12
  have r13:(1:K) • ((word A N [false,false,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,false]) (T ((word A N []) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [false,false,true,true,true,true]) v)=0:=by
    exact r13
  have r14:(1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(2:K) • ((word A N [false,false,true,true,true,false]) v) + (2:K) • ((word A N [false,true,false,true,true,false]) v) + (2:K) • ((word A N [false,true,true,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true,true,false]) v) + (2:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,true,true,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(2:K) • ((word A N [false,false,true,true,true,false]) v) + (2:K) • ((word A N [false,true,false,true,true,false]) v) + (2:K) • ((word A N [false,true,true,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true,true,false]) v) + (2:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,true,true,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,true,false]) v)=0:=by
    exact r15
  have r16:(2:K) • ((word A N [false,false,false,true,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false,true,false]) v) + (1:K) • ((word A N [false,true,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,true,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,true,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false,true,false] (by decide))),(show (word A N [false,false,true,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false,true,false] (by decide))),(show (word A N [false,true,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,true,false] (by decide))),(show (word A N [true,false,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(2:K) • ((word A N [false,false,true,true,false,true]) v) + (2:K) • ((word A N [false,true,false,true,false,true]) v) + (2:K) • ((word A N [false,true,true,false,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,true,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [false,false,true,true,false,true]) v) + (2:K) • ((word A N [false,true,false,true,false,true]) v) + (2:K) • ((word A N [false,true,true,false,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,true,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    exact r17
  linear_combination (norm:=module) (-24:K) • row0 + (24:K) • row1 + (-8:K) • row2 + (8:K) • row3 + (40:K) • row4 + (8:K) • row5 + (-8:K) • row6 + (8:K) • row7 + (-4:K) • row8 + (8:K) • row9 + (16:K) • row10 + (-16:K) • row11 + (48:K) • row12 + (-8:K) • row13 + (8:K) • row14 + (8:K) • row15 + (-16:K) • row16 + (8:K) • row17

theorem source_ANAA_part5 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 0 (-1) v w i=0)
    (hTwo:(2:K)≠0):
    (-16:K) • ((word A N [false,false,true,true,false,true]) v) + (-16:K) • ((word A N [false,false,true,false,false,true]) v) + (-16:K) • ((word A N [false,true,false,true,false,true]) v) + (-16:K) • ((word A N [false,true,false,false,false,true]) v) + (-8:K) • ((word A N [true,true,true,true,false]) v) + (-2:K) • ((word A N [true,false,false,true]) v) + (-2:K) • ((word A N [true,false,false,false]) v) + (-8:K) • ((word A N [true,false,false,false,false]) v) + (-8:K) • ((word A N [true,true,false,false,true,true]) v) + (-8:K) • ((word A N [true,true,false,false,false,true]) v) + (-8:K) • ((word A N [true,true,false,false,true]) v) + (-8:K) • ((word A N [true,true,false,false,false]) v) + (-8:K) • ((word A N [true,true,false,false,false,false]) v) + (-32:K) • ((word A N [true,false,false,false,false,false]) v) + (-4:K) • ((word A N [true,false,false,true,false]) v) + (8:K) • ((word A N [true,false,false,true,true,true]) w) + (8:K) • ((word A N [true,false,true,false,true,true]) w) + (8:K) • ((word A N [true,true,false,false,true,true]) w) + (4:K) • ((word A N [true,true,true,true,true]) w) + (4:K) • ((word A N [true,true,true,false,true]) w) + (-8:K) • ((word A N [true,false,true,false,false,true]) w) + (-8:K) • ((word A N [true,true,false,false,false,true]) w) + (16:K) • ((word A N [true,true,true,true,false,true]) w) + (-8:K) • ((word A N [true,true,false,true,true,true]) w) + (8:K) • ((word A N [true,true,true,false,true,false]) w) + (8:K) • ((word A N [true,true,true,true,false,false]) w) + (16:K) • ((word A N [true,false,false,true,true,false]) w) + (-8:K) • ((word A N [true,false,false,true,false,false]) w) + (-8:K) • ((word A N [true,false,true,false,false,false]) w) + (24:K) • ((word A N [true,false,false,false,true,false]) w) + (8:K) • ((word A N [true,false,true,true,true,false]) w) + (8:K) • ((word A N [true,true,false,true,true,false]) w) + (8:K) • ((word A N [true,true,false,false,true,false]) w) + (16:K) • ((word A N [false,false,true,true,true,false]) w) + (16:K) • ((word A N [false,true,false,true,true,false]) w) + (16:K) • ((word A N [false,true,false,false,true,false]) w) + (-16:K) • ((word A N [false,false,false,false,true,false]) w)=0 := by
  have r0:(2:K) • ((word A N [false,false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,true,true,false,true]) v) + (1:K) • ((word A N [false,false,true,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [false,false,true,true,false,true]) v) + (1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true,false,true] (by decide))),(show (word A N [false,false,false,true,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false,false,true] (by decide))),(show (word A N [false,false,true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false,false,true] (by decide))),(show (word A N [false,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [true,true,true,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,true,true,true,false]) v)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [true,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r6
  have r7:(1:K) • ((word A N [true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r7
  have r8:(2:K) • ((word A N [true,false,false,true,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true,true]) w) + (2:K) • ((word A N [true,false,true,true,false,true]) w) + (2:K) • ((word A N [true,true,false,false,true,true]) w) + (2:K) • ((word A N [true,true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,true,true,true]) w) + (1:K) • ((word A N [true,true,true,false,true]) w) + (2:K) • ((word A N [true,true,true,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [true,false,false,true,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true,true]) w) + (2:K) • ((word A N [true,false,true,true,false,true]) w) + (2:K) • ((word A N [true,true,false,false,true,true]) w) + (2:K) • ((word A N [true,true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,true,true,true]) w) + (1:K) • ((word A N [true,true,true,false,true]) w) + (2:K) • ((word A N [true,true,true,false,false,true]) w)=0:=by
    exact r8
  have r9:(2:K) • ((word A N [true,false,false,false,true,false,true]) w) + (2:K) • ((word A N [true,false,false,true,false,false,true]) w) + (1:K) • ((word A N [true,false,true,true,false,true]) w) + (1:K) • ((word A N [true,false,true,false,false,true]) w) + (2:K) • ((word A N [true,false,true,false,false,false,true]) w) + (1:K) • ((word A N [true,true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,false,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [true,false,true,true,false,true]) w) + (1:K) • ((word A N [true,false,true,false,false,true]) w) + (1:K) • ((word A N [true,true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,true,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,true,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(2:K) • ((word A N [false,false,true,true,true,false,true]) w) + (2:K) • ((word A N [false,true,false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,true,false,true,false,true]) w) + (2:K) • ((word A N [true,false,false,true,true,false,true]) w) + (2:K) • ((word A N [true,false,true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,true,true,false,true]) w) + (1:K) • ((word A N [true,true,false,true,false,true]) w) + (2:K) • ((word A N [true,true,false,false,true,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false,true]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [true,true,true,true,false,true]) w) + (1:K) • ((word A N [true,true,false,true,false,true]) w)=0:=by
    simpa only [(show (word A N [false,false,true,true,true,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,true,true,false,true] (by decide))),(show (word A N [false,true,false,true,true,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,true,true,false,true] (by decide))),(show (word A N [false,true,true,false,true,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,true,true,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,true,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,true,true,false,true] (by decide))),(show (word A N [true,false,true,false,true,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,true,false,true,false,true] (by decide))),(show (word A N [true,true,false,false,true,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,true,false,true] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(2:K) • ((word A N [true,true,false,false,false,true,true]) w) + (2:K) • ((word A N [true,true,false,false,true,false,true]) w) + (1:K) • ((word A N [true,true,false,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true,false,true]) w) + (2:K) • ((word A N [true,true,false,true,false,false,true]) w) + (1:K) • ((word A N [true,true,true,false,true,true]) w) + (1:K) • ((word A N [true,true,true,false,false,true]) w) + (2:K) • ((word A N [true,true,true,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [true,true,false,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,true,false,true,true]) w) + (1:K) • ((word A N [true,true,true,false,false,true]) w)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,true,true] (by decide))),(show (word A N [true,true,false,false,true,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,true,false,true] (by decide))),(show (word A N [true,true,false,true,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,true,false,false,true] (by decide))),(show (word A N [true,true,true,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,true,true,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r11
  have r12:(2:K) • ((word A N [true,true,true,false,false,false,true]) w) + (2:K) • ((word A N [true,true,true,false,false,true,false]) w) + (1:K) • ((word A N [true,true,true,false,true,true]) w) + (1:K) • ((word A N [true,true,true,false,true,false]) w) + (2:K) • ((word A N [true,true,true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,true,true,false,true]) w) + (1:K) • ((word A N [true,true,true,true,false,false]) w) + (2:K) • ((word A N [true,true,true,true,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,true]) (T ((word A N []) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,true,true,false,true,true]) w) + (1:K) • ((word A N [true,true,true,false,true,false]) w) + (1:K) • ((word A N [true,true,true,true,false,true]) w) + (1:K) • ((word A N [true,true,true,true,false,false]) w)=0:=by
    simpa only [(show (word A N [true,true,true,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,true,true,false,false,false,true] (by decide))),(show (word A N [true,true,true,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,true,false,false,true,false] (by decide))),(show (word A N [true,true,true,false,true,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,true,false,true,false,false] (by decide))),(show (word A N [true,true,true,true,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,true,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r12
  have r13:(2:K) • ((word A N [true,false,false,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,false,true,false,false]) w) + (1:K) • ((word A N [true,false,false,true,true,false]) w) + (1:K) • ((word A N [true,false,false,true,false,false]) w) + (2:K) • ((word A N [true,false,false,true,false,false,false]) w) + (1:K) • ((word A N [true,false,true,false,true,false]) w) + (1:K) • ((word A N [true,false,true,false,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [true,false,false,true,true,false]) w) + (1:K) • ((word A N [true,false,false,true,false,false]) w) + (1:K) • ((word A N [true,false,true,false,true,false]) w) + (1:K) • ((word A N [true,false,true,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,false,true,false] (by decide))),(show (word A N [true,false,false,false,true,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,true,false,false] (by decide))),(show (word A N [true,false,false,true,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,true,false,false,false] (by decide))),(show (word A N [true,false,true,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(1:K) • ((word A N [true,false,false,true,true,false]) w) + (1:K) • ((word A N [true,false,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [true,false,false,true,true,false]) w) + (1:K) • ((word A N [true,false,false,false,true,false]) w)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(2:K) • ((word A N [true,false,false,false,true,true,false]) w) + (2:K) • ((word A N [true,false,false,true,false,true,false]) w) + (1:K) • ((word A N [true,false,true,true,true,false]) w) + (1:K) • ((word A N [true,false,true,false,true,false]) w) + (2:K) • ((word A N [true,false,true,false,false,true,false]) w) + (1:K) • ((word A N [true,true,false,true,true,false]) w) + (1:K) • ((word A N [true,true,false,false,true,false]) w) + (2:K) • ((word A N [true,true,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [true,false,true,true,true,false]) w) + (1:K) • ((word A N [true,false,true,false,true,false]) w) + (1:K) • ((word A N [true,true,false,true,true,false]) w) + (1:K) • ((word A N [true,true,false,false,true,false]) w)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,true,true,false] (by decide))),(show (word A N [true,false,false,true,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,true,false,true,false] (by decide))),(show (word A N [true,false,true,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,true,false,false,true,false] (by decide))),(show (word A N [true,true,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(2:K) • ((word A N [false,false,false,false,true,true,false]) w) + (2:K) • ((word A N [false,false,false,true,false,true,false]) w) + (1:K) • ((word A N [false,false,true,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,true,false]) w) + (2:K) • ((word A N [false,false,true,false,false,true,false]) w) + (1:K) • ((word A N [false,true,false,true,true,false]) w) + (1:K) • ((word A N [false,true,false,false,true,false]) w) + (2:K) • ((word A N [false,true,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,false,true,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,true,true,false]) w) + (1:K) • ((word A N [false,true,false,false,true,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,true,true,false] (by decide))),(show (word A N [false,false,false,true,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,false,true,false] (by decide))),(show (word A N [false,false,true,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,false,true,false] (by decide))),(show (word A N [false,true,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(1:K) • ((word A N [false,false,true,false,true,false]) w) + (1:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [false,false,true,false,true,false]) w) + (1:K) • ((word A N [false,false,false,false,true,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r17
  linear_combination (norm:=module) (-16:K) • row0 + (-8:K) • row1 + (-2:K) • row2 + (-8:K) • row3 + (-8:K) • row4 + (8:K) • row5 + (-24:K) • row6 + (-4:K) • row7 + (4:K) • row8 + (-8:K) • row9 + (8:K) • row10 + (-8:K) • row11 + (8:K) • row12 + (-8:K) • row13 + (24:K) • row14 + (8:K) • row15 + (16:K) • row16 + (-16:K) • row17

end RankFiveQ1RepeatD0Cert
