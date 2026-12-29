import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem op_AAA_part4 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (-5:K) • ((word A N [true,true,true,false,false,true]) x) + (-5:K) • ((word A N [true,true,true,false,false,false]) x) + (-5:K) • ((word A N [true,true,true,true,false,false]) x) + (-15:K) • ((word A N [true,true,true,true,false,true]) x) + (20:K) • ((word A N [false,false,true,true,true]) x) + (10:K) • ((word A N [false,true,false,true,true]) x) + (10:K) • ((word A N [true,false,false,true,true]) x) + (30:K) • ((word A N [true,false,false,false,true,true]) x) + (32:K) • ((word A N [false,false,false,false,true,true]) x) + (-30:K) • ((word A N [false,true,false,false,false,true]) x) + (-6:K) • ((word A N [true,true,false,false,true]) x) + (-1:K) • ((word A N [true,true,false,false,false]) x) + (-12:K) • ((word A N [true,true,false,false,false,false]) x) + (-10:K) • ((word A N [false,false,true,true,false,true]) x) + (-10:K) • ((word A N [false,true,false,true,false,true]) x) + (-10:K) • ((word A N [false,true,true,false,false,true]) x) + (-10:K) • ((word A N [false,true,true,false,true]) x) + (-10:K) • ((word A N [true,false,false,true,false,true]) x) + (-10:K) • ((word A N [true,false,true,false,false,true]) x) + (-10:K) • ((word A N [true,false,true,false,true]) x) + (-5:K) • ((word A N [true,true,true,false,true]) x) + (-5:K) • ((word A N [true,true,false,true,true]) x) + (10:K) • ((word A N [true,true,false,false,true,true]) x) + (10:K) • ((word A N [true,false,true,true,true,true]) x)=0 := by
  have r0:(1:K) • ((word A N [true,true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,true]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,true,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,true,true,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [true,true,true,true,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,true,true,true,false,false]) x)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [true,true,true,true,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,true,true,true,false,true]) x)=0:=by
    exact r2
  have r3:(2:K) • ((word A N [false,false,false,true,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true,true]) x) + (2:K) • ((word A N [false,false,true,true,true]) x) + (1:K) • ((word A N [false,true,true,true,true]) x) + (1:K) • ((word A N [false,true,false,true,true]) x) + (2:K) • ((word A N [false,true,false,false,true,true]) x) + (1:K) • ((word A N [true,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false,false,true,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true,true]) x) + (2:K) • ((word A N [false,false,true,true,true]) x) + (1:K) • ((word A N [false,true,true,true,true]) x) + (1:K) • ((word A N [false,true,false,true,true]) x) + (2:K) • ((word A N [false,true,false,false,true,true]) x) + (1:K) • ((word A N [true,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [false,false,true,true,true,true]) x) + (1:K) • ((word A N [false,false,false,true,true,true]) x) + (2:K) • ((word A N [false,false,false,false,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,false,true,true,true,true]) x) + (1:K) • ((word A N [false,false,false,true,true,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(1:K) • ((word A N [false,false,true,false,true,true]) x) + (1:K) • ((word A N [false,false,false,false,true,true]) x) + (2:K) • ((word A N [false,false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,true,false,true,true]) x) + (1:K) • ((word A N [false,false,false,false,true,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r5
  have r6:(1:K) • ((word A N [false,false,true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,false]) (T ((word A N []) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,true,true,true,true]) x)=0:=by
    exact r6
  have r7:(1:K) • ((word A N [false,true,false,false,true,true]) x) + (1:K) • ((word A N [false,true,false,false,false,true]) x) + (2:K) • ((word A N [false,true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [false,true,false,false,true,true]) x) + (1:K) • ((word A N [false,true,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(1:K) • ((word A N [true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    exact r8
  have r9:(2:K) • ((word A N [false,false,true,true,false,true]) x) + (2:K) • ((word A N [false,true,false,true,false,true]) x) + (2:K) • ((word A N [false,true,true,false,false,true]) x) + (2:K) • ((word A N [false,true,true,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,true,false,true]) x) + (1:K) • ((word A N [true,true,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(2:K) • ((word A N [false,false,true,true,false,true]) x) + (2:K) • ((word A N [false,true,false,true,false,true]) x) + (2:K) • ((word A N [false,true,true,false,false,true]) x) + (2:K) • ((word A N [false,true,true,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,true,false,true]) x) + (1:K) • ((word A N [true,true,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    exact r9
  have r10:(1:K) • ((word A N [true,true,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [true,true,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,false,false,false,true,true]) x)=0:=by
    exact r11
  have r12:(2:K) • ((word A N [false,false,true,true,true,true]) x) + (2:K) • ((word A N [false,true,false,true,true,true]) x) + (2:K) • ((word A N [false,true,true,false,true,true]) x) + (2:K) • ((word A N [false,true,true,true,true]) x) + (2:K) • ((word A N [true,false,false,true,true,true]) x) + (2:K) • ((word A N [true,false,true,false,true,true]) x) + (2:K) • ((word A N [true,false,true,true,true]) x) + (1:K) • ((word A N [true,true,true,true,true]) x) + (1:K) • ((word A N [true,true,false,true,true]) x) + (2:K) • ((word A N [true,true,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(2:K) • ((word A N [false,false,true,true,true,true]) x) + (2:K) • ((word A N [false,true,false,true,true,true]) x) + (2:K) • ((word A N [false,true,true,false,true,true]) x) + (2:K) • ((word A N [false,true,true,true,true]) x) + (2:K) • ((word A N [true,false,false,true,true,true]) x) + (2:K) • ((word A N [true,false,true,false,true,true]) x) + (2:K) • ((word A N [true,false,true,true,true]) x) + (1:K) • ((word A N [true,true,true,true,true]) x) + (1:K) • ((word A N [true,true,false,true,true]) x) + (2:K) • ((word A N [true,true,false,false,true,true]) x)=0:=by
    exact r12
  have r13:(2:K) • ((word A N [false,false,false,true,true,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true,true,true]) x) + (2:K) • ((word A N [false,false,true,true,true,true]) x) + (1:K) • ((word A N [false,true,true,true,true,true]) x) + (1:K) • ((word A N [false,true,false,true,true,true]) x) + (2:K) • ((word A N [false,true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,true,true,true,true]) x) + (1:K) • ((word A N [true,false,false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,false,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(2:K) • ((word A N [false,false,true,true,true,true]) x) + (1:K) • ((word A N [false,true,true,true,true,true]) x) + (1:K) • ((word A N [false,true,false,true,true,true]) x) + (1:K) • ((word A N [true,false,true,true,true,true]) x) + (1:K) • ((word A N [true,false,false,true,true,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,true,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,true,true,true,true] (by decide))),(show (word A N [false,false,true,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,true,false,true,true,true] (by decide))),(show (word A N [false,true,false,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,false,true,true,true] (by decide))),(show (word A N [true,false,false,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(2:K) • ((word A N [false,false,false,true,false,true,true]) x) + (2:K) • ((word A N [false,false,true,false,false,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true,true]) x) + (1:K) • ((word A N [false,true,true,false,true,true]) x) + (1:K) • ((word A N [false,true,false,false,true,true]) x) + (2:K) • ((word A N [false,true,false,false,false,true,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (1:K) • ((word A N [true,false,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(2:K) • ((word A N [false,false,true,false,true,true]) x) + (1:K) • ((word A N [false,true,true,false,true,true]) x) + (1:K) • ((word A N [false,true,false,false,true,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (1:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,true,false,true,true] (by decide))),(show (word A N [false,false,true,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,true,false,false,true,true] (by decide))),(show (word A N [false,true,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,false,false,true,true] (by decide))),(show (word A N [true,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(1:K) • ((word A N [false,true,true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [false,true,true,true,true,true]) x)=0:=by
    exact r15
  have r16:(1:K) • ((word A N [true,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [true,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(1:K) • ((word A N [true,true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [true,true,true,true,true]) x)=0:=by
    exact r17
  linear_combination (norm:=module) (-5:K) • row0 + (-5:K) • row1 + (-15:K) • row2 + (10:K) • row3 + (-20:K) • row4 + (-40:K) • row5 + (10:K) • row6 + (-30:K) • row7 + (-1:K) • row8 + (-5:K) • row9 + (-10:K) • row10 + (72:K) • row11 + (-5:K) • row12 + (10:K) • row13 + (10:K) • row14 + (-10:K) • row15 + (20:K) • row16 + (5:K) • row17

theorem op_AAA_part5 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (12:K) • ((word A N [true,true,false,false,false,false]) x) + (4:K) • ((word A N [true,true,true,false]) x) + (4:K) • ((word A N [true,true,true]) x) + (-8:K) • ((word A N [false,true,false,false,true]) x) + (-8:K) • ((word A N [false,true,false,false,false]) x) + (-16:K) • ((word A N [false,true,false,false,false,false]) x) + (-2:K) • ((word A N [false,false,true,true]) x) + (-2:K) • ((word A N [false,true,false,true]) x) + (-2:K) • ((word A N [true,false,false,true]) x) + (-8:K) • ((word A N [true,false,false,false,true]) x) + (-8:K) • ((word A N [true,false,false,false,false]) x) + (-16:K) • ((word A N [true,false,false,false,false,false]) x) + (-2:K) • ((word A N [false,false,false,true]) x) + (-4:K) • ((word A N [false,false,false,false,true]) x) + (-4:K) • ((word A N [false,false,true,true,true]) x) + (-4:K) • ((word A N [false,true,false,true,true]) x) + (-4:K) • ((word A N [false,true,true,false,true]) x) + (-4:K) • ((word A N [true,false,false,true,true]) x) + (-4:K) • ((word A N [true,false,true,false,true]) x) + (-4:K) • ((word A N [true,true,false,false,true]) x) + (-4:K) • ((word A N [false,false,true,true,false]) x) + (-4:K) • ((word A N [false,true,false,true,false]) x) + (-2:K) • ((word A N [false,true,true,false]) x) + (-4:K) • ((word A N [false,true,true,false,false]) x) + (-4:K) • ((word A N [true,false,false,true,false]) x) + (-2:K) • ((word A N [true,false,true,false]) x) + (-4:K) • ((word A N [true,false,true,false,false]) x) + (-2:K) • ((word A N [true,true,false,false]) x) + (-4:K) • ((word A N [true,true,false,false,false]) x)=0 := by
  have r0:(1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    exact r0
  have r1:(2:K) • ((word A N [false,true,true,true]) x) + (2:K) • ((word A N [true,false,true,true]) x) + (2:K) • ((word A N [true,true,false,true]) x) + (2:K) • ((word A N [true,true,true,false]) x) + (2:K) • ((word A N [true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) x))) rel.R5
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [false,true,true,true]) x) + (2:K) • ((word A N [true,false,true,true]) x) + (2:K) • ((word A N [true,true,false,true]) x) + (2:K) • ((word A N [true,true,true,false]) x) + (2:K) • ((word A N [true,true,true]) x)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [false,true,false,false,true]) x) + (1:K) • ((word A N [false,true,false,false,false]) x) + (2:K) • ((word A N [false,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,true,false,false,true]) x) + (1:K) • ((word A N [false,true,false,false,false]) x) + (2:K) • ((word A N [false,true,false,false,false,false]) x)=0:=by
    exact r2
  have r3:(2:K) • ((word A N [false,false,false,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true]) x) + (2:K) • ((word A N [false,false,true,true]) x) + (1:K) • ((word A N [false,true,true,true]) x) + (1:K) • ((word A N [false,true,false,true]) x) + (2:K) • ((word A N [false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,true]) x) + (1:K) • ((word A N [true,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false,false,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true]) x) + (2:K) • ((word A N [false,false,true,true]) x) + (1:K) • ((word A N [false,true,true,true]) x) + (1:K) • ((word A N [false,true,false,true]) x) + (2:K) • ((word A N [false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,true]) x) + (1:K) • ((word A N [true,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,true]) x)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [true,false,false,false,true]) x) + (1:K) • ((word A N [true,false,false,false,false]) x) + (2:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,false,false,false,true]) x) + (1:K) • ((word A N [true,false,false,false,false]) x) + (2:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [false,false,true,true]) x) + (1:K) • ((word A N [false,false,false,true]) x) + (2:K) • ((word A N [false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,true,true]) x) + (1:K) • ((word A N [false,false,false,true]) x) + (2:K) • ((word A N [false,false,false,false,true]) x)=0:=by
    exact r5
  have r6:(2:K) • ((word A N [false,false,true,true,true]) x) + (2:K) • ((word A N [false,true,false,true,true]) x) + (2:K) • ((word A N [false,true,true,false,true]) x) + (2:K) • ((word A N [false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,true,true]) x) + (2:K) • ((word A N [true,false,true,false,true]) x) + (2:K) • ((word A N [true,false,true,true]) x) + (1:K) • ((word A N [true,true,true,true]) x) + (1:K) • ((word A N [true,true,false,true]) x) + (2:K) • ((word A N [true,true,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(2:K) • ((word A N [false,false,true,true,true]) x) + (2:K) • ((word A N [false,true,false,true,true]) x) + (2:K) • ((word A N [false,true,true,false,true]) x) + (2:K) • ((word A N [false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,true,true]) x) + (2:K) • ((word A N [true,false,true,false,true]) x) + (2:K) • ((word A N [true,false,true,true]) x) + (1:K) • ((word A N [true,true,true,true]) x) + (1:K) • ((word A N [true,true,false,true]) x) + (2:K) • ((word A N [true,true,false,false,true]) x)=0:=by
    exact r6
  have r7:(1:K) • ((word A N [true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [true,true,true,true]) x)=0:=by
    exact r7
  have r8:(2:K) • ((word A N [false,false,false,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true]) x) + (2:K) • ((word A N [false,false,true,true,false]) x) + (2:K) • ((word A N [false,false,true,true]) x) + (2:K) • ((word A N [false,true,false,false,true]) x) + (2:K) • ((word A N [false,true,false,true,false]) x) + (2:K) • ((word A N [false,true,false,true]) x) + (1:K) • ((word A N [false,true,true,true]) x) + (1:K) • ((word A N [false,true,true,false]) x) + (2:K) • ((word A N [false,true,true,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [false,false,false,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true]) x) + (2:K) • ((word A N [false,false,true,true,false]) x) + (2:K) • ((word A N [false,false,true,true]) x) + (2:K) • ((word A N [false,true,false,false,true]) x) + (2:K) • ((word A N [false,true,false,true,false]) x) + (2:K) • ((word A N [false,true,false,true]) x) + (1:K) • ((word A N [false,true,true,true]) x) + (1:K) • ((word A N [false,true,true,false]) x) + (2:K) • ((word A N [false,true,true,false,false]) x)=0:=by
    exact r8
  have r9:(2:K) • ((word A N [true,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false]) x) + (2:K) • ((word A N [true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,true]) x) + (1:K) • ((word A N [true,false,true,false]) x) + (2:K) • ((word A N [true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,false,true]) x) + (1:K) • ((word A N [true,true,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(2:K) • ((word A N [true,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false]) x) + (2:K) • ((word A N [true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,true]) x) + (1:K) • ((word A N [true,false,true,false]) x) + (2:K) • ((word A N [true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,false,true]) x) + (1:K) • ((word A N [true,true,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false]) x)=0:=by
    exact r9
  linear_combination (norm:=module) (12:K) • row0 + (2:K) • row1 + (-8:K) • row2 + (2:K) • row3 + (-8:K) • row4 + (-2:K) • row5 + (-2:K) • row6 + (2:K) • row7 + (-2:K) • row8 + (-2:K) • row9

theorem op_AANA_part0 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (1:K) • ((word A N [false,false,false,true,false]) x) + (6:K) • ((word A N [false,false,false,false,true,false]) x) + (2:K) • ((word A N [false,false,true,false,false,false]) x) + (1:K) • ((word A N [false,false,true,false,false]) x) + (1:K) • ((word A N [false,true,true,false,false]) x) + (1:K) • ((word A N [false,true,false,false,false]) x) + (2:K) • ((word A N [false,true,false,false,false,false]) x) + (1:K) • ((word A N [true,false,true,false,false]) x) + (1:K) • ((word A N [true,false,false,false,false]) x) + (11:K) • ((word A N [true,false,false,false,false,false]) x) + (-5:K) • ((word A N [false,false,true,false,true]) x) + (9:K) • ((word A N [false,false,false,false,true]) x) + (10:K) • ((word A N [false,false,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false]) x) + (-16:K) • ((word A N [false,false,false,false,true,true]) x) + (14:K) • ((word A N [false,false,false,true,false,true]) x) + (8:K) • ((word A N [false,false,true,false,false,true]) x) + (-3:K) • ((word A N [false,true,true,false,true]) x) + (-7:K) • ((word A N [false,true,false,false,true]) x) + (-6:K) • ((word A N [false,true,false,false,false,true]) x) + (-3:K) • ((word A N [true,false,true,false,true]) x) + (-7:K) • ((word A N [true,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,true]) x) + (-4:K) • ((word A N [false,false,false,true,true]) x) + (-2:K) • ((word A N [false,false,true,true]) x) + (-2:K) • ((word A N [false,true,true,true]) x) + (-2:K) • ((word A N [false,true,false,true]) x) + (-2:K) • ((word A N [true,false,true,true]) x) + (-2:K) • ((word A N [true,false,false,true]) x) + (4:K) • ((word A N [false,false,false,true]) x) + (2:K) • ((word A N [false,false,false,false]) x) + (4:K) • ((word A N [false,false,false,false,false]) x)=0 := by
  have r0:(1:K) • ((word A N [false,false,false,true,false]) x) + (1:K) • ((word A N [false,false,false,false,false]) x) + (2:K) • ((word A N [false,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [false,false,false,true,false]) x) + (1:K) • ((word A N [false,false,false,false,false]) x) + (2:K) • ((word A N [false,false,false,false,false,false]) x)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [false,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,false,false,false,false]) x)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [false,false,false,false,true,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,false,false,false,true,false]) x)=0:=by
    exact r2
  have r3:(2:K) • ((word A N [false,false,false,true,false,false]) x) + (2:K) • ((word A N [false,false,true,false,false,false]) x) + (2:K) • ((word A N [false,false,true,false,false]) x) + (1:K) • ((word A N [false,true,true,false,false]) x) + (1:K) • ((word A N [false,true,false,false,false]) x) + (2:K) • ((word A N [false,true,false,false,false,false]) x) + (1:K) • ((word A N [true,false,true,false,false]) x) + (1:K) • ((word A N [true,false,false,false,false]) x) + (2:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false,false,true,false,false]) x) + (2:K) • ((word A N [false,false,true,false,false,false]) x) + (2:K) • ((word A N [false,false,true,false,false]) x) + (1:K) • ((word A N [false,true,true,false,false]) x) + (1:K) • ((word A N [false,true,false,false,false]) x) + (2:K) • ((word A N [false,true,false,false,false,false]) x) + (1:K) • ((word A N [true,false,true,false,false]) x) + (1:K) • ((word A N [true,false,false,false,false]) x) + (2:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [false,false,false,true,false,false]) x) + (1:K) • ((word A N [false,false,false,false,false,false]) x) + (2:K) • ((word A N [false,false,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,false]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,false,false,true,false,false]) x) + (1:K) • ((word A N [false,false,false,false,false,false]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(1:K) • ((word A N [false,false,true,false,false]) x) + (1:K) • ((word A N [false,false,false,false,false]) x) + (2:K) • ((word A N [false,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,true,false,false]) x) + (1:K) • ((word A N [false,false,false,false,false]) x) + (2:K) • ((word A N [false,false,false,false,false,false]) x)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [false,false,true,false,true]) x) + (1:K) • ((word A N [false,false,false,false,true]) x) + (2:K) • ((word A N [false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,true,false,true]) x) + (1:K) • ((word A N [false,false,false,false,true]) x) + (2:K) • ((word A N [false,false,false,false,false,true]) x)=0:=by
    exact r6
  have r7:(1:K) • ((word A N [false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [false,false,false,false,false,true]) x)=0:=by
    exact r7
  have r8:(1:K) • ((word A N [true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,false,false,false,true,true]) x)=0:=by
    exact r9
  have r10:(2:K) • ((word A N [false,false,false,true,false,true]) x) + (2:K) • ((word A N [false,false,true,false,false,true]) x) + (2:K) • ((word A N [false,false,true,false,true]) x) + (1:K) • ((word A N [false,true,true,false,true]) x) + (1:K) • ((word A N [false,true,false,false,true]) x) + (2:K) • ((word A N [false,true,false,false,false,true]) x) + (1:K) • ((word A N [true,false,true,false,true]) x) + (1:K) • ((word A N [true,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(2:K) • ((word A N [false,false,false,true,false,true]) x) + (2:K) • ((word A N [false,false,true,false,false,true]) x) + (2:K) • ((word A N [false,false,true,false,true]) x) + (1:K) • ((word A N [false,true,true,false,true]) x) + (1:K) • ((word A N [false,true,false,false,true]) x) + (2:K) • ((word A N [false,true,false,false,false,true]) x) + (1:K) • ((word A N [true,false,true,false,true]) x) + (1:K) • ((word A N [true,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [false,false,true,false,false,true]) x) + (1:K) • ((word A N [false,false,false,false,false,true]) x) + (2:K) • ((word A N [false,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,false,true,false,false,true]) x) + (1:K) • ((word A N [false,false,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r11
  have r12:(1:K) • ((word A N [false,false,false,true,false,true]) x) + (1:K) • ((word A N [false,false,false,false,false,true]) x) + (2:K) • ((word A N [false,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [false,false,false,true,false,true]) x) + (1:K) • ((word A N [false,false,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r12
  have r13:(1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    exact r13
  have r14:(2:K) • ((word A N [false,false,false,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true]) x) + (2:K) • ((word A N [false,false,true,true]) x) + (1:K) • ((word A N [false,true,true,true]) x) + (1:K) • ((word A N [false,true,false,true]) x) + (2:K) • ((word A N [false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,true]) x) + (1:K) • ((word A N [true,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(2:K) • ((word A N [false,false,false,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true]) x) + (2:K) • ((word A N [false,false,true,true]) x) + (1:K) • ((word A N [false,true,true,true]) x) + (1:K) • ((word A N [false,true,false,true]) x) + (2:K) • ((word A N [false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,true]) x) + (1:K) • ((word A N [true,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,true]) x)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    exact r15
  have r16:(1:K) • ((word A N [false,false,true,true]) x) + (1:K) • ((word A N [false,false,false,true]) x) + (2:K) • ((word A N [false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,false,true,true]) x) + (1:K) • ((word A N [false,false,false,true]) x) + (2:K) • ((word A N [false,false,false,false,true]) x)=0:=by
    exact r16
  have r17:(1:K) • ((word A N [false,false,false,true]) x) + (1:K) • ((word A N [false,false,false,false]) x) + (2:K) • ((word A N [false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [false,false,false,true]) x) + (1:K) • ((word A N [false,false,false,false]) x) + (2:K) • ((word A N [false,false,false,false,false]) x)=0:=by
    exact r17
  linear_combination (norm:=module) (1:K) • row0 + (2:K) • row1 + (6:K) • row2 + (1:K) • row3 + (-2:K) • row4 + (-1:K) • row5 + (5:K) • row6 + (-34:K) • row7 + (1:K) • row8 + (-16:K) • row9 + (-3:K) • row10 + (14:K) • row11 + (20:K) • row12 + (8:K) • row13 + (-2:K) • row14 + (9:K) • row15 + (2:K) • row16 + (2:K) • row17

end RankFiveQ1RepeatD2Cert
