import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD0Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem op_ANAANA_part0 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (1:K) • ((word A N [true,false,true,true,false,true]) x)=0 := by
  have r0:(2:K) • ((word A N [true,false,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,true,false,true]) x) + (1:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,false,true,true,false,true]) x) + (1:K) • ((word A N [true,false,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(2:K) • ((word A N [false,false,true,true,true,false,true]) x) + (2:K) • ((word A N [false,true,false,true,true,false,true]) x) + (2:K) • ((word A N [false,true,true,false,true,false,true]) x) + (2:K) • ((word A N [true,false,false,true,true,false,true]) x) + (2:K) • ((word A N [true,false,true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,true,true,false,true]) x) + (1:K) • ((word A N [true,true,false,true,false,true]) x) + (2:K) • ((word A N [true,true,false,false,true,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false,true]) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,true,true,true,false,true]) x) + (1:K) • ((word A N [true,true,false,true,false,true]) x)=0:=by
    simpa only [(show (word A N [false,false,true,true,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,true,true,true,false,true] (by decide))),(show (word A N [false,true,false,true,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,true,true,false,true] (by decide))),(show (word A N [false,true,true,false,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,true,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,true,false,true] (by decide))),(show (word A N [true,false,true,false,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,true,false,true] (by decide))),(show (word A N [true,true,false,false,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,true,false,true] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [true,true,true,true,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,true,true,true,false,true]) x)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [true,false,false,false,true,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,false,false,false,true,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(1:K) • ((word A N [true,false,true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [true,false,true,true,true,true]) x)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [true,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(2:K) • ((word A N [false,false,true,true,true,true,true]) x) + (2:K) • ((word A N [false,true,false,true,true,true,true]) x) + (2:K) • ((word A N [false,true,true,false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,true,true,true,true]) x) + (2:K) • ((word A N [true,false,true,false,true,true,true]) x) + (1:K) • ((word A N [true,true,true,true,true,true]) x) + (1:K) • ((word A N [true,true,false,true,true,true]) x) + (2:K) • ((word A N [true,true,false,false,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [true,true,true,true,true,true]) x) + (1:K) • ((word A N [true,true,false,true,true,true]) x)=0:=by
    simpa only [(show (word A N [false,false,true,true,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,true,true,true,true,true] (by decide))),(show (word A N [false,true,false,true,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,true,true,true,true] (by decide))),(show (word A N [false,true,true,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,true,false,true,true,true] (by decide))),(show (word A N [true,false,false,true,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,true,true,true] (by decide))),(show (word A N [true,false,true,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,true,true,true] (by decide))),(show (word A N [true,true,false,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(2:K) • ((word A N [true,false,false,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (1:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (1:K) • ((word A N [true,false,true,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,true,true] (by decide))),(show (word A N [true,false,false,false,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r8
  have r9:(1:K) • ((word A N [true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(2:K) • ((word A N [true,false,false,false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true,true]) x) + (1:K) • ((word A N [true,false,true,true,true,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,true,true,true]) x) + (1:K) • ((word A N [true,true,false,false,true,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [true,false,true,true,true,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (1:K) • ((word A N [true,true,false,true,true,true]) x) + (1:K) • ((word A N [true,true,false,false,true,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,true,true,true] (by decide))),(show (word A N [true,false,false,true,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,false,true,true] (by decide))),(show (word A N [true,false,true,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,true,true] (by decide))),(show (word A N [true,true,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [true,true,true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [true,true,true,true,true,true]) x)=0:=by
    exact r11
  linear_combination (norm:=module) (1:K) • row0 + (-1:K) • row1 + (1:K) • row2 + (1:K) • row3 + (-1:K) • row4 + (-1:K) • row5 + (-1:K) • row6 + (-1:K) • row7 + (-1:K) • row8 + (1:K) • row9 + (1:K) • row10 + (1:K) • row11

theorem op_ANANAA_part0 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (1:K) • ((word A N [true,false,true,false,true,true]) x)=0 := by
  have r0:(1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [true,true,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,true,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [true,false,true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,false,true,true,true,true]) x)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(2:K) • ((word A N [false,false,true,true,true,true,true]) x) + (2:K) • ((word A N [false,true,false,true,true,true,true]) x) + (2:K) • ((word A N [false,true,true,false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,true,true,true,true]) x) + (2:K) • ((word A N [true,false,true,false,true,true,true]) x) + (1:K) • ((word A N [true,true,true,true,true,true]) x) + (1:K) • ((word A N [true,true,false,true,true,true]) x) + (2:K) • ((word A N [true,true,false,false,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,true,true,true,true,true]) x) + (1:K) • ((word A N [true,true,false,true,true,true]) x)=0:=by
    simpa only [(show (word A N [false,false,true,true,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,true,true,true,true,true] (by decide))),(show (word A N [false,true,false,true,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,true,true,true,true] (by decide))),(show (word A N [false,true,true,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,true,false,true,true,true] (by decide))),(show (word A N [true,false,false,true,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,true,true,true] (by decide))),(show (word A N [true,false,true,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,true,true,true] (by decide))),(show (word A N [true,true,false,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(2:K) • ((word A N [true,false,false,false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true,true]) x) + (1:K) • ((word A N [true,false,true,true,true,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,true,true,true]) x) + (1:K) • ((word A N [true,true,false,false,true,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [true,false,true,true,true,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (1:K) • ((word A N [true,true,false,true,true,true]) x) + (1:K) • ((word A N [true,true,false,false,true,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,true,true,true] (by decide))),(show (word A N [true,false,false,true,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,false,true,true] (by decide))),(show (word A N [true,false,true,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,true,true] (by decide))),(show (word A N [true,true,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r5
  have r6:(1:K) • ((word A N [true,true,true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,true,true,true,true,true]) x)=0:=by
    exact r6
  linear_combination (norm:=module) (-1:K) • row0 + (1:K) • row1 + (-1:K) • row2 + (-1:K) • row3 + (-1:K) • row4 + (1:K) • row5 + (1:K) • row6

theorem op_ANNAAA_part0 (A N:E)(rel:Relations A N 1 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (1:K) • ((word A N [true,false,false,true,true,true]) x)=0 := by
  have r0:(1:K) • ((word A N [true,false,false,false,true,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,false,false,false,true,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r2
  linear_combination (norm:=module) (-1:K) • row0 + (1:K) • row1 + (1:K) • row2

end RankFiveQ1RepeatD0Cert
