import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem op_ANANA_part4 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (3:K) • ((word A N [false,false,true,false,true,false]) x) + (22:K) • ((word A N [false,false,false,false,true,false]) x) + (7:K) • ((word A N [false,false,false,true,true,false]) x) + (4:K) • ((word A N [false,false,true,true,true,false]) x) + (3:K) • ((word A N [false,true,false,true,true,false]) x) + (1:K) • ((word A N [true,false,true,true,true,false]) x) + (3:K) • ((word A N [true,false,false,true,true,false]) x) + (1:K) • ((word A N [true,true,false,true,true,false]) x) + (-1:K) • ((word A N [true,true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,true,false,true,false]) x) + (-1:K) • ((word A N [true,true,false,false,true]) x) + (-1:K) • ((word A N [true,true,false,true,true]) x) + (1:K) • ((word A N [true,true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,true,true,false,false]) x) + (3:K) • ((word A N [true,true,true,true,false,true]) x) + (2:K) • ((word A N [true,true,false,false,true,false]) x) + (-6:K) • ((word A N [false,true,false,false,true,false]) x) + (-6:K) • ((word A N [true,false,false,false,true,false]) x) + (-4:K) • ((word A N [false,false,true,true,false]) x) + (-2:K) • ((word A N [false,true,false,true,false]) x) + (-2:K) • ((word A N [true,false,false,true,false]) x) + (-2:K) • ((word A N [false,false,true,true,true,true]) x) + (2:K) • ((word A N [false,false,true,true,false,false]) x) + (2:K) • ((word A N [false,true,false,true,false,false]) x) + (2:K) • ((word A N [false,true,true,false,false,false]) x) + (2:K) • ((word A N [false,true,true,false,false]) x) + (2:K) • ((word A N [true,false,false,true,false,false]) x) + (2:K) • ((word A N [true,false,true,false,false,false]) x) + (2:K) • ((word A N [true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false]) x) + (2:K) • ((word A N [false,false,true,true,false,true]) x) + (2:K) • ((word A N [false,true,false,true,false,true]) x) + (2:K) • ((word A N [false,true,true,false,false,true]) x) + (2:K) • ((word A N [false,true,true,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,true]) x)=0 := by
  have r0:(1:K) • ((word A N [false,false,true,false,true,false]) x) + (1:K) • ((word A N [false,false,false,false,true,false]) x) + (2:K) • ((word A N [false,false,false,false,false,true,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,false]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [false,false,true,false,true,false]) x) + (1:K) • ((word A N [false,false,false,false,true,false]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [false,false,false,true,true,false]) x) + (1:K) • ((word A N [false,false,false,false,true,false]) x) + (2:K) • ((word A N [false,false,false,false,false,true,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true,false]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,false,true,true,false]) x) + (1:K) • ((word A N [false,false,false,false,true,false]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(2:K) • ((word A N [false,false,false,true,true,true,false]) x) + (2:K) • ((word A N [false,false,true,false,true,true,false]) x) + (2:K) • ((word A N [false,false,true,true,true,false]) x) + (1:K) • ((word A N [false,true,true,true,true,false]) x) + (1:K) • ((word A N [false,true,false,true,true,false]) x) + (2:K) • ((word A N [false,true,false,false,true,true,false]) x) + (1:K) • ((word A N [true,false,true,true,true,false]) x) + (1:K) • ((word A N [true,false,false,true,true,false]) x) + (2:K) • ((word A N [true,false,false,false,true,true,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,false]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(2:K) • ((word A N [false,false,true,true,true,false]) x) + (1:K) • ((word A N [false,true,true,true,true,false]) x) + (1:K) • ((word A N [false,true,false,true,true,false]) x) + (1:K) • ((word A N [true,false,true,true,true,false]) x) + (1:K) • ((word A N [true,false,false,true,true,false]) x)=0:=by
    simpa only [(show (word A N [false,false,false,true,true,true,false]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,true,true,true,false] (by decide))),(show (word A N [false,false,true,false,true,true,false]) x=0 from congrArg (fun T:E=>T x) (long [false,false,true,false,true,true,false] (by decide))),(show (word A N [false,true,false,false,true,true,false]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,false,true,true,false] (by decide))),(show (word A N [true,false,false,false,true,true,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,true,true,false] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(1:K) • ((word A N [false,true,true,true,true,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,true,true,true,true,false]) x)=0:=by
    exact r3
  have r4:(2:K) • ((word A N [true,true,false,false,false,true,false]) x) + (2:K) • ((word A N [true,true,false,false,true,false,false]) x) + (2:K) • ((word A N [true,true,false,false,true,false]) x) + (1:K) • ((word A N [true,true,false,true,true,false]) x) + (1:K) • ((word A N [true,true,false,true,false,false]) x) + (2:K) • ((word A N [true,true,false,true,false,false,false]) x) + (1:K) • ((word A N [true,true,true,false,true,false]) x) + (1:K) • ((word A N [true,true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [false]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [true,true,false,false,true,false]) x) + (1:K) • ((word A N [true,true,false,true,true,false]) x) + (1:K) • ((word A N [true,true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,true,false,true,false]) x) + (1:K) • ((word A N [true,true,true,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,true,false] (by decide))),(show (word A N [true,true,false,false,true,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,true,false,false] (by decide))),(show (word A N [true,true,false,true,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,true,false,false,false] (by decide))),(show (word A N [true,true,true,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(2:K) • ((word A N [true,true,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,true,false]) x) + (2:K) • ((word A N [true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,true,true]) x) + (1:K) • ((word A N [true,true,false,true,false]) x) + (2:K) • ((word A N [true,true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,true,false,true]) x) + (1:K) • ((word A N [true,true,true,false,false]) x) + (2:K) • ((word A N [true,true,true,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [true,true,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,true,false]) x) + (2:K) • ((word A N [true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,true,true]) x) + (1:K) • ((word A N [true,true,false,true,false]) x) + (2:K) • ((word A N [true,true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,true,false,true]) x) + (1:K) • ((word A N [true,true,true,false,false]) x) + (2:K) • ((word A N [true,true,true,false,false,false]) x)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [true,true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,true]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,true,true,false,false,true]) x) + (1:K) • ((word A N [true,true,true,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,true,true,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(1:K) • ((word A N [true,true,true,true,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [true,true,true,true,false,false]) x)=0:=by
    exact r7
  have r8:(1:K) • ((word A N [true,true,true,true,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [true,true,true,true,false,true]) x)=0:=by
    exact r8
  have r9:(2:K) • ((word A N [false,false,true,true,true,false]) x) + (2:K) • ((word A N [false,true,false,true,true,false]) x) + (2:K) • ((word A N [false,true,true,false,true,false]) x) + (2:K) • ((word A N [false,true,true,true,false]) x) + (2:K) • ((word A N [true,false,false,true,true,false]) x) + (2:K) • ((word A N [true,false,true,false,true,false]) x) + (2:K) • ((word A N [true,false,true,true,false]) x) + (1:K) • ((word A N [true,true,true,true,false]) x) + (1:K) • ((word A N [true,true,false,true,false]) x) + (2:K) • ((word A N [true,true,false,false,true,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(2:K) • ((word A N [false,false,true,true,true,false]) x) + (2:K) • ((word A N [false,true,false,true,true,false]) x) + (2:K) • ((word A N [false,true,true,false,true,false]) x) + (2:K) • ((word A N [false,true,true,true,false]) x) + (2:K) • ((word A N [true,false,false,true,true,false]) x) + (2:K) • ((word A N [true,false,true,false,true,false]) x) + (2:K) • ((word A N [true,false,true,true,false]) x) + (1:K) • ((word A N [true,true,true,true,false]) x) + (1:K) • ((word A N [true,true,false,true,false]) x) + (2:K) • ((word A N [true,true,false,false,true,false]) x)=0:=by
    exact r9
  have r10:(2:K) • ((word A N [false,false,false,true,false,true,false]) x) + (2:K) • ((word A N [false,false,true,false,false,true,false]) x) + (2:K) • ((word A N [false,false,true,false,true,false]) x) + (1:K) • ((word A N [false,true,true,false,true,false]) x) + (1:K) • ((word A N [false,true,false,false,true,false]) x) + (2:K) • ((word A N [false,true,false,false,false,true,false]) x) + (1:K) • ((word A N [true,false,true,false,true,false]) x) + (1:K) • ((word A N [true,false,false,false,true,false]) x) + (2:K) • ((word A N [true,false,false,false,false,true,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,false]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(2:K) • ((word A N [false,false,true,false,true,false]) x) + (1:K) • ((word A N [false,true,true,false,true,false]) x) + (1:K) • ((word A N [false,true,false,false,true,false]) x) + (1:K) • ((word A N [true,false,true,false,true,false]) x) + (1:K) • ((word A N [true,false,false,false,true,false]) x)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,true,false,true,false] (by decide))),(show (word A N [false,false,true,false,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [false,false,true,false,false,true,false] (by decide))),(show (word A N [false,true,false,false,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,false,false,true,false] (by decide))),(show (word A N [true,false,false,false,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(2:K) • ((word A N [false,false,false,true,true,false]) x) + (2:K) • ((word A N [false,false,true,false,true,false]) x) + (2:K) • ((word A N [false,false,true,true,false]) x) + (1:K) • ((word A N [false,true,true,true,false]) x) + (1:K) • ((word A N [false,true,false,true,false]) x) + (2:K) • ((word A N [false,true,false,false,true,false]) x) + (1:K) • ((word A N [true,false,true,true,false]) x) + (1:K) • ((word A N [true,false,false,true,false]) x) + (2:K) • ((word A N [true,false,false,false,true,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(2:K) • ((word A N [false,false,false,true,true,false]) x) + (2:K) • ((word A N [false,false,true,false,true,false]) x) + (2:K) • ((word A N [false,false,true,true,false]) x) + (1:K) • ((word A N [false,true,true,true,false]) x) + (1:K) • ((word A N [false,true,false,true,false]) x) + (2:K) • ((word A N [false,true,false,false,true,false]) x) + (1:K) • ((word A N [true,false,true,true,false]) x) + (1:K) • ((word A N [true,false,false,true,false]) x) + (2:K) • ((word A N [true,false,false,false,true,false]) x)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [false,false,true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,false]) (T ((word A N []) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [false,false,true,true,true,true]) x)=0:=by
    exact r12
  have r13:(2:K) • ((word A N [false,false,true,true,false,false]) x) + (2:K) • ((word A N [false,true,false,true,false,false]) x) + (2:K) • ((word A N [false,true,true,false,false,false]) x) + (2:K) • ((word A N [false,true,true,false,false]) x) + (2:K) • ((word A N [true,false,false,true,false,false]) x) + (2:K) • ((word A N [true,false,true,false,false,false]) x) + (2:K) • ((word A N [true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,true,false,false]) x) + (1:K) • ((word A N [true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(2:K) • ((word A N [false,false,true,true,false,false]) x) + (2:K) • ((word A N [false,true,false,true,false,false]) x) + (2:K) • ((word A N [false,true,true,false,false,false]) x) + (2:K) • ((word A N [false,true,true,false,false]) x) + (2:K) • ((word A N [true,false,false,true,false,false]) x) + (2:K) • ((word A N [true,false,true,false,false,false]) x) + (2:K) • ((word A N [true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,true,false,false]) x) + (1:K) • ((word A N [true,true,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    exact r13
  have r14:(2:K) • ((word A N [false,false,true,true,false,true]) x) + (2:K) • ((word A N [false,true,false,true,false,true]) x) + (2:K) • ((word A N [false,true,true,false,false,true]) x) + (2:K) • ((word A N [false,true,true,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,true,false,true]) x) + (1:K) • ((word A N [true,true,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(2:K) • ((word A N [false,false,true,true,false,true]) x) + (2:K) • ((word A N [false,true,false,true,false,true]) x) + (2:K) • ((word A N [false,true,true,false,false,true]) x) + (2:K) • ((word A N [false,true,true,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,true,false,true]) x) + (1:K) • ((word A N [true,true,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [true,true,true,true,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [true,true,true,true,false]) x)=0:=by
    exact r15
  linear_combination (norm:=module) (11:K) • row0 + (11:K) • row1 + (1:K) • row2 + (-1:K) • row3 + (1:K) • row4 + (-1:K) • row5 + (1:K) • row6 + (1:K) • row7 + (3:K) • row8 + (1:K) • row9 + (-2:K) • row10 + (-2:K) • row11 + (-2:K) • row12 + (1:K) • row13 + (1:K) • row14 + (-1:K) • row15

theorem op_ANNAA_part0 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (1:K) • ((word A N [true,false,false,true,true]) x)=0 := by
  have r0:(1:K) • ((word A N [true,false,false,false,true]) x) + (1:K) • ((word A N [true,false,false,false,false]) x) + (2:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,false,false,false,true]) x) + (1:K) • ((word A N [true,false,false,false,false]) x) + (2:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,false,false,false,false]) x)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,false,false,true,true]) x) + (1:K) • ((word A N [true,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,false,false,true,true]) x) + (1:K) • ((word A N [true,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    exact r4
  linear_combination (norm:=module) (-1:K) • row0 + (2:K) • row1 + (1:K) • row2 + (1:K) • row3 + (-2:K) • row4

theorem op_AANNNA_part0 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (1:K) • ((word A N [true,true,false,false,false,true]) x)=0 := by
  have r0:(1:K) • ((word A N [true,true,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,true,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    exact r1
  linear_combination (norm:=module) (1:K) • row0 + (-1:K) • row1

theorem op_ANANNA_part0 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (2:K) • ((word A N [true,false,true,false,false,true]) x)=0 := by
  have r0:(1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [true,false,false,true,false,false]) x) + (1:K) • ((word A N [true,false,false,false,false,false]) x) + (2:K) • ((word A N [true,false,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,false]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,false,false,true,false,false]) x) + (1:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(1:K) • ((word A N [true,false,false,false,true,false]) x) + (1:K) • ((word A N [true,false,false,false,false,false]) x) + (2:K) • ((word A N [true,false,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [false]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,false,false,false,true,false]) x) + (1:K) • ((word A N [true,false,false,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [true,false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,false,false,false]) x) + (2:K) • ((word A N [true,false,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false,true]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,false,true,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(2:K) • ((word A N [true,false,true,false,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true,false]) x) + (2:K) • ((word A N [true,false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (1:K) • ((word A N [true,false,true,false,true,false]) x) + (2:K) • ((word A N [true,false,true,false,true,false,false]) x) + (1:K) • ((word A N [true,false,true,true,false,true]) x) + (1:K) • ((word A N [true,false,true,true,false,false]) x) + (2:K) • ((word A N [true,false,true,true,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false,true]) (T ((word A N []) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [true,false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (1:K) • ((word A N [true,false,true,false,true,false]) x) + (1:K) • ((word A N [true,false,true,true,false,true]) x) + (1:K) • ((word A N [true,false,true,true,false,false]) x)=0:=by
    simpa only [(show (word A N [true,false,true,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,true,false] (by decide))),(show (word A N [true,false,true,false,true,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,true,false,false] (by decide))),(show (word A N [true,false,true,true,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(1:K) • ((word A N [true,false,false,true,true,false]) x) + (1:K) • ((word A N [true,false,false,false,true,false]) x) + (2:K) • ((word A N [true,false,false,false,false,true,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,false]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [true,false,false,true,true,false]) x) + (1:K) • ((word A N [true,false,false,false,true,false]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r8
  have r9:(1:K) • ((word A N [true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(2:K) • ((word A N [true,false,false,false,true,false,false]) x) + (2:K) • ((word A N [true,false,false,true,false,false,false]) x) + (2:K) • ((word A N [true,false,false,true,false,false]) x) + (1:K) • ((word A N [true,false,true,true,false,false]) x) + (1:K) • ((word A N [true,false,true,false,false,false]) x) + (2:K) • ((word A N [true,false,true,false,false,false,false]) x) + (1:K) • ((word A N [true,true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,false,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,false]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(2:K) • ((word A N [true,false,false,true,false,false]) x) + (1:K) • ((word A N [true,false,true,true,false,false]) x) + (1:K) • ((word A N [true,false,true,false,false,false]) x) + (1:K) • ((word A N [true,true,false,true,false,false]) x) + (1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,true,false,false] (by decide))),(show (word A N [true,false,false,true,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,false,false,false] (by decide))),(show (word A N [true,false,true,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,false,false] (by decide))),(show (word A N [true,true,false,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(2:K) • ((word A N [true,false,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,true,true,false,true]) x) + (1:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(2:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,true,true,false,true]) x) + (1:K) • ((word A N [true,false,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r11
  have r12:(1:K) • ((word A N [true,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r12
  have r13:(1:K) • ((word A N [true,true,false,false,true,false]) x) + (1:K) • ((word A N [true,true,false,false,false,false]) x) + (2:K) • ((word A N [true,true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [false]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [true,true,false,false,true,false]) x) + (1:K) • ((word A N [true,true,false,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(2:K) • ((word A N [true,false,false,false,false,true,false]) x) + (2:K) • ((word A N [true,false,false,false,true,false,false]) x) + (2:K) • ((word A N [true,false,false,false,true,false]) x) + (1:K) • ((word A N [true,false,false,true,true,false]) x) + (1:K) • ((word A N [true,false,false,true,false,false]) x) + (2:K) • ((word A N [true,false,false,true,false,false,false]) x) + (1:K) • ((word A N [true,false,true,false,true,false]) x) + (1:K) • ((word A N [true,false,true,false,false,false]) x) + (2:K) • ((word A N [true,false,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [false]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(2:K) • ((word A N [true,false,false,false,true,false]) x) + (1:K) • ((word A N [true,false,false,true,true,false]) x) + (1:K) • ((word A N [true,false,false,true,false,false]) x) + (1:K) • ((word A N [true,false,true,false,true,false]) x) + (1:K) • ((word A N [true,false,true,false,false,false]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,true,false] (by decide))),(show (word A N [true,false,false,false,true,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,true,false,false] (by decide))),(show (word A N [true,false,false,true,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,false,false,false] (by decide))),(show (word A N [true,false,true,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(1:K) • ((word A N [true,false,false,false,true,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [true,false,false,false,true,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(2:K) • ((word A N [true,true,false,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true,false]) x) + (2:K) • ((word A N [true,true,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,false,true,false]) x) + (2:K) • ((word A N [true,true,false,false,true,false,false]) x) + (1:K) • ((word A N [true,true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,false,true,false,false]) x) + (2:K) • ((word A N [true,true,false,true,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(2:K) • ((word A N [true,true,false,false,false,true]) x) + (1:K) • ((word A N [true,true,false,false,true,true]) x) + (1:K) • ((word A N [true,true,false,false,true,false]) x) + (1:K) • ((word A N [true,true,false,true,false,true]) x) + (1:K) • ((word A N [true,true,false,true,false,false]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,true,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,true,false] (by decide))),(show (word A N [true,true,false,false,true,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,true,false,false] (by decide))),(show (word A N [true,true,false,true,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(2:K) • ((word A N [true,false,false,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,false,false,true,true]) x) + (1:K) • ((word A N [true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,false,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (1:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [true,false,false,false,true,true]) x) + (1:K) • ((word A N [true,false,false,true,true,true]) x) + (1:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,true,false,true,true]) x) + (1:K) • ((word A N [true,false,true,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,true,true] (by decide))),(show (word A N [true,false,false,false,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,true,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r17
  linear_combination (norm:=module) (2:K) • row0 + (-4:K) • row1 + (3:K) • row2 + (1:K) • row3 + (2:K) • row4 + (-4:K) • row5 + (3:K) • row6 + (1:K) • row7 + (1:K) • row8 + (1:K) • row9 + (-1:K) • row10 + (-1:K) • row11 + (-1:K) • row12 + (-1:K) • row13 + (-1:K) • row14 + (1:K) • row15 + (1:K) • row16 + (-1:K) • row17

theorem op_ANNANA_part0 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (1:K) • ((word A N [true,false,false,true,false,true]) x)=0 := by
  have r0:(1:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) x))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,false,false,false,false,true]) x)=0:=by
    exact r1
  linear_combination (norm:=module) (1:K) • row0 + (-1:K) • row1

theorem op_ANNNAA_part0 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0) (x:W):
    (1:K) • ((word A N [true,false,false,false,true,true]) x)=0 := by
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
  linear_combination (norm:=module) (1:K) • row0 + (-1:K) • row1

end RankFiveQ1RepeatD2Cert
