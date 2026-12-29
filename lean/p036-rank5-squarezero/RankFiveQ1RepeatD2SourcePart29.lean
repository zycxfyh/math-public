import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_AANNN_part3 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (4:K) • ((word A N [false,false,false,false,true,false]) w) + (4:K) • ((word A N [false,false,false,true,false]) w) + (-2:K) • ((word A N [false,false,true,true,false]) w) + (6:K) • ((word A N [false,false,false,false,false]) w) + (4:K) • ((word A N [false,false,false,false,false,false]) w) + (-4:K) • ((word A N [false,false,false,true,true,false]) w) + (-4:K) • ((word A N [false,false,true,false,true,false]) w) + (-2:K) • ((word A N [false,true,true,true,false]) w) + (-4:K) • ((word A N [false,true,false,false,true,false]) w) + (-2:K) • ((word A N [true,false,true,true,false]) w) + (-4:K) • ((word A N [true,false,false,false,true,false]) w) + (4:K) • ((word A N [false,false,true,false,true,true]) w) + (-4:K) • ((word A N [false,false,true,true,true]) w) + (-2:K) • ((word A N [false,true,false,true,true]) w) + (2:K) • ((word A N [false,true,false,false,true,true]) w) + (-2:K) • ((word A N [true,false,false,true,true]) w) + (-4:K) • ((word A N [true,false,false,false,true,true]) w) + (4:K) • ((word A N [false,false,true,true,true,true]) w) + (-8:K) • ((word A N [false,false,false,false,true,true]) w) + (6:K) • ((word A N [false,true,false,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,false]) w) + (6:K) • ((word A N [true,true,false,false,false,false]) w) + (2:K) • ((word A N [false,false,true,true,false,false]) w) + (2:K) • ((word A N [false,true,false,true,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false,false]) w) + (2:K) • ((word A N [true,false,false,true,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false,false]) w) + (1:K) • ((word A N [true,true,true,false,false]) w) + (2:K) • ((word A N [false,false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,false,true,false,true]) w) + (2:K) • ((word A N [false,true,true,false,false,true]) w) + (2:K) • ((word A N [false,true,true,false,true]) w) + (2:K) • ((word A N [true,false,false,true,false,true]) w) + (2:K) • ((word A N [true,false,true,false,false,true]) w) + (2:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,true,false,true]) w) + (4:K) • ((word A N [true,true,false,false,false,true]) w) + (-1:K) • ((word A N [true,true,true,true,false]) w) + (2:K) • ((word A N [false,true,false,true,true,true]) w) + (2:K) • ((word A N [false,true,true,false,true,true]) w) + (2:K) • ((word A N [true,false,false,true,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true,true]) w) + (1:K) • ((word A N [true,true,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true,true]) w) + (2:K) • ((word A N [true,true,false,false,true,true]) w)=0 := by
  have r0:(2:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,false,false,false,false]) w)=0:=by
    exact r2
  have r3:(2:K) • ((word A N [false,false,false,true,true,false]) w) + (2:K) • ((word A N [false,false,true,false,true,false]) w) + (2:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,true,true,true,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (2:K) • ((word A N [false,true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,true,true,false]) w) + (1:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false,false,true,true,false]) w) + (2:K) • ((word A N [false,false,true,false,true,false]) w) + (2:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,true,true,true,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (2:K) • ((word A N [false,true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,true,true,false]) w) + (1:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,false,true,false]) w)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r4
  have r5:(2:K) • ((word A N [false,false,false,true,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true,true]) w) + (2:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,true,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (2:K) • ((word A N [false,true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,true,true,true]) w) + (1:K) • ((word A N [true,false,false,true,true]) w) + (2:K) • ((word A N [true,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [false,false,false,true,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true,true]) w) + (2:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,true,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (2:K) • ((word A N [false,true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,true,true,true]) w) + (1:K) • ((word A N [true,false,false,true,true]) w) + (2:K) • ((word A N [true,false,false,false,true,true]) w)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [false,false,true,true,true,true]) w) + (1:K) • ((word A N [false,false,false,true,true,true]) w) + (2:K) • ((word A N [false,false,false,false,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,true,true,true,true]) w) + (1:K) • ((word A N [false,false,false,true,true,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(1:K) • ((word A N [false,false,true,false,true,true]) w) + (1:K) • ((word A N [false,false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [false,false,true,false,true,true]) w) + (1:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(1:K) • ((word A N [false,false,true,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,false]) (T ((word A N []) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [false,false,true,true,true,true]) w)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [false,true,false,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,true,false,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(1:K) • ((word A N [true,true,false,false,true]) w) + (1:K) • ((word A N [true,true,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [true,true,false,false,true]) w) + (1:K) • ((word A N [true,true,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    exact r10
  have r11:(2:K) • ((word A N [false,false,true,true,false,false]) w) + (2:K) • ((word A N [false,true,false,true,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false]) w) + (2:K) • ((word A N [true,false,false,true,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,true,false,false]) w) + (1:K) • ((word A N [true,true,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(2:K) • ((word A N [false,false,true,true,false,false]) w) + (2:K) • ((word A N [false,true,false,true,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false]) w) + (2:K) • ((word A N [true,false,false,true,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,true,false,false]) w) + (1:K) • ((word A N [true,true,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    exact r11
  have r12:(2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,true,true,false,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w) + (1:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,true,true,false,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w) + (1:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r12
  have r13:(2:K) • ((word A N [false,false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,false,true,false,true]) w) + (2:K) • ((word A N [false,true,true,false,false,true]) w) + (2:K) • ((word A N [false,true,true,false,true]) w) + (2:K) • ((word A N [true,false,false,true,false,true]) w) + (2:K) • ((word A N [true,false,true,false,false,true]) w) + (2:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,true,false,true]) w) + (1:K) • ((word A N [true,true,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(2:K) • ((word A N [false,false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,false,true,false,true]) w) + (2:K) • ((word A N [false,true,true,false,false,true]) w) + (2:K) • ((word A N [false,true,true,false,true]) w) + (2:K) • ((word A N [true,false,false,true,false,true]) w) + (2:K) • ((word A N [true,false,true,false,false,true]) w) + (2:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,true,false,true]) w) + (1:K) • ((word A N [true,true,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,false,true]) w)=0:=by
    exact r13
  have r14:(1:K) • ((word A N [true,true,false,false,false,true]) w) + (1:K) • ((word A N [true,true,false,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [true,true,false,false,false,true]) w) + (1:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(1:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    exact r15
  have r16:(1:K) • ((word A N [true,true,true,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [true,true,true,true,false]) w)=0:=by
    exact r16
  have r17:(2:K) • ((word A N [false,false,true,true,true,true]) w) + (2:K) • ((word A N [false,true,false,true,true,true]) w) + (2:K) • ((word A N [false,true,true,false,true,true]) w) + (2:K) • ((word A N [false,true,true,true,true]) w) + (2:K) • ((word A N [true,false,false,true,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true,true]) w) + (2:K) • ((word A N [true,false,true,true,true]) w) + (1:K) • ((word A N [true,true,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true,true]) w) + (2:K) • ((word A N [true,true,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [false,false,true,true,true,true]) w) + (2:K) • ((word A N [false,true,false,true,true,true]) w) + (2:K) • ((word A N [false,true,true,false,true,true]) w) + (2:K) • ((word A N [false,true,true,true,true]) w) + (2:K) • ((word A N [true,false,false,true,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true,true]) w) + (2:K) • ((word A N [true,false,true,true,true]) w) + (1:K) • ((word A N [true,true,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true,true]) w) + (2:K) • ((word A N [true,true,false,false,true,true]) w)=0:=by
    exact r17
  linear_combination (norm:=module) (2:K) • row0 + (2:K) • row1 + (4:K) • row2 + (-2:K) • row3 + (2:K) • row4 + (-2:K) • row5 + (4:K) • row6 + (8:K) • row7 + (-2:K) • row8 + (6:K) • row9 + (1:K) • row10 + (1:K) • row11 + (-2:K) • row12 + (1:K) • row13 + (2:K) • row14 + (-16:K) • row15 + (-1:K) • row16 + (1:K) • row17

theorem source_AANNN_part4 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-4:K) • ((word A N [false,false,true,true,true,true]) w) + (-2:K) • ((word A N [false,true,false,true,true,true]) w) + (-2:K) • ((word A N [true,false,true,true,true,true]) w) + (-2:K) • ((word A N [true,false,false,true,true,true]) w) + (-4:K) • ((word A N [false,false,true,false,true,true]) w) + (-2:K) • ((word A N [false,true,true,false,true,true]) w) + (-2:K) • ((word A N [false,true,false,false,true,true]) w) + (-2:K) • ((word A N [true,false,true,false,true,true]) w) + (-2:K) • ((word A N [true,false,false,false,true,true]) w) + (-4:K) • ((word A N [true,true,false,false,true,true]) w) + (-4:K) • ((word A N [true,true,false,false,false,true]) w) + (-2:K) • ((word A N [true,true,false,false,true,false]) w) + (-6:K) • ((word A N [true,true,false,false,false,false]) w) + (-1:K) • ((word A N [true,true,true,true,true]) w)=0 := by
  have r0:(2:K) • ((word A N [false,false,false,true,true,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true,true,true]) w) + (2:K) • ((word A N [false,false,true,true,true,true]) w) + (1:K) • ((word A N [false,true,true,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true,true,true]) w) + (2:K) • ((word A N [false,true,false,false,true,true,true]) w) + (1:K) • ((word A N [true,false,true,true,true,true]) w) + (1:K) • ((word A N [true,false,false,true,true,true]) w) + (2:K) • ((word A N [true,false,false,false,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [false,false,true,true,true,true]) w) + (1:K) • ((word A N [false,true,true,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true,true,true]) w) + (1:K) • ((word A N [true,false,true,true,true,true]) w) + (1:K) • ((word A N [true,false,false,true,true,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,true,true,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,true,true,true] (by decide))),(show (word A N [false,false,true,false,true,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,true,true,true] (by decide))),(show (word A N [false,true,false,false,true,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,true,true,true] (by decide))),(show (word A N [true,false,false,false,true,true,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(2:K) • ((word A N [false,false,false,true,false,true,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,true,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true,true]) w) + (1:K) • ((word A N [true,false,true,false,true,true]) w) + (1:K) • ((word A N [true,false,false,false,true,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [false,false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,true,false,true,true]) w) + (1:K) • ((word A N [true,false,false,false,true,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,false,true,true] (by decide))),(show (word A N [false,false,true,false,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,false,true,true] (by decide))),(show (word A N [false,true,false,false,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,true,true] (by decide))),(show (word A N [true,false,false,false,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [false,true,true,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,true,true,true,true,true]) w)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,true,false,false,true,true]) w) + (1:K) • ((word A N [true,true,false,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,true,false,false,true,true]) w) + (1:K) • ((word A N [true,true,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [true,true,false,false,true,false]) w) + (1:K) • ((word A N [true,true,false,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,true,false,false,true,false]) w) + (1:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(1:K) • ((word A N [true,true,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [true,true,true,true,true]) w)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    exact r6
  linear_combination (norm:=module) (-2:K) • row0 + (-2:K) • row1 + (2:K) • row2 + (-4:K) • row3 + (-2:K) • row4 + (-1:K) • row5 + (-4:K) • row6

theorem source_ANANN_part0 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-3:K) • ((word A N [true,false,false,true,false]) w) + (5:K) • ((word A N [true,false,false,false,false]) w) + (-6:K) • ((word A N [true,false,false,false,false,false]) w) + (24:K) • ((word A N [false,false,false,false,false,true]) w) + (-2:K) • ((word A N [false,false,false,false,true,true]) w) + (8:K) • ((word A N [false,false,false,true,false,true]) w) + (-2:K) • ((word A N [false,false,true,false,false,true]) w) + (3:K) • ((word A N [false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,false,false,true]) w) + (-4:K) • ((word A N [false,true,false,false,false,true]) w) + (3:K) • ((word A N [true,false,true,false,true]) w) + (6:K) • ((word A N [true,false,false,false,true]) w) + (-36:K) • ((word A N [true,false,false,false,false,true]) w) + (1:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (-1:K) • ((word A N [false,true,false,false,false,false]) w) + (3:K) • ((word A N [true,false,false,true,true]) w) + (-5:K) • ((word A N [false,false,true,false,false]) w) + (18:K) • ((word A N [false,false,false,false,false,false]) w) + (5:K) • ((word A N [false,false,false,true,false]) w) + (-2:K) • ((word A N [false,true,false,false,false]) w)=0 := by
  have r0:(1:K) • ((word A N [true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,false,false,false,false]) w)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,false,false,false,true]) w)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    exact r4
  have r5:(2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,true,true,false,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,true,true,false,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(1:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    exact r7
  have r8:(2:K) • ((word A N [false,false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [false,false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true,false]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(1:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    exact r13
  have r14:(1:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    exact r15
  have r16:(1:K) • ((word A N [false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    exact r16
  have r17:(1:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    exact r17
  linear_combination (norm:=module) (-3:K) • row0 + (8:K) • row1 + (50:K) • row2 + (8:K) • row3 + (-4:K) • row4 + (3:K) • row5 + (-10:K) • row6 + (-7:K) • row7 + (1:K) • row8 + (-12:K) • row9 + (15:K) • row10 + (-48:K) • row11 + (3:K) • row12 + (-5:K) • row13 + (18:K) • row14 + (5:K) • row15 + (-2:K) • row16 + (-1:K) • row17

end RankFiveQ1RepeatD2Cert
