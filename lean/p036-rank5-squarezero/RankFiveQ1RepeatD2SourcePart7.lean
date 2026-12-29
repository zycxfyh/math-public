import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_AAN_part6 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-110:K) • ((word A N [false,true,false,false,true]) w) + (53:K) • ((word A N [false,true,false,false,false]) w) + (198:K) • ((word A N [false,true,false,false,false,false]) w) + (32:K) • ((word A N [false,false,true,false,true]) w) + (-48:K) • ((word A N [false,false,false,false,true]) w) + (-81:K) • ((word A N [false,false,false,true,true]) w) + (-38:K) • ((word A N [false,false,false,false,true,false]) w) + (-38:K) • ((word A N [false,false,false,true,false,false]) w) + (-38:K) • ((word A N [false,false,false,true,false]) w) + (-19:K) • ((word A N [false,false,true,true,false]) w) + (-19:K) • ((word A N [false,false,true,false,false]) w) + (-38:K) • ((word A N [false,false,true,false,false,false]) w) + (-19:K) • ((word A N [false,true,false,true,false]) w) + (-73:K) • ((word A N [true,false,false,false,true]) w) + (53:K) • ((word A N [true,false,false,false,false]) w) + (106:K) • ((word A N [true,false,false,false,false,false]) w) + (-31:K) • ((word A N [true,false,false,true,false]) w) + (-12:K) • ((word A N [true,false,false,true]) w) + (14:K) • ((word A N [true,false,true,true]) w) + (-6:K) • ((word A N [true,false,true,false]) w) + (-12:K) • ((word A N [true,false,true,false,false]) w) + (4:K) • ((word A N [true,true,false,true]) w) + (-6:K) • ((word A N [true,true,false,false]) w) + (-12:K) • ((word A N [true,true,false,false,false]) w) + (-44:K) • ((word A N [true,true,false,false,false,false]) w) + (-29:K) • ((word A N [false,false,true,true,true]) w) + (-29:K) • ((word A N [false,true,false,true,true]) w) + (-113:K) • ((word A N [false,true,true,false,true]) w) + (20:K) • ((word A N [false,true,true,true]) w) + (20:K) • ((word A N [true,false,false,true,true]) w) + (-113:K) • ((word A N [true,false,true,false,true]) w) + (10:K) • ((word A N [true,true,true,true]) w) + (20:K) • ((word A N [true,true,false,false,true]) w) + (-394:K) • ((word A N [false,false,false,false,true,true]) w) + (336:K) • ((word A N [false,false,false,true,false,true]) w) + (-134:K) • ((word A N [false,false,true,false,false,true]) w) + (-272:K) • ((word A N [false,true,false,false,false,true]) w) + (-90:K) • ((word A N [true,false,false,false,false,true]) w)=0 := by
  have r0:(1:K) • ((word A N [false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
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
  have r4:(1:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    exact r4
  have r5:(2:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r6
  have r7:(2:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,true]) w) + (1:K) • ((word A N [true,false,true,true]) w) + (1:K) • ((word A N [true,false,true,false]) w) + (2:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,false,true]) w) + (1:K) • ((word A N [true,true,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,true]) w) + (1:K) • ((word A N [true,false,true,true]) w) + (1:K) • ((word A N [true,false,true,false]) w) + (2:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,false,true]) w) + (1:K) • ((word A N [true,true,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false]) w)=0:=by
    exact r7
  have r8:(1:K) • ((word A N [true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    exact r9
  have r10:(2:K) • ((word A N [false,false,true,true,true]) w) + (2:K) • ((word A N [false,true,false,true,true]) w) + (2:K) • ((word A N [false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,true,true]) w) + (2:K) • ((word A N [true,false,false,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true]) w) + (2:K) • ((word A N [true,false,true,true]) w) + (1:K) • ((word A N [true,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true]) w) + (2:K) • ((word A N [true,true,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(2:K) • ((word A N [false,false,true,true,true]) w) + (2:K) • ((word A N [false,true,false,true,true]) w) + (2:K) • ((word A N [false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,true,true]) w) + (2:K) • ((word A N [true,false,false,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true]) w) + (2:K) • ((word A N [true,false,true,true]) w) + (1:K) • ((word A N [true,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true]) w) + (2:K) • ((word A N [true,true,false,false,true]) w)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    exact r11
  have r12:(2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,true,true,false,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,true,true,false,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(1:K) • ((word A N [false,false,false,true,false,true]) w) + (1:K) • ((word A N [false,false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [false,false,false,true,false,true]) w) + (1:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(2:K) • ((word A N [false,false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(2:K) • ((word A N [false,false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w)=0:=by
    exact r15
  have r16:(1:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true,false]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(1:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    exact r17
  linear_combination (norm:=module) (72:K) • row0 + (347:K) • row1 + (-1658:K) • row2 + (-412:K) • row3 + (17:K) • row4 + (-19:K) • row5 + (72:K) • row6 + (-6:K) • row7 + (-19:K) • row8 + (-44:K) • row9 + (10:K) • row10 + (-296:K) • row11 + (-133:K) • row12 + (230:K) • row13 + (700:K) • row14 + (-49:K) • row15 + (92:K) • row16 + (176:K) • row17

theorem source_AAN_part7 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (22:K) • ((word A N [true,false,false,true,true]) w) + (93:K) • ((word A N [true,false,false,false,true]) w) + (174:K) • ((word A N [true,false,false,false,false,true]) w) + (64:K) • ((word A N [true,false,false,false,false,false]) w) + (16:K) • ((word A N [false,false,false,true]) w) + (-22:K) • ((word A N [false,false,false,false]) w) + (-44:K) • ((word A N [false,false,false,false,false]) w) + (24:K) • ((word A N [false,false,true,true]) w) + (48:K) • ((word A N [false,false,false,false,true]) w) + (272:K) • ((word A N [false,true,false,false,false,true]) w) + (153:K) • ((word A N [false,true,false,false,true,false]) w) + (142:K) • ((word A N [false,true,false,false,true]) w) + (71:K) • ((word A N [false,true,false,true,true]) w) + (71:K) • ((word A N [false,true,false,true,false]) w) + (-30:K) • ((word A N [false,true,false,true,false,false]) w) + (71:K) • ((word A N [false,true,true,false,true]) w) + (71:K) • ((word A N [false,true,true,false,false]) w) + (-30:K) • ((word A N [false,true,true,false,false,false]) w) + (-30:K) • ((word A N [false,false,true,true,false,false]) w) + (-202:K) • ((word A N [false,false,false,true,false,false]) w) + (-42:K) • ((word A N [false,true,true,false,false,true]) w) + (260:K) • ((word A N [false,false,true,false,false,true]) w) + (-63:K) • ((word A N [true,false,true,false,false,true]) w) + (-172:K) • ((word A N [false,false,true,false,false,false]) w) + (-161:K) • ((word A N [false,true,false,false,false,false]) w) + (107:K) • ((word A N [false,false,true,true,false]) w) + (135:K) • ((word A N [false,false,false,true,false]) w) + (214:K) • ((word A N [false,false,false,false,true,false]) w) + (113:K) • ((word A N [false,false,true,true,true]) w) + (113:K) • ((word A N [false,false,false,true,true]) w) + (226:K) • ((word A N [false,false,false,false,true,true]) w) + (-51:K) • ((word A N [true,false,false,true,false,false]) w) + (90:K) • ((word A N [true,false,false,false,true,false]) w) + (-51:K) • ((word A N [true,false,true,false,false,false]) w) + (71:K) • ((word A N [true,false,false,true,false]) w) + (71:K) • ((word A N [true,false,true,false,true]) w) + (71:K) • ((word A N [true,false,true,false,false]) w) + (14:K) • ((word A N [false,false,true,false]) w) + (28:K) • ((word A N [false,false,true,false,false]) w) + (14:K) • ((word A N [false,true,false,true]) w) + (14:K) • ((word A N [false,true,false,false]) w) + (28:K) • ((word A N [false,true,false,false,false]) w) + (14:K) • ((word A N [true,false,false,true]) w) + (14:K) • ((word A N [true,false,false,false]) w) + (28:K) • ((word A N [true,false,false,false,false]) w)=0 := by
  have r0:(1:K) • ((word A N [true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [false,false,false,true]) w) + (1:K) • ((word A N [false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,false,false,true]) w) + (1:K) • ((word A N [false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false]) w)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [false,false,true,true]) w) + (1:K) • ((word A N [false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,false,true,true]) w) + (1:K) • ((word A N [false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,true]) w)=0:=by
    exact r3
  have r4:(2:K) • ((word A N [false,true,false,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,true,false]) w) + (2:K) • ((word A N [false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (2:K) • ((word A N [false,true,false,true,false,false]) w) + (1:K) • ((word A N [false,true,true,false,true]) w) + (1:K) • ((word A N [false,true,true,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [false,true,false,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,true,false]) w) + (2:K) • ((word A N [false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (2:K) • ((word A N [false,true,false,true,false,false]) w) + (1:K) • ((word A N [false,true,true,false,true]) w) + (1:K) • ((word A N [false,true,true,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false,false]) w)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [false,false,true,true,false,false]) w) + (1:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,false,false,true,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,true,true,false,false]) w) + (1:K) • ((word A N [false,false,false,true,false,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,true,false,false] (by decide))),smul_zero,zero_add,add_zero] using r5
  have r6:(1:K) • ((word A N [false,true,true,false,false,true]) w) + (1:K) • ((word A N [false,true,true,false,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true,true]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,true,true,false,false,true]) w) + (1:K) • ((word A N [false,true,true,false,false,false]) w)=0:=by
    simpa only [(show (word A N [false,true,true,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(2:K) • ((word A N [false,false,false,true,false,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,false,true]) w) + (1:K) • ((word A N [true,false,true,false,false,true]) w) + (1:K) • ((word A N [true,false,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,true,false,false,true]) w) + (1:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,false,false,true] (by decide))),(show (word A N [false,false,true,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,false,false,true] (by decide))),(show (word A N [false,true,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,false,true] (by decide))),(show (word A N [true,false,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(2:K) • ((word A N [false,false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,false,true,false,false,false]) w) + (2:K) • ((word A N [false,false,false,true,false,false]) w) + (1:K) • ((word A N [false,false,true,true,false,false]) w) + (1:K) • ((word A N [false,false,true,false,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false,false]) w) + (1:K) • ((word A N [false,true,false,true,false,false]) w) + (1:K) • ((word A N [false,true,false,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [false,false,false,true,false,false]) w) + (1:K) • ((word A N [false,false,true,true,false,false]) w) + (1:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,true,false,true,false,false]) w) + (1:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,true,false,false] (by decide))),(show (word A N [false,false,false,true,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,false,false,false] (by decide))),(show (word A N [false,false,true,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,false,false,false] (by decide))),(show (word A N [false,true,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r8
  have r9:(1:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,false,true,false]) w)=0:=by
    exact r9
  have r10:(1:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [false,true,false,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,true,false,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r11
  have r12:(1:K) • ((word A N [true,false,false,true,false,false]) w) + (1:K) • ((word A N [true,false,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,false,false,true,false,false]) w) + (1:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r12
  have r13:(1:K) • ((word A N [true,false,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [true,false,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(1:K) • ((word A N [true,false,true,false,false,true]) w) + (1:K) • ((word A N [true,false,true,false,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false,true]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [true,false,true,false,false,true]) w) + (1:K) • ((word A N [true,false,true,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,false,true,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(2:K) • ((word A N [true,false,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,true,false,false]) w) + (1:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,false,true,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(2:K) • ((word A N [true,false,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,true,false,false]) w) + (1:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,false,true,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false,false]) w)=0:=by
    exact r15
  have r16:(2:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true]) w) + (1:K) • ((word A N [false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,true,false,true]) w) + (1:K) • ((word A N [false,true,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(2:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true]) w) + (1:K) • ((word A N [false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,true,false,true]) w) + (1:K) • ((word A N [false,true,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false]) w)=0:=by
    exact r16
  have r17:(1:K) • ((word A N [true,false,false,true]) w) + (1:K) • ((word A N [true,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [true,false,false,true]) w) + (1:K) • ((word A N [true,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false]) w)=0:=by
    exact r17
  linear_combination (norm:=module) (-49:K) • row0 + (309:K) • row1 + (-22:K) • row2 + (10:K) • row3 + (71:K) • row4 + (142:K) • row5 + (-172:K) • row6 + (130:K) • row7 + (-172:K) • row8 + (107:K) • row9 + (113:K) • row10 + (11:K) • row11 + (-193:K) • row12 + (-52:K) • row13 + (-193:K) • row14 + (71:K) • row15 + (14:K) • row16 + (14:K) • row17

end RankFiveQ1RepeatD2Cert
