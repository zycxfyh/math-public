import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_AAN_part0 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (32:K) • ((word A N [false,false,false,true]) v) + (16:K) • ((word A N [false,false,false]) w) + (24:K) • ((word A N [false,false,false,false]) w) + (24:K) • ((word A N [false,false,true]) v) + (32:K) • ((word A N [false,false,true,false]) v) + (16:K) • ((word A N [false,false,true]) w) + (16:K) • ((word A N [false,true,false]) v) + (32:K) • ((word A N [false,true,false,false]) v) + (8:K) • ((word A N [false,true,false]) w) + (16:K) • ((word A N [false,true,true]) v) + (8:K) • ((word A N [true,false,true]) v) + (8:K) • ((word A N [true,false,false]) v) + (16:K) • ((word A N [true,false,false,false]) v) + (30:K) • ((word A N [false,false,false,true,true]) v) + (-630:K) • ((word A N [false,false,true,false,true]) v) + (62:K) • ((word A N [false,false,true,true,false]) v) + (64:K) • ((word A N [false,false,true,true]) v) + (-80:K) • ((word A N [false,true,false,false,true]) v) + (62:K) • ((word A N [false,true,false,true,false]) v) + (44:K) • ((word A N [false,true,false,true]) v) + (32:K) • ((word A N [false,true,true,true]) v) + (12:K) • ((word A N [false,true,true,false]) v) + (194:K) • ((word A N [false,true,true,false,false]) v) + (278:K) • ((word A N [false,false,false,true,false]) v) + (-112:K) • ((word A N [false,false,false,false,false]) v) + (1184:K) • ((word A N [false,false,false,false,true,false]) v) + (20:K) • ((word A N [true,false,true,true]) v) + (20:K) • ((word A N [true,false,false,true]) v) + (40:K) • ((word A N [true,false,false,false,true]) v) + (-404:K) • ((word A N [false,false,false,true,false,false]) v) + (-344:K) • ((word A N [false,false,true,false,false,false]) v) + (64:K) • ((word A N [false,false,true,false,false]) v) + (64:K) • ((word A N [false,true,false,false,false]) v) + (128:K) • ((word A N [false,true,false,false,false,false]) v) + (170:K) • ((word A N [true,false,true,false,false]) v) + (170:K) • ((word A N [true,false,false,false,false]) v) + (340:K) • ((word A N [true,false,false,false,false,false]) v) + (96:K) • ((word A N [false,false,false,false,true]) v) + (1860:K) • ((word A N [false,false,false,false,false,true]) v)=0 := by
  have r0:(4:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w) + (2:K) • ((word A N [false,false,true]) v) + (4:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true]) w) + (2:K) • ((word A N [false,true,false]) v) + (4:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false]) w) + (2:K) • ((word A N [false,true,true]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 2)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row0:(4:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w) + (2:K) • ((word A N [false,false,true]) v) + (4:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true]) w) + (2:K) • ((word A N [false,true,false]) v) + (4:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false]) w) + (2:K) • ((word A N [false,true,true]) v)=0:=by
    exact r0
  have r1:(2:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true]) v) + (1:K) • ((word A N [false,true,true]) v) + (1:K) • ((word A N [false,true,false]) v) + (2:K) • ((word A N [false,true,false,false]) v) + (1:K) • ((word A N [true,false,true]) v) + (1:K) • ((word A N [true,false,false]) v) + (2:K) • ((word A N [true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true]) v) + (1:K) • ((word A N [false,true,true]) v) + (1:K) • ((word A N [false,true,false]) v) + (2:K) • ((word A N [false,true,false,false]) v) + (1:K) • ((word A N [true,false,true]) v) + (1:K) • ((word A N [true,false,false]) v) + (2:K) • ((word A N [true,false,false,false]) v)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [false,false,true]) w) + (1:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,false,true]) w) + (1:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w)=0:=by
    exact r2
  have r3:(2:K) • ((word A N [false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,true,false]) v) + (2:K) • ((word A N [false,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [false,true,true,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,true,false]) v) + (2:K) • ((word A N [false,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [false,true,true,false,false]) v)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [false,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,false,false,true,false]) v)=0:=by
    exact r6
  have r7:(2:K) • ((word A N [false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true]) v)=0:=by
    exact r7
  have r8:(2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(1:K) • ((word A N [false,false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [false,false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r13
  have r14:(1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    exact r15
  have r16:(1:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r16
  have r17:(2:K) • ((word A N [false,false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,true,true,false]) v) + (1:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [false,false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,true,true,false]) v) + (1:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    exact r17
  linear_combination (norm:=module) (4:K) • row0 + (8:K) • row1 + (8:K) • row2 + (12:K) • row3 + (202:K) • row4 + (1804:K) • row5 + (1108:K) • row6 + (20:K) • row7 + (170:K) • row8 + (-760:K) • row9 + (-820:K) • row10 + (-314:K) • row11 + (-144:K) • row12 + (-694:K) • row13 + (3316:K) • row14 + (824:K) • row15 + (-34:K) • row16 + (38:K) • row17

theorem source_AAN_part1 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (244:K) • ((word A N [true,false,false,false,true]) v) + (-106:K) • ((word A N [true,false,false,false,false]) v) + (-830:K) • ((word A N [true,false,false,false,false,false]) v) + (62:K) • ((word A N [true,false,false,true,false]) v) + (24:K) • ((word A N [true,false,false,true]) v) + (-28:K) • ((word A N [true,false,true,true]) v) + (12:K) • ((word A N [true,false,true,false]) v) + (24:K) • ((word A N [true,false,true,false,false]) v) + (-8:K) • ((word A N [true,true,false,true]) v) + (12:K) • ((word A N [true,true,false,false]) v) + (24:K) • ((word A N [true,true,false,false,false]) v) + (88:K) • ((word A N [true,true,false,false,false,false]) v) + (58:K) • ((word A N [false,false,true,true,true]) v) + (-84:K) • ((word A N [false,true,false,true,true]) v) + (84:K) • ((word A N [false,true,true,false,true]) v) + (-40:K) • ((word A N [false,true,true,true]) v) + (58:K) • ((word A N [true,false,false,true,true]) v) + (226:K) • ((word A N [true,false,true,false,true]) v) + (-20:K) • ((word A N [true,true,true,true]) v) + (-40:K) • ((word A N [true,true,false,false,true]) v) + (788:K) • ((word A N [false,false,false,false,true,true]) v) + (-672:K) • ((word A N [false,false,false,true,false,true]) v) + (268:K) • ((word A N [false,false,true,false,false,true]) v) + (630:K) • ((word A N [false,false,true,false,true]) v) + (80:K) • ((word A N [false,true,false,false,true]) v) + (260:K) • ((word A N [false,true,false,false,false,true]) v) + (376:K) • ((word A N [true,false,false,false,false,true]) v) + (-1860:K) • ((word A N [false,false,false,false,false,true]) v) + (196:K) • ((word A N [false,false,false,true,true]) v) + (-184:K) • ((word A N [false,true,false,false,false,false]) v) + (24:K) • ((word A N [false,false,false,true]) v) + (44:K) • ((word A N [false,false,false,false]) v) + (88:K) • ((word A N [false,false,false,false,false]) v) + (-20:K) • ((word A N [false,false,true,true]) v) + (-40:K) • ((word A N [false,false,false,false,true]) v) + (-284:K) • ((word A N [false,true,false,false,true,false]) v) + (-142:K) • ((word A N [false,true,false,true,false]) v) + (-284:K) • ((word A N [false,true,false,true,false,false]) v) + (-142:K) • ((word A N [false,true,true,false,false]) v) + (-284:K) • ((word A N [false,true,true,false,false,false]) v) + (-284:K) • ((word A N [false,false,true,true,false,false]) v) + (-284:K) • ((word A N [false,false,false,true,false,false]) v)=0 := by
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
  have r2:(1:K) • ((word A N [true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r3
  have r4:(2:K) • ((word A N [false,false,true,true,true]) v) + (2:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,true,false,true]) v) + (2:K) • ((word A N [false,true,true,true]) v) + (2:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,true,true,true]) v) + (1:K) • ((word A N [true,true,false,true]) v) + (2:K) • ((word A N [true,true,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [false,false,true,true,true]) v) + (2:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,true,false,true]) v) + (2:K) • ((word A N [false,true,true,true]) v) + (2:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,true,true,true]) v) + (1:K) • ((word A N [true,true,false,true]) v) + (2:K) • ((word A N [true,true,false,false,true]) v)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    exact r5
  have r6:(2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r6
  have r7:(1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(1:K) • ((word A N [false,false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [false,false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r8
  have r9:(2:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(2:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    exact r9
  have r10:(1:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true,false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r13
  have r14:(1:K) • ((word A N [false,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [false,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    exact r15
  have r16:(2:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (2:K) • ((word A N [false,true,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(2:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (2:K) • ((word A N [false,true,true,false,false,false]) v)=0:=by
    exact r16
  have r17:(1:K) • ((word A N [false,false,true,true,false,false]) v) + (1:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,false,false,true,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [false,false,true,true,false,false]) v) + (1:K) • ((word A N [false,false,false,true,false,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true,false,false] (by decide))),smul_zero,zero_add,add_zero] using r17
  linear_combination (norm:=module) (-144:K) • row0 + (12:K) • row1 + (38:K) • row2 + (88:K) • row3 + (-20:K) • row4 + (592:K) • row5 + (266:K) • row6 + (-460:K) • row7 + (-1400:K) • row8 + (98:K) • row9 + (-184:K) • row10 + (-352:K) • row11 + (98:K) • row12 + (-618:K) • row13 + (44:K) • row14 + (-20:K) • row15 + (-142:K) • row16 + (-284:K) • row17

end RankFiveQ1RepeatD2Cert
