import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_ANA_part2 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (528:K) • ((word A N [true,false,false,false,false,true]) v) + (304:K) • ((word A N [true,false,false,false,true,false]) v) + (304:K) • ((word A N [true,false,false,false,true]) v) + (120:K) • ((word A N [true,false,false,true,true]) v) + (152:K) • ((word A N [true,false,false,true,false]) v) + (304:K) • ((word A N [true,false,false,true,false,false]) v) + (136:K) • ((word A N [true,false,true,false,true]) v) + (152:K) • ((word A N [true,false,true,false,false]) v) + (-44:K) • ((word A N [true,false,true,false,false,false]) v) + (-156:K) • ((word A N [true,false,true,false,false,true]) v) + (-32:K) • ((word A N [true,false,false,false,true,true]) v) + (-32:K) • ((word A N [true,false,false,true,false,true]) v) + (-16:K) • ((word A N [true,false,true,true,true]) v) + (-16:K) • ((word A N [true,true,false,true,true]) v) + (12:K) • ((word A N [true,true,false,false,true]) v) + (-32:K) • ((word A N [true,true,false,false,false,true]) v) + (28:K) • ((word A N [true,false,false,false,false]) v) + (-16:K) • ((word A N [false,true,true,true,true]) v) + (28:K) • ((word A N [true,true,false,false,false]) v) + (56:K) • ((word A N [true,true,false,false,false,false]) v) + (-68:K) • ((word A N [true,true,true,true,true]) v) + (64:K) • ((word A N [false,false,false,false,false]) v) + (252:K) • ((word A N [false,false,true,false,false]) v) + (-664:K) • ((word A N [false,false,false,false,false,false]) v) + (-244:K) • ((word A N [false,false,false,true,false]) v) + (104:K) • ((word A N [false,true,false,false,true]) v) + (104:K) • ((word A N [false,true,false,false,false]) v) + (208:K) • ((word A N [false,true,false,false,false,false]) v) + (664:K) • ((word A N [false,false,true,false,true]) v) + (36:K) • ((word A N [false,false,false,false,true]) v) + (1328:K) • ((word A N [false,false,false,false,false,true]) v) + (612:K) • ((word A N [true,false,false,false,false,false]) v) + (712:K) • ((word A N [false,false,false,true,false,false]) v) + (-104:K) • ((word A N [false,true,true,false,false,true]) v) + (-328:K) • ((word A N [false,true,true,false,false,false]) v) + (448:K) • ((word A N [false,false,true,false,false,true]) v) + (224:K) • ((word A N [false,true,false,false,false,true]) v)=0 := by
  have r0:(2:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false]) v)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(2:K) • ((word A N [true,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(2:K) • ((word A N [true,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [false,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,true,true,true,true]) v)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [true,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,true,true,true,true]) v)=0:=by
    exact r6
  have r7:(1:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [false,false,false,false,false]) v)=0:=by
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
  have r10:(1:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    exact r13
  have r14:(1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [false,false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [false,false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(1:K) • ((word A N [false,true,true,false,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false,false]) v) + (2:K) • ((word A N [false,true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,true,true,false,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,true,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(2:K) • ((word A N [false,false,false,true,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false,false,true] (by decide))),(show (word A N [false,false,true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false,false,true] (by decide))),(show (word A N [false,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,true] (by decide))),(show (word A N [true,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r17
  linear_combination (norm:=module) (152:K) • row0 + (-348:K) • row1 + (-16:K) • row2 + (28:K) • row3 + (-16:K) • row4 + (28:K) • row5 + (-68:K) • row6 + (56:K) • row7 + (252:K) • row8 + (-1392:K) • row9 + (-244:K) • row10 + (104:K) • row11 + (664:K) • row12 + (-628:K) • row13 + (612:K) • row14 + (712:K) • row15 + (-328:K) • row16 + (224:K) • row17

theorem source_ANA_part3 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-992:K) • ((word A N [false,false,false,true,false,false]) v) + (-328:K) • ((word A N [false,false,true,true,false,false]) v) + (-328:K) • ((word A N [false,true,false,true,false,false]) v) + (-620:K) • ((word A N [false,true,false,false,false,false]) v) + (664:K) • ((word A N [false,false,false,false,false,false]) v) + (-252:K) • ((word A N [false,false,true,false,false]) v) + (-176:K) • ((word A N [false,true,true,false,false]) v) + (-104:K) • ((word A N [false,true,false,false,false]) v) + (-180:K) • ((word A N [true,false,true,false,false]) v) + (-84:K) • ((word A N [true,false,false,false,false]) v) + (-400:K) • ((word A N [true,false,false,false,false,false]) v) + (-1248:K) • ((word A N [false,false,false,false,true,false]) v) + (24:K) • ((word A N [false,false,false,true,false]) v) + (-48:K) • ((word A N [false,false,true,true,false]) v) + (-48:K) • ((word A N [false,true,false,true,false]) v) + (-112:K) • ((word A N [true,false,false,false,true,false]) v) + (32:K) • ((word A N [true,false,false,false]) v) + (-4:K) • ((word A N [true,false,false,false]) w) + (14:K) • ((word A N [true,false,false,true]) v) + (-14:K) • ((word A N [true,false,true,false]) v) + (4:K) • ((word A N [true,false,false,true,true]) v) + (-276:K) • ((word A N [true,false,true,false,true]) v) + (4:K) • ((word A N [true,false,true,true]) v) + (4:K) • ((word A N [true,true,false,false,true]) v) + (4:K) • ((word A N [true,true,false,true]) v) + (2:K) • ((word A N [true,true,true,true]) v) + (-12:K) • ((word A N [true,true,true,false]) v) + (4:K) • ((word A N [true,true,true,false,false]) v) + (-8:K) • ((word A N [true,false,false,true,false,false]) v) + (-36:K) • ((word A N [true,false,false,true,false]) v) + (-8:K) • ((word A N [true,false,true,false,false,false]) v) + (-32:K) • ((word A N [true,true,false,false,false]) v) + (-8:K) • ((word A N [true,true,false,false,false,false]) v) + (14:K) • ((word A N [false,false,false,true]) v) + (-48:K) • ((word A N [false,false,false,false]) v) + (-64:K) • ((word A N [false,false,false,false,false]) v) + (32:K) • ((word A N [false,false,true,false]) v) + (-10:K) • ((word A N [false,true,true,false]) v) + (32:K) • ((word A N [false,true,false,false]) v) + (-14:K) • ((word A N [true,true,false,false]) v) + (28:K) • ((word A N [false,false,false,false,true]) v) + (14:K) • ((word A N [false,false,true,true]) v) + (14:K) • ((word A N [false,true,false,true]) v) + (44:K) • ((word A N [false,true,false,false,true,false]) v) + (-560:K) • ((word A N [false,false,false,true,false,true]) v) + (-560:K) • ((word A N [false,false,true,false,false,true]) v) + (-560:K) • ((word A N [false,false,true,false,true]) v) + (-280:K) • ((word A N [false,true,true,false,true]) v) + (-280:K) • ((word A N [false,true,false,false,true]) v) + (-560:K) • ((word A N [false,true,false,false,false,true]) v) + (-280:K) • ((word A N [true,false,false,false,true]) v) + (-560:K) • ((word A N [true,false,false,false,false,true]) v)=0 := by
  have r0:(2:K) • ((word A N [false,false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,false,true,false,false,false]) v) + (2:K) • ((word A N [false,false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,true,true,false,false]) v) + (1:K) • ((word A N [false,false,true,false,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false,false]) v) + (1:K) • ((word A N [false,true,false,true,false,false]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [false,false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,true,true,false,false]) v) + (1:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,true,false,true,false,false]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true,false,false] (by decide))),(show (word A N [false,false,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false,false,false] (by decide))),(show (word A N [false,false,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false,false,false] (by decide))),(show (word A N [false,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r2
  have r3:(2:K) • ((word A N [false,false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,true,true,false]) v) + (1:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,true,true,false]) v) + (1:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(2:K) • ((word A N [true,false,false,false]) v) + (4:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false]) w) + (2:K) • ((word A N [true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [true,false]) z) (hy 1)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [true,false,false,false]) v) + (4:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false]) w) + (2:K) • ((word A N [true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false]) v)=0:=by
    exact r5
  have r6:(2:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,true,false]) v) + (2:K) • ((word A N [true,false,true,true]) v) + (2:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,false,true]) v) + (1:K) • ((word A N [true,true,true,true]) v) + (1:K) • ((word A N [true,true,true,false]) v) + (2:K) • ((word A N [true,true,true,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(2:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,true,false]) v) + (2:K) • ((word A N [true,false,true,true]) v) + (2:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,false,true]) v) + (1:K) • ((word A N [true,true,true,true]) v) + (1:K) • ((word A N [true,true,true,false]) v) + (2:K) • ((word A N [true,true,true,false,false]) v)=0:=by
    exact r6
  have r7:(2:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,true,false]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,true,false]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false]) v) + (1:K) • ((word A N [true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r7
  have r8:(1:K) • ((word A N [false,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [false,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,false,false,false]) v)=0:=by
    exact r9
  have r10:(2:K) • ((word A N [false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false]) v) + (1:K) • ((word A N [false,true,true,false]) v) + (1:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(2:K) • ((word A N [false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false]) v) + (1:K) • ((word A N [false,true,true,false]) v) + (1:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [false,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false]) v)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [true,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false]) v)=0:=by
    exact r12
  have r13:(2:K) • ((word A N [false,false,true,true,false]) v) + (2:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,true,false,false]) v) + (2:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false]) v) + (1:K) • ((word A N [true,true,true,false]) v) + (1:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(2:K) • ((word A N [false,false,true,true,false]) v) + (2:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,true,false,false]) v) + (2:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false]) v) + (2:K) • ((word A N [true,false,true,false]) v) + (1:K) • ((word A N [true,true,true,false]) v) + (1:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false]) v)=0:=by
    exact r13
  have r14:(1:K) • ((word A N [false,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [false,false,false,false,true,false]) v)=0:=by
    exact r14
  have r15:(2:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,false,true]) v) + (1:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,true,false,true]) v) + (1:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(2:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,false,true]) v) + (1:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,true,false,true]) v) + (1:K) • ((word A N [false,true,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false]) v)=0:=by
    exact r15
  have r16:(1:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r17
  linear_combination (norm:=module) (-328:K) • row0 + (664:K) • row1 + (-148:K) • row2 + (-20:K) • row3 + (-104:K) • row4 + (-2:K) • row5 + (2:K) • row6 + (-4:K) • row7 + (-14:K) • row8 + (-16:K) • row9 + (18:K) • row10 + (-18:K) • row11 + (18:K) • row12 + (-14:K) • row13 + (-1208:K) • row14 + (14:K) • row15 + (44:K) • row16 + (-280:K) • row17

end RankFiveQ1RepeatD2Cert
