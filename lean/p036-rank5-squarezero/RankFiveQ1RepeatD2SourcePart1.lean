import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_AA_part0 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (4:K) • ((word A N [false,false,true]) w) + (8:K) • ((word A N [false,true,true]) v) + (4:K) • ((word A N [false,true]) w) + (4:K) • ((word A N [false,true,false]) w) + (8:K) • ((word A N [true,false,true]) v) + (4:K) • ((word A N [true,false]) w) + (4:K) • ((word A N [true,false,false]) w) + (4:K) • ((word A N [true,true]) v) + (8:K) • ((word A N [true,true,false]) v) + (4:K) • ((word A N [true,true]) w) + (4:K) • ((word A N [false,false,false,false]) w) + (-4:K) • ((word A N [false,false,false]) v) + (16:K) • ((word A N [false,false,false,false]) v) + (8:K) • ((word A N [false,false,false]) w) + (8:K) • ((word A N [false,false,true]) v) + (8:K) • ((word A N [false,true,false]) v) + (-4:K) • ((word A N [false,false,true,true,false]) v) + (-4:K) • ((word A N [false,true,false,true,false]) v) + (-2:K) • ((word A N [false,true,false,true]) v) + (-2:K) • ((word A N [false,true,true,false]) v) + (13:K) • ((word A N [false,true,true,false,false]) v) + (65:K) • ((word A N [false,false,false,true,false]) v) + (40:K) • ((word A N [false,false,false,false,false]) v) + (290:K) • ((word A N [false,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,true,true]) v) + (2:K) • ((word A N [true,false,false,true]) v) + (4:K) • ((word A N [true,false,false,false,true]) v) + (-48:K) • ((word A N [false,false,false,true,false,false]) v) + (-42:K) • ((word A N [false,false,true,false,false,false]) v) + (9:K) • ((word A N [false,false,true,false,false]) v) + (9:K) • ((word A N [false,true,false,false,false]) v) + (18:K) • ((word A N [false,true,false,false,false,false]) v) + (17:K) • ((word A N [true,false,true,false,false]) v) + (17:K) • ((word A N [true,false,false,false,false]) v) + (34:K) • ((word A N [true,false,false,false,false,false]) v) + (-8:K) • ((word A N [false,true,false,false,true]) v) + (-127:K) • ((word A N [false,false,true,false,true]) v) + (-16:K) • ((word A N [false,false,false,false,true]) v) + (570:K) • ((word A N [false,false,false,false,false,true]) v) + (67:K) • ((word A N [false,false,false,true,true]) v)=0 := by
  have r0:(2:K) • ((word A N [false,false,true]) w) + (4:K) • ((word A N [false,true,true]) v) + (2:K) • ((word A N [false,true]) w) + (2:K) • ((word A N [false,true,false]) w) + (4:K) • ((word A N [true,false,true]) v) + (2:K) • ((word A N [true,false]) w) + (2:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,true]) v) + (4:K) • ((word A N [true,true,false]) v) + (2:K) • ((word A N [true,true]) w)=0:=by
    have h:=congrArg (fun z:W=>(word A N []) z) (hy 3)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [false,false,true]) w) + (4:K) • ((word A N [false,true,true]) v) + (2:K) • ((word A N [false,true]) w) + (2:K) • ((word A N [false,true,false]) w) + (4:K) • ((word A N [true,false,true]) v) + (2:K) • ((word A N [true,false]) w) + (2:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,true]) v) + (4:K) • ((word A N [true,true,false]) v) + (2:K) • ((word A N [true,true]) w)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,false,false]) w)=0:=by
    exact r1
  have r2:(2:K) • ((word A N [false,false,false]) v) + (4:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,true]) v) + (2:K) • ((word A N [false,true,false]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 1)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row2:(2:K) • ((word A N [false,false,false]) v) + (4:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,true]) v) + (2:K) • ((word A N [false,true,false]) v)=0:=by
    exact r2
  have r3:(2:K) • ((word A N [false,false,false]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 0)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false,false]) v)=0:=by
    exact r3
  have r4:(2:K) • ((word A N [false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,true,false]) v) + (2:K) • ((word A N [false,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [false,true,true,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,true,false]) v) + (2:K) • ((word A N [false,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,false]) v) + (2:K) • ((word A N [false,true,true,false,false]) v)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    exact r6
  have r7:(1:K) • ((word A N [false,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [false,false,false,false,true,false]) v)=0:=by
    exact r7
  have r8:(2:K) • ((word A N [false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,true]) v) + (1:K) • ((word A N [false,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true]) v) + (2:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true]) v)=0:=by
    exact r8
  have r9:(2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,true,true,false,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r9
  have r10:(1:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [false,false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r11
  have r12:(1:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [false,false,true,false,false]) v) + (1:K) • ((word A N [false,false,false,false,false]) v) + (2:K) • ((word A N [false,false,false,false,false,false]) v)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    exact r13
  have r14:(1:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r15
  have r16:(1:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,false,false,false,true]) v)=0:=by
    exact r16
  have r17:(1:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r17
  linear_combination (norm:=module) (2:K) • row0 + (4:K) • row1 + (4:K) • row2 + (-6:K) • row3 + (-2:K) • row4 + (65:K) • row5 + (78:K) • row6 + (290:K) • row7 + (2:K) • row8 + (17:K) • row9 + (-76:K) • row10 + (-82:K) • row11 + (-25:K) • row12 + (-8:K) • row13 + (-127:K) • row14 + (690:K) • row15 + (44:K) • row16 + (67:K) • row17

theorem source_AA_part1 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-18:K) • ((word A N [false,false,false,false,true,false]) v) + (-72:K) • ((word A N [false,false,false,true,false,false]) v) + (-18:K) • ((word A N [false,false,false,true,false]) v) + (-9:K) • ((word A N [false,false,true,true,false]) v) + (-9:K) • ((word A N [false,false,true,false,false]) v) + (-18:K) • ((word A N [false,false,true,false,false,false]) v) + (-36:K) • ((word A N [false,true,false,true,false]) v) + (-9:K) • ((word A N [false,true,false,false,false]) v) + (-62:K) • ((word A N [false,true,false,false,false,false]) v) + (50:K) • ((word A N [true,false,false,false,true]) v) + (-17:K) • ((word A N [true,false,false,false,false]) v) + (-147:K) • ((word A N [true,false,false,false,false,false]) v) + (-13:K) • ((word A N [true,false,false,true,false]) v) + (-4:K) • ((word A N [true,false,false,true]) v) + (-6:K) • ((word A N [true,false,true,true]) v) + (-2:K) • ((word A N [true,false,true,false]) v) + (-4:K) • ((word A N [true,false,true,false,false]) v) + (-4:K) • ((word A N [true,true,false,true]) v) + (-2:K) • ((word A N [true,true,false,false]) v) + (-4:K) • ((word A N [true,true,false,false,false]) v) + (60:K) • ((word A N [true,true,false,false,false,false]) v) + (-7:K) • ((word A N [false,false,true,true,true]) v) + (-34:K) • ((word A N [false,true,false,true,true]) v) + (34:K) • ((word A N [false,true,true,false,true]) v) + (-4:K) • ((word A N [false,true,true,true]) v) + (-7:K) • ((word A N [true,false,false,true,true]) v) + (61:K) • ((word A N [true,false,true,false,true]) v) + (-2:K) • ((word A N [true,true,true,true]) v) + (-4:K) • ((word A N [true,true,false,false,true]) v) + (258:K) • ((word A N [false,false,false,false,true,true]) v) + (-272:K) • ((word A N [false,false,false,true,false,true]) v) + (-50:K) • ((word A N [false,false,true,false,false,true]) v) + (127:K) • ((word A N [false,false,true,false,true]) v) + (8:K) • ((word A N [false,true,false,false,true]) v) + (26:K) • ((word A N [false,true,false,false,false,true]) v) + (124:K) • ((word A N [true,false,false,false,false,true]) v) + (-570:K) • ((word A N [false,false,false,false,false,true]) v) + (-6:K) • ((word A N [false,false,false,true,true]) v) + (-20:K) • ((word A N [false,false,false,true]) v) + (-18:K) • ((word A N [false,false,false,false]) v) + (-36:K) • ((word A N [false,false,false,false,false]) v) + (-2:K) • ((word A N [false,false,true,true]) v) + (-4:K) • ((word A N [false,false,false,false,true]) v) + (-54:K) • ((word A N [false,true,false,false,true,false]) v) + (-54:K) • ((word A N [false,true,false,true,false,false]) v) + (-27:K) • ((word A N [false,true,true,false,false]) v) + (-54:K) • ((word A N [false,true,true,false,false,false]) v) + (-54:K) • ((word A N [false,false,true,true,false,false]) v)=0 := by
  have r0:(2:K) • ((word A N [false,false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,true,true,false]) v) + (1:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [false,false,false,false,true,false]) v) + (2:K) • ((word A N [false,false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,false,true,false]) v) + (1:K) • ((word A N [false,false,true,true,false]) v) + (1:K) • ((word A N [false,false,true,false,false]) v) + (2:K) • ((word A N [false,false,true,false,false,false]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r1
  have r2:(2:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(2:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false]) v)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r4
  have r5:(2:K) • ((word A N [false,false,true,true,true]) v) + (2:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,true,false,true]) v) + (2:K) • ((word A N [false,true,true,true]) v) + (2:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,true,true,true]) v) + (1:K) • ((word A N [true,true,false,true]) v) + (2:K) • ((word A N [true,true,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [false,false,true,true,true]) v) + (2:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,true,false,true]) v) + (2:K) • ((word A N [false,true,true,true]) v) + (2:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,true]) v) + (1:K) • ((word A N [true,true,true,true]) v) + (1:K) • ((word A N [true,true,false,true]) v) + (2:K) • ((word A N [true,true,false,false,true]) v)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    exact r6
  have r7:(2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (2:K) • ((word A N [false,false,true,false,true]) v) + (1:K) • ((word A N [false,true,true,false,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r7
  have r8:(1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r8
  have r9:(1:K) • ((word A N [false,false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(2:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(2:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true,false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r11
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
  linear_combination (norm:=module) (-9:K) • row0 + (-8:K) • row1 + (-2:K) • row2 + (-9:K) • row3 + (60:K) • row4 + (-2:K) • row5 + (264:K) • row6 + (65:K) • row7 + (-174:K) • row8 + (-396:K) • row9 + (-3:K) • row10 + (-44:K) • row11 + (-3:K) • row12 + (-113:K) • row13 + (-18:K) • row14 + (-2:K) • row15 + (-27:K) • row16 + (-54:K) • row17

end RankFiveQ1RepeatD2Cert
