import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_ANAN_part3 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (32:K) • ((word A N [false,false,false,true,false,false]) w) + (32:K) • ((word A N [false,false,true,false,false,false]) w) + (29:K) • ((word A N [false,false,true,false,false]) w) + (13:K) • ((word A N [false,true,true,false,false]) w) + (16:K) • ((word A N [false,true,false,false,false]) w) + (-3:K) • ((word A N [false,true,false,false,false,false]) w) + (13:K) • ((word A N [true,false,true,false,false]) w) + (12:K) • ((word A N [true,false,false,false,false]) w) + (-28:K) • ((word A N [true,false,false,false,false,false]) w) + (6:K) • ((word A N [false,false,false,false,true,false]) w) + (6:K) • ((word A N [false,false,false,true,false]) w) + (3:K) • ((word A N [false,false,true,true,false]) w) + (3:K) • ((word A N [false,true,false,true,false]) w) + (-35:K) • ((word A N [false,true,false,false,true,false]) w) + (-1:K) • ((word A N [true,false,false,true,false]) w) + (-52:K) • ((word A N [true,false,false,false,true,false]) w) + (-16:K) • ((word A N [true,false,false,false]) v) + (-52:K) • ((word A N [false,false,true,true,true,true]) v) + (52:K) • ((word A N [false,true,true,true,true]) v) + (52:K) • ((word A N [true,false,true,true,true]) v) + (26:K) • ((word A N [true,true,true,true,true]) v) + (26:K) • ((word A N [true,true,false,true,true]) v) + (52:K) • ((word A N [true,true,false,false,true,true]) v) + (-6:K) • ((word A N [true,false,true,true,true,true]) v) + (40:K) • ((word A N [false,false,true,false,true,true]) v) + (40:K) • ((word A N [false,true,false,false,true,true]) v) + (170:K) • ((word A N [true,false,false,false,true,true]) v) + (-48:K) • ((word A N [false,false,false,false,true,true]) v) + (-60:K) • ((word A N [false,true,false,false,false,true]) v) + (-62:K) • ((word A N [false,true,false,false,false,false]) v) + (-386:K) • ((word A N [true,false,false,false,false,true]) v)=0 := by
  have r0:(2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,true,true,false,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w) + (1:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,true,true,false,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w) + (1:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r0
  have r1:(2:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [false,true,false,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,true,false,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(1:K) • ((word A N [true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [true,false,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,false,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(2:K) • ((word A N [true,false,false,false]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [true,false]) z) (hy 0)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [true,false,false,false]) v)=0:=by
    exact r5
  have r6:(2:K) • ((word A N [false,false,true,true,true,true]) v) + (2:K) • ((word A N [false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,true,true,false,true,true]) v) + (2:K) • ((word A N [false,true,true,true,true]) v) + (2:K) • ((word A N [true,false,false,true,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true,true]) v) + (2:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,true,true,true,true]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (2:K) • ((word A N [true,true,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(2:K) • ((word A N [false,false,true,true,true,true]) v) + (2:K) • ((word A N [false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,true,true,false,true,true]) v) + (2:K) • ((word A N [false,true,true,true,true]) v) + (2:K) • ((word A N [true,false,false,true,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true,true]) v) + (2:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,true,true,true,true]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (2:K) • ((word A N [true,true,false,false,true,true]) v)=0:=by
    exact r6
  have r7:(2:K) • ((word A N [false,false,false,true,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,true,true,true] (by decide))),(show (word A N [false,false,true,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,true,true,true] (by decide))),(show (word A N [false,true,false,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,true,true,true] (by decide))),(show (word A N [true,false,false,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(2:K) • ((word A N [false,false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false,true,true] (by decide))),(show (word A N [false,false,true,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false,true,true] (by decide))),(show (word A N [false,true,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,true,true] (by decide))),(show (word A N [true,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r8
  have r9:(1:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true,false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r11
  have r12:(1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(1:K) • ((word A N [false,true,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [false,true,true,true,true,true]) v)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r16
  have r17:(1:K) • ((word A N [true,false,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [true,false,true,true,true,true]) v)=0:=by
    exact r17
  linear_combination (norm:=module) (13:K) • row0 + (3:K) • row1 + (-35:K) • row2 + (-1:K) • row3 + (-52:K) • row4 + (-8:K) • row5 + (26:K) • row6 + (-52:K) • row7 + (-52:K) • row8 + (144:K) • row9 + (-192:K) • row10 + (-152:K) • row11 + (90:K) • row12 + (92:K) • row13 + (52:K) • row14 + (222:K) • row15 + (-608:K) • row16 + (46:K) • row17

theorem source_ANAN_part4 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-20:K) • ((word A N [true,true,false,false,false,true]) v) + (-88:K) • ((word A N [true,true,false,false,true,true]) v) + (12:K) • ((word A N [false,false,false,false,true,true]) v) + (12:K) • ((word A N [false,false,false,true,false,true]) v) + (14:K) • ((word A N [false,false,false,true,true]) v) + (-34:K) • ((word A N [false,false,true,true,true]) v) + (6:K) • ((word A N [false,false,true,false,true]) v) + (-72:K) • ((word A N [false,false,true,false,false,true]) v) + (-14:K) • ((word A N [false,true,false,true,true]) v) + (6:K) • ((word A N [false,true,false,false,true]) v) + (12:K) • ((word A N [false,true,false,false,false,true]) v) + (44:K) • ((word A N [false,false,false,false,false,true]) v) + (-40:K) • ((word A N [false,false,true,false,true,true]) v) + (-20:K) • ((word A N [false,true,true,true,true]) v) + (-40:K) • ((word A N [false,true,false,false,true,true]) v) + (-20:K) • ((word A N [true,false,true,true,true]) v) + (18:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v) + (40:K) • ((word A N [false,false,true,true,true,true]) v) + (2:K) • ((word A N [false,false,false,false,true]) v) + (38:K) • ((word A N [true,false,false,false,true]) v) + (326:K) • ((word A N [true,false,false,false,false,true]) v) + (48:K) • ((word A N [true,false,true,false,false,true]) v) + (48:K) • ((word A N [true,false,true,false,true,true]) v) + (-6:K) • ((word A N [true,false,true,false,true,false]) v) + (154:K) • ((word A N [true,false,false,true,false,true]) v) + (42:K) • ((word A N [true,false,false,true,true,true]) v) + (-40:K) • ((word A N [true,false,false,true,false,false]) v) + (-102:K) • ((word A N [true,false,true,false,false,false]) v) + (-48:K) • ((word A N [true,true,false,true,false,false]) v) + (110:K) • ((word A N [true,false,false,false,false,false]) v) + (-48:K) • ((word A N [true,true,false,true,false,true]) v) + (-76:K) • ((word A N [true,true,false,false,true,false]) v) + (-108:K) • ((word A N [true,false,false,false,true,false]) v) + (-54:K) • ((word A N [true,false,false,true,true,false]) v)=0 := by
  have r0:(1:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(2:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r5
  have r6:(2:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(2:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    exact r6
  have r7:(1:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,false,false,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,false,false,true,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(1:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r8
  have r9:(1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r9
  have r10:(2:K) • ((word A N [true,false,true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v) + (2:K) • ((word A N [true,false,true,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false,true]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,true,false] (by decide))),(show (word A N [true,false,true,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,true,false,false] (by decide))),(show (word A N [true,false,true,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r11
  have r12:(1:K) • ((word A N [true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r12
  have r13:(2:K) • ((word A N [true,false,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(2:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,false] (by decide))),(show (word A N [true,false,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,false] (by decide))),(show (word A N [true,false,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,false] (by decide))),(show (word A N [true,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(1:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(2:K) • ((word A N [true,false,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(2:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(2:K) • ((word A N [true,false,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,false] (by decide))),(show (word A N [true,false,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,false] (by decide))),(show (word A N [true,false,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,false] (by decide))),(show (word A N [true,false,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r17
  linear_combination (norm:=module) (116:K) • row0 + (8:K) • row1 + (-88:K) • row2 + (6:K) • row3 + (-84:K) • row4 + (124:K) • row5 + (-20:K) • row6 + (40:K) • row7 + (2:K) • row8 + (38:K) • row9 + (48:K) • row10 + (250:K) • row11 + (42:K) • row12 + (-48:K) • row13 + (110:K) • row14 + (-48:K) • row15 + (-76:K) • row16 + (-54:K) • row17

end RankFiveQ1RepeatD2Cert
