import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_ANA_part0 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (8:K) • ((word A N [true,false,false,true]) v) + (4:K) • ((word A N [true,false,false]) w) + (4:K) • ((word A N [true,false,false,false]) w) + (4:K) • ((word A N [true,false,true]) v) + (8:K) • ((word A N [true,false,true,false]) v) + (4:K) • ((word A N [true,false,true]) w) + (4:K) • ((word A N [true,true,false]) v) + (8:K) • ((word A N [true,true,false,false]) v) + (4:K) • ((word A N [true,true,false]) w) + (4:K) • ((word A N [true,true,true]) v) + (-136:K) • ((word A N [false,false,true,true,true,true]) v) + (136:K) • ((word A N [false,true,true,true,true]) v) + (136:K) • ((word A N [true,false,true,true,true]) v) + (68:K) • ((word A N [true,true,true,true,true]) v) + (68:K) • ((word A N [true,true,false,true,true]) v) + (-128:K) • ((word A N [true,true,false,false,true,true]) v) + (52:K) • ((word A N [true,false,true,true,true,true]) v) + (240:K) • ((word A N [false,false,true,false,true,true]) v) + (240:K) • ((word A N [false,true,false,false,true,true]) v) + (140:K) • ((word A N [true,false,false,false,true,true]) v) + (-520:K) • ((word A N [false,false,false,false,true,true]) v) + (368:K) • ((word A N [false,true,false,false,false,true]) v) + (412:K) • ((word A N [false,true,false,false,false,false]) v) + (372:K) • ((word A N [true,false,false,false,false,true]) v) + (-96:K) • ((word A N [true,true,false,false,false,true]) v) + (8:K) • ((word A N [true,true,false,false,false,false]) v) + (-112:K) • ((word A N [false,false,false,true,false,true]) v) + (-112:K) • ((word A N [false,false,false,true,true]) v) + (-56:K) • ((word A N [false,false,true,true,true]) v) + (-56:K) • ((word A N [false,false,true,false,true]) v) + (424:K) • ((word A N [false,false,true,false,false,true]) v) + (-56:K) • ((word A N [false,true,false,true,true]) v) + (-56:K) • ((word A N [false,true,false,false,true]) v) + (536:K) • ((word A N [false,false,false,false,false,true]) v)=0 := by
  have r0:(4:K) • ((word A N [true,false,false,true]) v) + (2:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,false,false,false]) w) + (2:K) • ((word A N [true,false,true]) v) + (4:K) • ((word A N [true,false,true,false]) v) + (2:K) • ((word A N [true,false,true]) w) + (2:K) • ((word A N [true,true,false]) v) + (4:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false]) w) + (2:K) • ((word A N [true,true,true]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [true]) z) (hy 2)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row0:(4:K) • ((word A N [true,false,false,true]) v) + (2:K) • ((word A N [true,false,false]) w) + (2:K) • ((word A N [true,false,false,false]) w) + (2:K) • ((word A N [true,false,true]) v) + (4:K) • ((word A N [true,false,true,false]) v) + (2:K) • ((word A N [true,false,true]) w) + (2:K) • ((word A N [true,true,false]) v) + (4:K) • ((word A N [true,true,false,false]) v) + (2:K) • ((word A N [true,true,false]) w) + (2:K) • ((word A N [true,true,true]) v)=0:=by
    exact r0
  have r1:(2:K) • ((word A N [false,false,true,true,true,true]) v) + (2:K) • ((word A N [false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,true,true,false,true,true]) v) + (2:K) • ((word A N [false,true,true,true,true]) v) + (2:K) • ((word A N [true,false,false,true,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true,true]) v) + (2:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,true,true,true,true]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (2:K) • ((word A N [true,true,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [false,false,true,true,true,true]) v) + (2:K) • ((word A N [false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,true,true,false,true,true]) v) + (2:K) • ((word A N [false,true,true,true,true]) v) + (2:K) • ((word A N [true,false,false,true,true,true]) v) + (2:K) • ((word A N [true,false,true,false,true,true]) v) + (2:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,true,true,true,true]) v) + (1:K) • ((word A N [true,true,false,true,true]) v) + (2:K) • ((word A N [true,true,false,false,true,true]) v)=0:=by
    exact r1
  have r2:(2:K) • ((word A N [false,false,false,true,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(2:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,true,true,true] (by decide))),(show (word A N [false,false,true,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,true,true,true] (by decide))),(show (word A N [false,true,false,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,true,true,true] (by decide))),(show (word A N [true,false,false,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(2:K) • ((word A N [false,false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false,true,true] (by decide))),(show (word A N [false,false,true,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false,true,true] (by decide))),(show (word A N [false,true,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,true,true] (by decide))),(show (word A N [true,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,false,true,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,false,false,true,true]) v)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v) + (2:K) • ((word A N [false,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true,false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,true,false,false,false,true]) v) + (1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [false,true,false,false,false,false]) v)=0:=by
    exact r7
  have r8:(1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r8
  have r9:(1:K) • ((word A N [false,true,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [false,true,true,true,true,true]) v)=0:=by
    exact r9
  have r10:(1:K) • ((word A N [true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [true,false,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,false,true,true,true,true]) v)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(2:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(2:K) • ((word A N [false,false,false,false,true,true]) v) + (2:K) • ((word A N [false,false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,false,true,false,true]) v) + (2:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (1:K) • ((word A N [false,true,false,false,true]) v) + (2:K) • ((word A N [false,true,false,false,false,true]) v)=0:=by
    exact r16
  have r17:(1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [false,false,true,false,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r17
  linear_combination (norm:=module) (2:K) • row0 + (68:K) • row1 + (-136:K) • row2 + (-136:K) • row3 + (512:K) • row4 + (-920:K) • row5 + (104:K) • row6 + (308:K) • row7 + (376:K) • row8 + (136:K) • row9 + (276:K) • row10 + (96:K) • row11 + (188:K) • row12 + (168:K) • row13 + (-160:K) • row14 + (-264:K) • row15 + (-56:K) • row16 + (536:K) • row17

theorem source_ANA_part1 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-1864:K) • ((word A N [false,false,false,false,false,true]) v) + (1504:K) • ((word A N [false,false,false,true,false,true]) v) + (-240:K) • ((word A N [false,false,true,false,true,true]) v) + (-240:K) • ((word A N [false,false,true,true,true]) v) + (-120:K) • ((word A N [false,true,true,true,true]) v) + (-120:K) • ((word A N [false,true,false,true,true]) v) + (-240:K) • ((word A N [false,true,false,false,true,true]) v) + (-120:K) • ((word A N [true,false,true,true,true]) v) + (-160:K) • ((word A N [true,false,false,true,true]) v) + (-108:K) • ((word A N [true,false,false,false,true,true]) v) + (240:K) • ((word A N [false,false,true,true,true,true]) v) + (-100:K) • ((word A N [false,false,false,true,true]) v) + (-100:K) • ((word A N [false,false,false,false,true]) v) + (32:K) • ((word A N [true,false,false,false,true]) v) + (-340:K) • ((word A N [true,false,false,false,false,true]) v) + (52:K) • ((word A N [true,false,true,false,false,true]) v) + (52:K) • ((word A N [true,false,true,false,true,true]) v) + (52:K) • ((word A N [true,false,true,false,true,false]) v) + (-280:K) • ((word A N [true,false,false,true,false,true]) v) + (-4:K) • ((word A N [true,false,false,true,true,false]) v) + (24:K) • ((word A N [true,false,false,false,true,false]) v) + (104:K) • ((word A N [true,false,false,true,true,true]) v) + (-344:K) • ((word A N [true,false,false,true,false,false]) v) + (4:K) • ((word A N [true,false,true,false,false,false]) v) + (52:K) • ((word A N [true,true,false,true,false,false]) v) + (-104:K) • ((word A N [true,true,false,false,false,false]) v) + (-180:K) • ((word A N [true,false,false,false,false,false]) v) + (52:K) • ((word A N [true,true,false,true,false,true]) v) + (128:K) • ((word A N [true,true,false,false,false,true]) v) + (-4:K) • ((word A N [true,true,false,false,true,false]) v) + (76:K) • ((word A N [true,true,false,false,true,true]) v) + (72:K) • ((word A N [true,false,false,false,false]) v)=0 := by
  have r0:(1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [false,false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,false,true,false,true]) v) + (1:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(2:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(2:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,true,false,true,true]) v) + (2:K) • ((word A N [false,false,true,true,true]) v) + (1:K) • ((word A N [false,true,true,true,true]) v) + (1:K) • ((word A N [false,true,false,true,true]) v) + (2:K) • ((word A N [false,true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,false,false,true,true,true]) v) + (2:K) • ((word A N [false,false,false,false,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,false,true,true,true,true]) v) + (1:K) • ((word A N [false,false,false,true,true,true]) v)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,true]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,false,false,true,true]) v) + (1:K) • ((word A N [false,false,false,false,true]) v) + (2:K) • ((word A N [false,false,false,false,false,true]) v)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [true,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    exact r5
  have r6:(2:K) • ((word A N [true,false,true,false,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v) + (2:K) • ((word A N [true,false,true,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false,true]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(2:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,true,false] (by decide))),(show (word A N [true,false,true,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,true,false,false] (by decide))),(show (word A N [true,false,true,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(1:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,false,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(1:K) • ((word A N [true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,false,true,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r8
  have r9:(1:K) • ((word A N [true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,false,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,true]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(1:K) • ((word A N [true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,false,true,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(2:K) • ((word A N [true,false,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(2:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,false] (by decide))),(show (word A N [true,false,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,false] (by decide))),(show (word A N [true,false,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,false] (by decide))),(show (word A N [true,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r11
  have r12:(2:K) • ((word A N [true,false,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(2:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r12
  have r13:(1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v) + (2:K) • ((word A N [true,true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [false]) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(2:K) • ((word A N [true,false,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,false,false]) v) + (2:K) • ((word A N [true,false,false,true,false,false,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v) + (2:K) • ((word A N [true,false,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(2:K) • ((word A N [true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,false] (by decide))),(show (word A N [true,false,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,false] (by decide))),(show (word A N [true,false,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,false] (by decide))),(show (word A N [true,false,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(2:K) • ((word A N [true,true,false,false,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,true,false,false]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v) + (2:K) • ((word A N [true,true,false,true,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(2:K) • ((word A N [true,true,false,false,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true,true]) v) + (1:K) • ((word A N [true,true,false,false,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,false,true,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,false,true,false] (by decide))),(show (word A N [true,true,false,false,true,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,false,true,false,false] (by decide))),(show (word A N [true,true,false,true,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,false,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(2:K) • ((word A N [true,false,false,false,false,true,true]) v) + (2:K) • ((word A N [true,false,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [true]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(2:K) • ((word A N [true,false,false,false,true,true]) v) + (1:K) • ((word A N [true,false,false,true,true,true]) v) + (1:K) • ((word A N [true,false,false,true,false,true]) v) + (1:K) • ((word A N [true,false,true,false,true,true]) v) + (1:K) • ((word A N [true,false,true,false,false,true]) v)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,true] (by decide))),(show (word A N [true,false,false,false,true,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,true,false,true] (by decide))),(show (word A N [true,false,false,true,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,true,false,false,true] (by decide))),(show (word A N [true,false,true,false,false,false,true]) v=0 from congrArg (fun T:E=>T v) (long [true,false,true,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(1:K) • ((word A N [true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [true,false,false,false,true]) v) + (1:K) • ((word A N [true,false,false,false,false]) v) + (2:K) • ((word A N [true,false,false,false,false,false]) v)=0:=by
    exact r17
  linear_combination (norm:=module) (-3168:K) • row0 + (1504:K) • row1 + (-120:K) • row2 + (240:K) • row3 + (-100:K) • row4 + (-40:K) • row5 + (24:K) • row6 + (-260:K) • row7 + (-32:K) • row8 + (76:K) • row9 + (-24:K) • row10 + (-324:K) • row11 + (-24:K) • row12 + (-80:K) • row13 + (28:K) • row14 + (76:K) • row15 + (28:K) • row16 + (72:K) • row17

end RankFiveQ1RepeatD2Cert
