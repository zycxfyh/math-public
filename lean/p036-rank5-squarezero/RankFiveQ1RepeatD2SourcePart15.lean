import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_ANA_part10 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (21:K) • ((word A N [true,false,false,true,true,false]) w) + (21:K) • ((word A N [true,false,true,false,true,false]) w) + (153:K) • ((word A N [false,true,false,false,true,false]) w) + (-378:K) • ((word A N [false,false,false,false,true,false]) w) + (-21:K) • ((word A N [true,true,true,false,true,false]) w) + (42:K) • ((word A N [true,true,false,false,true]) w) + (21:K) • ((word A N [true,true,false,true,true]) w) + (6:K) • ((word A N [true,true,false,true,false]) w) + (21:K) • ((word A N [true,true,true,false,true]) w) + (21:K) • ((word A N [true,true,true,false,false]) w) + (-21:K) • ((word A N [true,true,false,false,true,true]) w) + (-21:K) • ((word A N [true,true,false,true,false,true]) w) + (-21:K) • ((word A N [true,true,true,false,false,true]) w) + (-21:K) • ((word A N [true,true,true,true,false,false]) w) + (-63:K) • ((word A N [true,true,true,true,false,true]) w) + (6:K) • ((word A N [false,true,true,true,false]) w) + (6:K) • ((word A N [true,false,true,true,false]) w) + (-15:K) • ((word A N [true,true,true,true,false]) w) + (-30:K) • ((word A N [true,true,false,false,true,false]) w) + (132:K) • ((word A N [true,false,false,false,true,false]) w) + (72:K) • ((word A N [false,false,true,true,false]) w) + (36:K) • ((word A N [false,true,false,true,false]) w) + (36:K) • ((word A N [true,false,false,true,false]) w) + (84:K) • ((word A N [false,false,false,true,true,true]) w) + (84:K) • ((word A N [false,false,true,false,true,true]) w) + (84:K) • ((word A N [false,false,true,true,true]) w) + (42:K) • ((word A N [false,true,true,true,true]) w) + (42:K) • ((word A N [false,true,false,true,true]) w) + (84:K) • ((word A N [false,true,false,false,true,true]) w) + (42:K) • ((word A N [true,false,true,true,true]) w) + (42:K) • ((word A N [true,false,false,true,true]) w) + (84:K) • ((word A N [true,false,false,false,true,true]) w)=0 := by
  have r0:(2:K) • ((word A N [true,false,false,false,true,true,false]) w) + (2:K) • ((word A N [true,false,false,true,false,true,false]) w) + (2:K) • ((word A N [true,false,false,true,true,false]) w) + (1:K) • ((word A N [true,false,true,true,true,false]) w) + (1:K) • ((word A N [true,false,true,false,true,false]) w) + (2:K) • ((word A N [true,false,true,false,false,true,false]) w) + (1:K) • ((word A N [true,true,false,true,true,false]) w) + (1:K) • ((word A N [true,true,false,false,true,false]) w) + (2:K) • ((word A N [true,true,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [true,false,false,true,true,false]) w) + (1:K) • ((word A N [true,false,true,true,true,false]) w) + (1:K) • ((word A N [true,false,true,false,true,false]) w) + (1:K) • ((word A N [true,true,false,true,true,false]) w) + (1:K) • ((word A N [true,true,false,false,true,false]) w)=0:=by
    simpa only [(show (word A N [true,false,false,false,true,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,true,true,false] (by decide))),(show (word A N [true,false,false,true,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,true,false,true,false] (by decide))),(show (word A N [true,false,true,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,true,false,false,true,false] (by decide))),(show (word A N [true,true,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(2:K) • ((word A N [false,false,false,false,true,true,false]) w) + (2:K) • ((word A N [false,false,false,true,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,true,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,true,false]) w) + (2:K) • ((word A N [false,false,true,false,false,true,false]) w) + (1:K) • ((word A N [false,true,false,true,true,false]) w) + (1:K) • ((word A N [false,true,false,false,true,false]) w) + (2:K) • ((word A N [false,true,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [false,false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,true,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,true,true,false]) w) + (1:K) • ((word A N [false,true,false,false,true,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,true,true,false] (by decide))),(show (word A N [false,false,false,true,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,false,true,false] (by decide))),(show (word A N [false,false,true,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,false,true,false] (by decide))),(show (word A N [false,true,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [false,false,true,true,true,false]) w) + (1:K) • ((word A N [false,false,false,true,true,false]) w) + (2:K) • ((word A N [false,false,false,false,true,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,false,true,true,true,false]) w) + (1:K) • ((word A N [false,false,false,true,true,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,true,true,false] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(1:K) • ((word A N [false,false,true,false,true,false]) w) + (1:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,false,true,false,true,false]) w) + (1:K) • ((word A N [false,false,false,false,true,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [false,false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,false,false,true,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(2:K) • ((word A N [false,false,false,true,true,true,false]) w) + (2:K) • ((word A N [false,false,true,false,true,true,false]) w) + (2:K) • ((word A N [false,false,true,true,true,false]) w) + (1:K) • ((word A N [false,true,true,true,true,false]) w) + (1:K) • ((word A N [false,true,false,true,true,false]) w) + (2:K) • ((word A N [false,true,false,false,true,true,false]) w) + (1:K) • ((word A N [true,false,true,true,true,false]) w) + (1:K) • ((word A N [true,false,false,true,true,false]) w) + (2:K) • ((word A N [true,false,false,false,true,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [false,false,true,true,true,false]) w) + (1:K) • ((word A N [false,true,true,true,true,false]) w) + (1:K) • ((word A N [false,true,false,true,true,false]) w) + (1:K) • ((word A N [true,false,true,true,true,false]) w) + (1:K) • ((word A N [true,false,false,true,true,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,true,true,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,true,true,false] (by decide))),(show (word A N [false,false,true,false,true,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,true,true,false] (by decide))),(show (word A N [false,true,false,false,true,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,true,true,false] (by decide))),(show (word A N [true,false,false,false,true,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,true,true,false] (by decide))),smul_zero,zero_add,add_zero] using r5
  have r6:(1:K) • ((word A N [false,true,true,true,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,true,true,true,true,false]) w)=0:=by
    exact r6
  have r7:(2:K) • ((word A N [true,true,false,false,false,true,false]) w) + (2:K) • ((word A N [true,true,false,false,true,false,false]) w) + (2:K) • ((word A N [true,true,false,false,true,false]) w) + (1:K) • ((word A N [true,true,false,true,true,false]) w) + (1:K) • ((word A N [true,true,false,true,false,false]) w) + (2:K) • ((word A N [true,true,false,true,false,false,false]) w) + (1:K) • ((word A N [true,true,true,false,true,false]) w) + (1:K) • ((word A N [true,true,true,false,false,false]) w) + (2:K) • ((word A N [true,true,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [true,true,false,false,true,false]) w) + (1:K) • ((word A N [true,true,false,true,true,false]) w) + (1:K) • ((word A N [true,true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,true,false,true,false]) w) + (1:K) • ((word A N [true,true,true,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,true,false] (by decide))),(show (word A N [true,true,false,false,true,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,true,false,false] (by decide))),(show (word A N [true,true,false,true,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,true,false,false,false] (by decide))),(show (word A N [true,true,true,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(2:K) • ((word A N [true,true,false,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,true,false]) w) + (2:K) • ((word A N [true,true,false,false,true]) w) + (1:K) • ((word A N [true,true,false,true,true]) w) + (1:K) • ((word A N [true,true,false,true,false]) w) + (2:K) • ((word A N [true,true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,true,false,true]) w) + (1:K) • ((word A N [true,true,true,false,false]) w) + (2:K) • ((word A N [true,true,true,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [true,true,false,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,true,false]) w) + (2:K) • ((word A N [true,true,false,false,true]) w) + (1:K) • ((word A N [true,true,false,true,true]) w) + (1:K) • ((word A N [true,true,false,true,false]) w) + (2:K) • ((word A N [true,true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,true,false,true]) w) + (1:K) • ((word A N [true,true,true,false,false]) w) + (2:K) • ((word A N [true,true,true,false,false,false]) w)=0:=by
    exact r8
  have r9:(2:K) • ((word A N [true,true,false,false,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,false,true,false]) w) + (2:K) • ((word A N [true,true,false,false,false,true]) w) + (1:K) • ((word A N [true,true,false,false,true,true]) w) + (1:K) • ((word A N [true,true,false,false,true,false]) w) + (2:K) • ((word A N [true,true,false,false,true,false,false]) w) + (1:K) • ((word A N [true,true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,false,true,false,false]) w) + (2:K) • ((word A N [true,true,false,true,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(2:K) • ((word A N [true,true,false,false,false,true]) w) + (1:K) • ((word A N [true,true,false,false,true,true]) w) + (1:K) • ((word A N [true,true,false,false,true,false]) w) + (1:K) • ((word A N [true,true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,false,true,false,false]) w)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,false,true] (by decide))),(show (word A N [true,true,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,true,false] (by decide))),(show (word A N [true,true,false,false,true,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,true,false,false] (by decide))),(show (word A N [true,true,false,true,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,true,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(1:K) • ((word A N [true,true,true,false,false,true]) w) + (1:K) • ((word A N [true,true,true,false,false,false]) w) + (2:K) • ((word A N [true,true,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,true]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [true,true,true,false,false,true]) w) + (1:K) • ((word A N [true,true,true,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,true,true,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [true,true,true,true,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [true,true,true,true,false,false]) w)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [true,true,true,true,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,true,true,true,false,true]) w)=0:=by
    exact r12
  have r13:(2:K) • ((word A N [false,false,true,true,true,false]) w) + (2:K) • ((word A N [false,true,false,true,true,false]) w) + (2:K) • ((word A N [false,true,true,false,true,false]) w) + (2:K) • ((word A N [false,true,true,true,false]) w) + (2:K) • ((word A N [true,false,false,true,true,false]) w) + (2:K) • ((word A N [true,false,true,false,true,false]) w) + (2:K) • ((word A N [true,false,true,true,false]) w) + (1:K) • ((word A N [true,true,true,true,false]) w) + (1:K) • ((word A N [true,true,false,true,false]) w) + (2:K) • ((word A N [true,true,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(2:K) • ((word A N [false,false,true,true,true,false]) w) + (2:K) • ((word A N [false,true,false,true,true,false]) w) + (2:K) • ((word A N [false,true,true,false,true,false]) w) + (2:K) • ((word A N [false,true,true,true,false]) w) + (2:K) • ((word A N [true,false,false,true,true,false]) w) + (2:K) • ((word A N [true,false,true,false,true,false]) w) + (2:K) • ((word A N [true,false,true,true,false]) w) + (1:K) • ((word A N [true,true,true,true,false]) w) + (1:K) • ((word A N [true,true,false,true,false]) w) + (2:K) • ((word A N [true,true,false,false,true,false]) w)=0:=by
    exact r13
  have r14:(2:K) • ((word A N [false,false,false,true,false,true,false]) w) + (2:K) • ((word A N [false,false,true,false,false,true,false]) w) + (2:K) • ((word A N [false,false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,true,false]) w) + (2:K) • ((word A N [false,true,false,false,false,true,false]) w) + (1:K) • ((word A N [true,false,true,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(2:K) • ((word A N [false,false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,true,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,true,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,false,true,false] (by decide))),(show (word A N [false,false,true,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,false,true,false] (by decide))),(show (word A N [false,true,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,true,false] (by decide))),(show (word A N [true,false,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r14
  have r15:(1:K) • ((word A N [true,false,false,true,true,false]) w) + (1:K) • ((word A N [true,false,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [true,false,false,true,true,false]) w) + (1:K) • ((word A N [true,false,false,false,true,false]) w)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,true,false]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(2:K) • ((word A N [false,false,false,true,true,false]) w) + (2:K) • ((word A N [false,false,true,false,true,false]) w) + (2:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,true,true,true,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (2:K) • ((word A N [false,true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,true,true,false]) w) + (1:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(2:K) • ((word A N [false,false,false,true,true,false]) w) + (2:K) • ((word A N [false,false,true,false,true,false]) w) + (2:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,true,true,true,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (2:K) • ((word A N [false,true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,true,true,false]) w) + (1:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,false,true,false]) w)=0:=by
    exact r16
  have r17:(2:K) • ((word A N [false,false,false,true,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true,true]) w) + (2:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,true,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (2:K) • ((word A N [false,true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,true,true,true]) w) + (1:K) • ((word A N [true,false,false,true,true]) w) + (2:K) • ((word A N [true,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [false,false,false,true,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true,true]) w) + (2:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,true,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (2:K) • ((word A N [false,true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,true,true,true]) w) + (1:K) • ((word A N [true,false,false,true,true]) w) + (2:K) • ((word A N [true,false,false,false,true,true]) w)=0:=by
    exact r17
  linear_combination (norm:=module) (21:K) • row0 + (51:K) • row1 + (21:K) • row2 + (-183:K) • row3 + (-195:K) • row4 + (-21:K) • row5 + (21:K) • row6 + (-21:K) • row7 + (21:K) • row8 + (-21:K) • row9 + (-21:K) • row10 + (-21:K) • row11 + (-63:K) • row12 + (-15:K) • row13 + (30:K) • row14 + (30:K) • row15 + (36:K) • row16 + (42:K) • row17

theorem source_ANA_part11 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-84:K) • ((word A N [false,false,false,true,true,true]) w) + (-84:K) • ((word A N [false,false,true,false,true,true]) w) + (-168:K) • ((word A N [false,false,false,false,true,true]) w) + (-84:K) • ((word A N [false,true,false,false,true,true]) w) + (-126:K) • ((word A N [false,true,false,false,false,true]) w) + (-30:K) • ((word A N [false,false,true,true,false,false]) w) + (-30:K) • ((word A N [false,true,false,true,false,false]) w) + (-30:K) • ((word A N [false,true,true,false,false,false]) w) + (-30:K) • ((word A N [false,true,true,false,false]) w) + (-30:K) • ((word A N [true,false,false,true,false,false]) w) + (-30:K) • ((word A N [true,false,true,false,false,false]) w) + (-30:K) • ((word A N [true,false,true,false,false]) w) + (-21:K) • ((word A N [true,true,true,false,false]) w) + (-15:K) • ((word A N [true,true,false,false,false]) w) + (-42:K) • ((word A N [true,true,false,false,false,false]) w) + (-42:K) • ((word A N [false,false,true,true,false,true]) w) + (-42:K) • ((word A N [false,true,false,true,false,true]) w) + (-42:K) • ((word A N [false,true,true,false,false,true]) w) + (-42:K) • ((word A N [false,true,true,false,true]) w) + (-42:K) • ((word A N [true,false,false,true,false,true]) w) + (-42:K) • ((word A N [true,false,true,false,false,true]) w) + (-42:K) • ((word A N [true,false,true,false,true]) w) + (-21:K) • ((word A N [true,true,true,false,true]) w) + (-21:K) • ((word A N [true,true,false,false,true]) w) + (15:K) • ((word A N [true,true,true,true,false]) w) + (-42:K) • ((word A N [false,true,true,true,true]) w) + (-42:K) • ((word A N [true,false,true,true,true]) w) + (-21:K) • ((word A N [true,true,false,true,true]) w) + (42:K) • ((word A N [true,true,false,false,true,true]) w) + (42:K) • ((word A N [true,false,true,true,true,true]) w) + (42:K) • ((word A N [true,false,false,false,true,true]) w) + (30:K) • ((word A N [true,true,false,false,true,false]) w) + (10:K) • ((word A N [true,true,true,true]) w) + (-24:K) • ((word A N [false,false,false]) v) + (-6:K) • ((word A N [false,true,true,true,false]) w) + (-6:K) • ((word A N [true,false,true,true,false]) w) + (-6:K) • ((word A N [true,true,false,true,false]) w) + (-6:K) • ((word A N [true,true,true,false]) w)=0 := by
  have r0:(1:K) • ((word A N [false,false,true,true,true,true]) w) + (1:K) • ((word A N [false,false,false,true,true,true]) w) + (2:K) • ((word A N [false,false,false,false,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [false,false,true,true,true,true]) w) + (1:K) • ((word A N [false,false,false,true,true,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [false,false,true,false,true,true]) w) + (1:K) • ((word A N [false,false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,true,false,true,true]) w) + (1:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [false,false,true,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,false]) (T ((word A N []) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,false,true,true,true,true]) w)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [false,true,false,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,true,false,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(2:K) • ((word A N [false,false,true,true,false,false]) w) + (2:K) • ((word A N [false,true,false,true,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false]) w) + (2:K) • ((word A N [true,false,false,true,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,true,false,false]) w) + (1:K) • ((word A N [true,true,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [false,false,true,true,false,false]) w) + (2:K) • ((word A N [false,true,false,true,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false,false]) w) + (2:K) • ((word A N [false,true,true,false,false]) w) + (2:K) • ((word A N [true,false,false,true,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false,false]) w) + (2:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,true,false,false]) w) + (1:K) • ((word A N [true,true,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    exact r4
  have r5:(2:K) • ((word A N [false,false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,false,true,false,true]) w) + (2:K) • ((word A N [false,true,true,false,false,true]) w) + (2:K) • ((word A N [false,true,true,false,true]) w) + (2:K) • ((word A N [true,false,false,true,false,true]) w) + (2:K) • ((word A N [true,false,true,false,false,true]) w) + (2:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,true,false,true]) w) + (1:K) • ((word A N [true,true,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [false,false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,false,true,false,true]) w) + (2:K) • ((word A N [false,true,true,false,false,true]) w) + (2:K) • ((word A N [false,true,true,false,true]) w) + (2:K) • ((word A N [true,false,false,true,false,true]) w) + (2:K) • ((word A N [true,false,true,false,false,true]) w) + (2:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,true,true,false,true]) w) + (1:K) • ((word A N [true,true,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,false,true]) w)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [true,true,false,false,false,true]) w) + (1:K) • ((word A N [true,true,false,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [true,true,false,false,false,true]) w) + (1:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(1:K) • ((word A N [true,true,true,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [true,true,true,true,false]) w)=0:=by
    exact r7
  have r8:(2:K) • ((word A N [false,false,true,true,true,true]) w) + (2:K) • ((word A N [false,true,false,true,true,true]) w) + (2:K) • ((word A N [false,true,true,false,true,true]) w) + (2:K) • ((word A N [false,true,true,true,true]) w) + (2:K) • ((word A N [true,false,false,true,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true,true]) w) + (2:K) • ((word A N [true,false,true,true,true]) w) + (1:K) • ((word A N [true,true,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true,true]) w) + (2:K) • ((word A N [true,true,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(2:K) • ((word A N [false,false,true,true,true,true]) w) + (2:K) • ((word A N [false,true,false,true,true,true]) w) + (2:K) • ((word A N [false,true,true,false,true,true]) w) + (2:K) • ((word A N [false,true,true,true,true]) w) + (2:K) • ((word A N [true,false,false,true,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true,true]) w) + (2:K) • ((word A N [true,false,true,true,true]) w) + (1:K) • ((word A N [true,true,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true,true]) w) + (2:K) • ((word A N [true,true,false,false,true,true]) w)=0:=by
    exact r8
  have r9:(2:K) • ((word A N [false,false,false,true,true,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true,true,true]) w) + (2:K) • ((word A N [false,false,true,true,true,true]) w) + (1:K) • ((word A N [false,true,true,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true,true,true]) w) + (2:K) • ((word A N [false,true,false,false,true,true,true]) w) + (1:K) • ((word A N [true,false,true,true,true,true]) w) + (1:K) • ((word A N [true,false,false,true,true,true]) w) + (2:K) • ((word A N [true,false,false,false,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(2:K) • ((word A N [false,false,true,true,true,true]) w) + (1:K) • ((word A N [false,true,true,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true,true,true]) w) + (1:K) • ((word A N [true,false,true,true,true,true]) w) + (1:K) • ((word A N [true,false,false,true,true,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,true,true,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,true,true,true] (by decide))),(show (word A N [false,false,true,false,true,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,true,true,true] (by decide))),(show (word A N [false,true,false,false,true,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,true,true,true] (by decide))),(show (word A N [true,false,false,false,true,true,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,true,true,true] (by decide))),smul_zero,zero_add,add_zero] using r9
  have r10:(2:K) • ((word A N [false,false,false,true,false,true,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,true,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true,true]) w) + (1:K) • ((word A N [true,false,true,false,true,true]) w) + (1:K) • ((word A N [true,false,false,false,true,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(2:K) • ((word A N [false,false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,true,true]) w) + (1:K) • ((word A N [true,false,true,false,true,true]) w) + (1:K) • ((word A N [true,false,false,false,true,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,true,false,true,true] (by decide))),(show (word A N [false,false,true,false,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,true,false,false,true,true] (by decide))),(show (word A N [false,true,false,false,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [false,true,false,false,false,true,true] (by decide))),(show (word A N [true,false,false,false,false,true,true]) w=0 from congrArg (fun T:E=>T w) (long [true,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r10
  have r11:(1:K) • ((word A N [false,true,true,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [false,true,true,true,true,true]) w)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [true,true,false,false,true,true]) w) + (1:K) • ((word A N [true,true,false,false,false,true]) w) + (2:K) • ((word A N [true,true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [true,true,false,false,true,true]) w) + (1:K) • ((word A N [true,true,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r12
  have r13:(1:K) • ((word A N [true,true,false,false,true,false]) w) + (1:K) • ((word A N [true,true,false,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [true,true,false,false,true,false]) w) + (1:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r13
  have r14:(1:K) • ((word A N [true,true,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [true,true,true,true,true]) w)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [true,true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) w))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [true,true,true,true]) w)=0:=by
    exact r15
  have r16:(2:K) • ((word A N [false,false,false]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 0)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row16:(2:K) • ((word A N [false,false,false]) v)=0:=by
    exact r16
  have r17:(2:K) • ((word A N [false,true,true,true,false]) w) + (2:K) • ((word A N [true,false,true,true,false]) w) + (2:K) • ((word A N [true,true,false,true,false]) w) + (2:K) • ((word A N [true,true,true,false,false]) w) + (2:K) • ((word A N [true,true,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) w))) rel.R5
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [false,true,true,true,false]) w) + (2:K) • ((word A N [true,false,true,true,false]) w) + (2:K) • ((word A N [true,true,false,true,false]) w) + (2:K) • ((word A N [true,true,true,false,false]) w) + (2:K) • ((word A N [true,true,true,false]) w)=0:=by
    exact r17
  linear_combination (norm:=module) (-84:K) • row0 + (-168:K) • row1 + (42:K) • row2 + (-126:K) • row3 + (-15:K) • row4 + (-21:K) • row5 + (-42:K) • row6 + (15:K) • row7 + (-21:K) • row8 + (42:K) • row9 + (42:K) • row10 + (-42:K) • row11 + (84:K) • row12 + (30:K) • row13 + (21:K) • row14 + (10:K) • row15 + (-12:K) • row16 + (-3:K) • row17

theorem source_ANA_part12 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (12:K) • ((word A N [false,false,false,false,false]) w) + (4:K) • ((word A N [false,false,true,true,false]) w) + (4:K) • ((word A N [false,true,false,true,false]) w) + (4:K) • ((word A N [false,true,true,false,false]) w) + (2:K) • ((word A N [false,true,true,false]) w) + (4:K) • ((word A N [true,false,false,true,false]) w) + (4:K) • ((word A N [true,false,true,false,false]) w) + (2:K) • ((word A N [true,false,true,false]) w) + (6:K) • ((word A N [true,true,true,false]) w) + (2:K) • ((word A N [true,true,false,false]) w) + (3:K) • ((word A N [true,true,false,false,false]) w) + (-4:K) • ((word A N [false,false,false,true,false]) w) + (-4:K) • ((word A N [false,false,true,false,false]) w) + (-2:K) • ((word A N [false,false,true,false]) w) + (-2:K) • ((word A N [false,true,false,false]) w) + (-4:K) • ((word A N [false,true,false,false,false]) w) + (-2:K) • ((word A N [true,false,false,false]) w) + (-4:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false]) w) + (-1:K) • ((word A N [true,true,false,false,true]) w) + (-2:K) • ((word A N [true,true,false,false,false,false]) w) + (4:K) • ((word A N [false,true,true,true]) w) + (4:K) • ((word A N [true,false,true,true]) w) + (4:K) • ((word A N [true,true,false,true]) w) + (4:K) • ((word A N [true,true,true]) w) + (24:K) • ((word A N [false,true,true,true,false]) v) + (24:K) • ((word A N [true,false,true,true,false]) v) + (24:K) • ((word A N [true,true,false,true,false]) v) + (24:K) • ((word A N [true,true,true,false,false]) v) + (24:K) • ((word A N [true,true,true,false]) v)=0 := by
  have r0:(1:K) • ((word A N [false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [false,false,false,false,false]) w)=0:=by
    exact r0
  have r1:(2:K) • ((word A N [false,false,true,true,false]) w) + (2:K) • ((word A N [false,true,false,true,false]) w) + (2:K) • ((word A N [false,true,true,false,false]) w) + (2:K) • ((word A N [false,true,true,false]) w) + (2:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,true,false,false]) w) + (2:K) • ((word A N [true,false,true,false]) w) + (1:K) • ((word A N [true,true,true,false]) w) + (1:K) • ((word A N [true,true,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(2:K) • ((word A N [false,false,true,true,false]) w) + (2:K) • ((word A N [false,true,false,true,false]) w) + (2:K) • ((word A N [false,true,true,false,false]) w) + (2:K) • ((word A N [false,true,true,false]) w) + (2:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,true,false,false]) w) + (2:K) • ((word A N [true,false,true,false]) w) + (1:K) • ((word A N [true,true,true,false]) w) + (1:K) • ((word A N [true,true,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false]) w)=0:=by
    exact r1
  have r2:(2:K) • ((word A N [false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false]) w) + (1:K) • ((word A N [false,true,true,false]) w) + (1:K) • ((word A N [false,true,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false]) w) + (1:K) • ((word A N [true,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(2:K) • ((word A N [false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false]) w) + (1:K) • ((word A N [false,true,true,false]) w) + (1:K) • ((word A N [false,true,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false]) w) + (1:K) • ((word A N [true,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false]) w)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [false,false,true,false]) w) + (1:K) • ((word A N [false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,false,true,false]) w) + (1:K) • ((word A N [false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false]) w)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [true,true,false,false,true]) w) + (1:K) • ((word A N [true,true,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,true,false,false,true]) w) + (1:K) • ((word A N [true,true,false,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    exact r4
  have r5:(2:K) • ((word A N [false,true,true,true]) w) + (2:K) • ((word A N [true,false,true,true]) w) + (2:K) • ((word A N [true,true,false,true]) w) + (2:K) • ((word A N [true,true,true,false]) w) + (2:K) • ((word A N [true,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) w))) rel.R5
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [false,true,true,true]) w) + (2:K) • ((word A N [true,false,true,true]) w) + (2:K) • ((word A N [true,true,false,true]) w) + (2:K) • ((word A N [true,true,true,false]) w) + (2:K) • ((word A N [true,true,true]) w)=0:=by
    exact r5
  have r6:(2:K) • ((word A N [false,true,true,true,false]) v) + (2:K) • ((word A N [true,false,true,true,false]) v) + (2:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,true,false,false]) v) + (2:K) • ((word A N [true,true,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.R5
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(2:K) • ((word A N [false,true,true,true,false]) v) + (2:K) • ((word A N [true,false,true,true,false]) v) + (2:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,true,false,false]) v) + (2:K) • ((word A N [true,true,true,false]) v)=0:=by
    exact r6
  linear_combination (norm:=module) (8:K) • row0 + (2:K) • row1 + (-2:K) • row2 + (2:K) • row3 + (-1:K) • row4 + (2:K) • row5 + (12:K) • row6

end RankFiveQ1RepeatD2Cert
