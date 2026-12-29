import RankFiveQ1RepeatedScale

noncomputable section
namespace RankFiveQ1RepeatD2Cert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord RankFiveQ1RepeatedScale
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W

theorem source_ANA_part6 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (52:K) • ((word A N [true,true,true,false,false,true]) v) + (52:K) • ((word A N [true,true,true,false,false,false]) v) + (52:K) • ((word A N [true,true,true,true,false,false]) v) + (156:K) • ((word A N [true,true,true,true,false,true]) v) + (56:K) • ((word A N [false,false,true,true,true,false]) v) + (56:K) • ((word A N [false,true,false,true,true,false]) v) + (-24:K) • ((word A N [false,true,true,true,false]) v) + (56:K) • ((word A N [true,false,false,true,true,false]) v) + (-24:K) • ((word A N [true,false,true,true,false]) v) + (28:K) • ((word A N [true,true,false,true,false]) v) + (56:K) • ((word A N [true,true,false,false,true,false]) v) + (-272:K) • ((word A N [false,false,true,false,true,false]) v) + (-216:K) • ((word A N [false,true,false,false,true,false]) v) + (-216:K) • ((word A N [true,false,false,false,true,false]) v) + (-160:K) • ((word A N [false,false,false,true,true,false]) v) + (-160:K) • ((word A N [false,false,true,true,false]) v) + (-80:K) • ((word A N [false,true,false,true,false]) v) + (-80:K) • ((word A N [true,false,false,true,false]) v) + (-104:K) • ((word A N [false,false,true,true,true,true]) v) + (104:K) • ((word A N [false,false,true,true,false,true]) v) + (104:K) • ((word A N [false,true,false,true,false,true]) v) + (104:K) • ((word A N [false,true,true,false,false,true]) v) + (104:K) • ((word A N [false,true,true,false,true]) v) + (104:K) • ((word A N [true,false,false,true,false,true]) v) + (104:K) • ((word A N [true,false,true,false,false,true]) v) + (104:K) • ((word A N [true,false,true,false,true]) v) + (52:K) • ((word A N [true,true,true,false,true]) v) + (52:K) • ((word A N [true,true,false,false,true]) v) + (104:K) • ((word A N [true,true,false,false,false,true]) v) + (24:K) • ((word A N [false,false,false]) v) + (48:K) • ((word A N [false,false,false,false]) v) + (16:K) • ((word A N [false,false,false]) w) + (24:K) • ((word A N [false,false,true]) v) + (16:K) • ((word A N [false,true,false]) v) + (32:K) • ((word A N [false,false,false,true,true]) w) + (32:K) • ((word A N [false,false,true,false,true]) w) + (12:K) • ((word A N [false,false,true,true,false]) w) + (32:K) • ((word A N [false,false,true,true]) w) + (32:K) • ((word A N [false,true,false,false,true]) w) + (12:K) • ((word A N [false,true,false,true,false]) w) + (22:K) • ((word A N [false,true,false,true]) w) + (16:K) • ((word A N [false,true,true,true]) w) + (6:K) • ((word A N [false,true,true,false]) w) + (97:K) • ((word A N [false,true,true,false,false]) w) + (101:K) • ((word A N [false,false,false,true,false]) w) + (101:K) • ((word A N [false,false,false,false,false]) w) + (724:K) • ((word A N [false,false,false,false,false,false]) w) + (554:K) • ((word A N [false,false,false,false,true,false]) w) + (10:K) • ((word A N [true,false,true,true]) w) + (10:K) • ((word A N [true,false,false,true]) w) + (20:K) • ((word A N [true,false,false,false,true]) w) + (170:K) • ((word A N [false,false,false,true,false,false]) w) + (-210:K) • ((word A N [false,false,true,false,false,false]) w) + (170:K) • ((word A N [false,false,true,false,false]) w) + (85:K) • ((word A N [false,true,false,false,false]) w) + (170:K) • ((word A N [false,true,false,false,false,false]) w) + (85:K) • ((word A N [true,false,true,false,false]) w) + (85:K) • ((word A N [true,false,false,false,false]) w) + (170:K) • ((word A N [true,false,false,false,false,false]) w)=0 := by
  have r0:(1:K) • ((word A N [true,true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,true,false,false,false]) v) + (2:K) • ((word A N [true,true,true,false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,true]) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,true,true,false,false,true]) v) + (1:K) • ((word A N [true,true,true,false,false,false]) v)=0:=by
    simpa only [(show (word A N [true,true,true,false,false,false,false]) v=0 from congrArg (fun T:E=>T v) (long [true,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [true,true,true,true,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,true,true,true,false,false]) v)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [true,true,true,true,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,true,true,true,false,true]) v)=0:=by
    exact r2
  have r3:(2:K) • ((word A N [false,false,true,true,true,false]) v) + (2:K) • ((word A N [false,true,false,true,true,false]) v) + (2:K) • ((word A N [false,true,true,false,true,false]) v) + (2:K) • ((word A N [false,true,true,true,false]) v) + (2:K) • ((word A N [true,false,false,true,true,false]) v) + (2:K) • ((word A N [true,false,true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,true,false]) v) + (1:K) • ((word A N [true,true,true,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(2:K) • ((word A N [false,false,true,true,true,false]) v) + (2:K) • ((word A N [false,true,false,true,true,false]) v) + (2:K) • ((word A N [false,true,true,false,true,false]) v) + (2:K) • ((word A N [false,true,true,true,false]) v) + (2:K) • ((word A N [true,false,false,true,true,false]) v) + (2:K) • ((word A N [true,false,true,false,true,false]) v) + (2:K) • ((word A N [true,false,true,true,false]) v) + (1:K) • ((word A N [true,true,true,true,false]) v) + (1:K) • ((word A N [true,true,false,true,false]) v) + (2:K) • ((word A N [true,true,false,false,true,false]) v)=0:=by
    exact r3
  have r4:(2:K) • ((word A N [false,false,false,true,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,false,true,false]) v) + (2:K) • ((word A N [false,false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [false,false,true,false,true,false]) v) + (1:K) • ((word A N [false,true,true,false,true,false]) v) + (1:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,false,true,false]) v) + (1:K) • ((word A N [true,false,false,false,true,false]) v)=0:=by
    simpa only [(show (word A N [false,false,false,true,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,false,true,false,true,false] (by decide))),(show (word A N [false,false,true,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,false,true,false,false,true,false] (by decide))),(show (word A N [false,true,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [false,true,false,false,false,true,false] (by decide))),(show (word A N [true,false,false,false,false,true,false]) v=0 from congrArg (fun T:E=>T v) (long [true,false,false,false,false,true,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(2:K) • ((word A N [false,false,false,true,true,false]) v) + (2:K) • ((word A N [false,false,true,false,true,false]) v) + (2:K) • ((word A N [false,false,true,true,false]) v) + (1:K) • ((word A N [false,true,true,true,false]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) v))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(2:K) • ((word A N [false,false,false,true,true,false]) v) + (2:K) • ((word A N [false,false,true,false,true,false]) v) + (2:K) • ((word A N [false,false,true,true,false]) v) + (1:K) • ((word A N [false,true,true,true,false]) v) + (1:K) • ((word A N [false,true,false,true,false]) v) + (2:K) • ((word A N [false,true,false,false,true,false]) v) + (1:K) • ((word A N [true,false,true,true,false]) v) + (1:K) • ((word A N [true,false,false,true,false]) v) + (2:K) • ((word A N [true,false,false,false,true,false]) v)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [false,false,true,true,true,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,false]) (T ((word A N []) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,true,true,true,true]) v)=0:=by
    exact r6
  have r7:(2:K) • ((word A N [false,false,true,true,false,true]) v) + (2:K) • ((word A N [false,true,false,true,false,true]) v) + (2:K) • ((word A N [false,true,true,false,false,true]) v) + (2:K) • ((word A N [false,true,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) v))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [false,false,true,true,false,true]) v) + (2:K) • ((word A N [false,true,false,true,false,true]) v) + (2:K) • ((word A N [false,true,true,false,false,true]) v) + (2:K) • ((word A N [false,true,true,false,true]) v) + (2:K) • ((word A N [true,false,false,true,false,true]) v) + (2:K) • ((word A N [true,false,true,false,false,true]) v) + (2:K) • ((word A N [true,false,true,false,true]) v) + (1:K) • ((word A N [true,true,true,false,true]) v) + (1:K) • ((word A N [true,true,false,false,true]) v) + (2:K) • ((word A N [true,true,false,false,false,true]) v)=0:=by
    exact r7
  have r8:(1:K) • ((word A N [true,true,true,true,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false]) v))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [true,true,true,true,false]) v)=0:=by
    exact r8
  have r9:(2:K) • ((word A N [false,false,false]) v) + (4:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,true]) v) + (2:K) • ((word A N [false,true,false]) v)=0:=by
    have h:=congrArg (fun z:W=>(word A N [false]) z) (hy 1)
    simp [seedRows2,seedY2,word,letter,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,-smul_eq_zero] at h ⊢
    linear_combination (norm:=module) h
  have row9:(2:K) • ((word A N [false,false,false]) v) + (4:K) • ((word A N [false,false,false,false]) v) + (2:K) • ((word A N [false,false,false]) w) + (2:K) • ((word A N [false,false,true]) v) + (2:K) • ((word A N [false,true,false]) v)=0:=by
    exact r9
  have r10:(1:K) • ((word A N [false,false,true]) v) + (1:K) • ((word A N [false,false,false]) v) + (2:K) • ((word A N [false,false,false,false]) v)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) v))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [false,false,true]) v) + (1:K) • ((word A N [false,false,false]) v) + (2:K) • ((word A N [false,false,false,false]) v)=0:=by
    exact r10
  have r11:(2:K) • ((word A N [false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,true,false]) w) + (2:K) • ((word A N [false,false,true,true]) w) + (2:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,true,false]) w) + (2:K) • ((word A N [false,true,false,true]) w) + (1:K) • ((word A N [false,true,true,true]) w) + (1:K) • ((word A N [false,true,true,false]) w) + (2:K) • ((word A N [false,true,true,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(2:K) • ((word A N [false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,true,false]) w) + (2:K) • ((word A N [false,false,true,true]) w) + (2:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,true,false]) w) + (2:K) • ((word A N [false,true,false,true]) w) + (1:K) • ((word A N [false,true,true,true]) w) + (1:K) • ((word A N [false,true,true,false]) w) + (2:K) • ((word A N [false,true,true,false,false]) w)=0:=by
    exact r11
  have r12:(1:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(1:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    exact r13
  have r14:(1:K) • ((word A N [false,false,false,false,true,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,false]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(1:K) • ((word A N [false,false,false,false,true,false]) w)=0:=by
    exact r14
  have r15:(2:K) • ((word A N [false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,true]) w) + (1:K) • ((word A N [false,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true]) w) + (2:K) • ((word A N [false,true,false,false,true]) w) + (1:K) • ((word A N [true,false,true,true]) w) + (1:K) • ((word A N [true,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(2:K) • ((word A N [false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,true]) w) + (1:K) • ((word A N [false,true,true,true]) w) + (1:K) • ((word A N [false,true,false,true]) w) + (2:K) • ((word A N [false,true,false,false,true]) w) + (1:K) • ((word A N [true,false,true,true]) w) + (1:K) • ((word A N [true,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,true]) w)=0:=by
    exact r15
  have r16:(2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,true,true,false,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w) + (1:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,true,true,false,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w) + (1:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r16
  have r17:(1:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(1:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r17
  linear_combination (norm:=module) (52:K) • row0 + (52:K) • row1 + (156:K) • row2 + (28:K) • row3 + (-56:K) • row4 + (-80:K) • row5 + (-104:K) • row6 + (52:K) • row7 + (-28:K) • row8 + (8:K) • row9 + (8:K) • row10 + (6:K) • row11 + (101:K) • row12 + (902:K) • row13 + (554:K) • row14 + (10:K) • row15 + (85:K) • row16 + (-380:K) • row17

theorem source_ANA_part7 (A N:E)(rel:Relations A N 1 2)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (v w:W)(hy:∀i:Fin 6,seedRows2 A N 2 (2) v w i=0)
    (hTwo:(2:K)≠0):
    (-372:K) • ((word A N [false,false,false,true,false,false]) w) + (-724:K) • ((word A N [false,false,false,false,false,false]) w) + (-138:K) • ((word A N [false,false,true,false,false]) w) + (-157:K) • ((word A N [false,false,false,false,false]) w) + (110:K) • ((word A N [false,true,false,false,true]) w) + (-53:K) • ((word A N [false,true,false,false,false]) w) + (-106:K) • ((word A N [false,true,false,false,false,false]) w) + (-32:K) • ((word A N [false,false,true,false,true]) w) + (48:K) • ((word A N [false,false,false,false,true]) w) + (81:K) • ((word A N [false,false,false,true,true]) w) + (38:K) • ((word A N [false,false,false,false,true,false]) w) + (38:K) • ((word A N [false,false,false,true,false]) w) + (19:K) • ((word A N [false,false,true,true,false]) w) + (38:K) • ((word A N [false,false,true,false,false,false]) w) + (19:K) • ((word A N [false,true,false,true,false]) w) + (73:K) • ((word A N [true,false,false,false,true]) w) + (-53:K) • ((word A N [true,false,false,false,false]) w) + (-106:K) • ((word A N [true,false,false,false,false,false]) w) + (31:K) • ((word A N [true,false,false,true,false]) w) + (12:K) • ((word A N [true,false,false,true]) w) + (-14:K) • ((word A N [true,false,true,true]) w) + (6:K) • ((word A N [true,false,true,false]) w) + (12:K) • ((word A N [true,false,true,false,false]) w) + (-4:K) • ((word A N [true,true,false,true]) w) + (6:K) • ((word A N [true,true,false,false]) w) + (12:K) • ((word A N [true,true,false,false,false]) w) + (44:K) • ((word A N [true,true,false,false,false,false]) w) + (29:K) • ((word A N [false,false,true,true,true]) w) + (29:K) • ((word A N [false,true,false,true,true]) w) + (113:K) • ((word A N [false,true,true,false,true]) w) + (-20:K) • ((word A N [false,true,true,true]) w) + (-20:K) • ((word A N [true,false,false,true,true]) w) + (113:K) • ((word A N [true,false,true,false,true]) w) + (-10:K) • ((word A N [true,true,true,true]) w) + (-20:K) • ((word A N [true,true,false,false,true]) w) + (394:K) • ((word A N [false,false,false,false,true,true]) w) + (-336:K) • ((word A N [false,false,false,true,false,true]) w) + (134:K) • ((word A N [false,false,true,false,false,true]) w) + (364:K) • ((word A N [false,true,false,false,false,true]) w) + (266:K) • ((word A N [true,false,false,false,false,true]) w)=0 := by
  have r0:(1:K) • ((word A N [false,false,false,true,false,false]) w) + (1:K) • ((word A N [false,false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [false,false,false,true,false,false]) w) + (1:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,false]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  have r1:(1:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,true,false,false]) w) + (1:K) • ((word A N [false,false,false,false,false]) w) + (2:K) • ((word A N [false,false,false,false,false,false]) w)=0:=by
    exact r1
  have r2:(1:K) • ((word A N [false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    exact r2
  have r3:(1:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    exact r3
  have r4:(1:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,false,false,true]) w)=0:=by
    exact r5
  have r6:(1:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    exact r6
  have r7:(2:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(2:K) • ((word A N [false,false,false,false,true,false]) w) + (2:K) • ((word A N [false,false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,false,true,false]) w) + (1:K) • ((word A N [false,false,true,true,false]) w) + (1:K) • ((word A N [false,false,true,false,false]) w) + (2:K) • ((word A N [false,false,true,false,false,false]) w) + (1:K) • ((word A N [false,true,false,true,false]) w) + (1:K) • ((word A N [false,true,false,false,false]) w) + (2:K) • ((word A N [false,true,false,false,false,false]) w)=0:=by
    exact r7
  have r8:(1:K) • ((word A N [true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N []) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r8
  have r9:(2:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,true]) w) + (1:K) • ((word A N [true,false,true,true]) w) + (1:K) • ((word A N [true,false,true,false]) w) + (2:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,false,true]) w) + (1:K) • ((word A N [true,true,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N []) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row9:(2:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,true,false]) w) + (2:K) • ((word A N [true,false,false,true]) w) + (1:K) • ((word A N [true,false,true,true]) w) + (1:K) • ((word A N [true,false,true,false]) w) + (2:K) • ((word A N [true,false,true,false,false]) w) + (1:K) • ((word A N [true,true,false,true]) w) + (1:K) • ((word A N [true,true,false,false]) w) + (2:K) • ((word A N [true,true,false,false,false]) w)=0:=by
    exact r9
  have r10:(1:K) • ((word A N [true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row10:(1:K) • ((word A N [true,false,false,true,false]) w) + (1:K) • ((word A N [true,false,false,false,false]) w) + (2:K) • ((word A N [true,false,false,false,false,false]) w)=0:=by
    exact r10
  have r11:(1:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true]) (T ((word A N []) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row11:(1:K) • ((word A N [true,true,false,false,false,false]) w)=0:=by
    exact r11
  have r12:(2:K) • ((word A N [false,false,true,true,true]) w) + (2:K) • ((word A N [false,true,false,true,true]) w) + (2:K) • ((word A N [false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,true,true]) w) + (2:K) • ((word A N [true,false,false,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true]) w) + (2:K) • ((word A N [true,false,true,true]) w) + (1:K) • ((word A N [true,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true]) w) + (2:K) • ((word A N [true,true,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true]) w))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row12:(2:K) • ((word A N [false,false,true,true,true]) w) + (2:K) • ((word A N [false,true,false,true,true]) w) + (2:K) • ((word A N [false,true,true,false,true]) w) + (2:K) • ((word A N [false,true,true,true]) w) + (2:K) • ((word A N [true,false,false,true,true]) w) + (2:K) • ((word A N [true,false,true,false,true]) w) + (2:K) • ((word A N [true,false,true,true]) w) + (1:K) • ((word A N [true,true,true,true]) w) + (1:K) • ((word A N [true,true,false,true]) w) + (2:K) • ((word A N [true,true,false,false,true]) w)=0:=by
    exact r12
  have r13:(1:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) w))) rel.N4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row13:(1:K) • ((word A N [false,false,false,false,true,true]) w)=0:=by
    exact r13
  have r14:(2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,true,true,false,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row14:(2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (2:K) • ((word A N [false,false,true,false,true]) w) + (1:K) • ((word A N [false,true,true,false,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w) + (1:K) • ((word A N [true,false,true,false,true]) w) + (1:K) • ((word A N [true,false,false,false,true]) w) + (2:K) • ((word A N [true,false,false,false,false,true]) w)=0:=by
    exact r14
  have r15:(1:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,false,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row15:(1:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r15
  have r16:(1:K) • ((word A N [false,false,false,true,false,true]) w) + (1:K) • ((word A N [false,false,false,false,false,true]) w) + (2:K) • ((word A N [false,false,false,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,true]) w))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row16:(1:K) • ((word A N [false,false,false,true,false,true]) w) + (1:K) • ((word A N [false,false,false,false,false,true]) w)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,false,true]) w=0 from congrArg (fun T:E=>T w) (long [false,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r16
  have r17:(2:K) • ((word A N [false,false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true]) w))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row17:(2:K) • ((word A N [false,false,false,false,true,true]) w) + (2:K) • ((word A N [false,false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,false,true,true]) w) + (1:K) • ((word A N [false,false,true,true,true]) w) + (1:K) • ((word A N [false,false,true,false,true]) w) + (2:K) • ((word A N [false,false,true,false,false,true]) w) + (1:K) • ((word A N [false,true,false,true,true]) w) + (1:K) • ((word A N [false,true,false,false,true]) w) + (2:K) • ((word A N [false,true,false,false,false,true]) w)=0:=by
    exact r17
  linear_combination (norm:=module) (-410:K) • row0 + (-157:K) • row1 + (-72:K) • row2 + (-347:K) • row3 + (1658:K) • row4 + (412:K) • row5 + (-17:K) • row6 + (19:K) • row7 + (-72:K) • row8 + (6:K) • row9 + (19:K) • row10 + (44:K) • row11 + (-10:K) • row12 + (296:K) • row13 + (133:K) • row14 + (-230:K) • row15 + (-700:K) • row16 + (49:K) • row17

end RankFiveQ1RepeatD2Cert
