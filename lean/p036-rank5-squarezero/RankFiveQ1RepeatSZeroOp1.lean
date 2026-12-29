import RankFiveQ1RepeatedLongWords

noncomputable section
namespace RankFiveQ1RepeatSZeroCert
open RankFiveQ1RepeatedFullFacts RankFiveQ1DoubleWord
variable {K W:Type*} [Field K] [AddCommGroup W] [Module K W]
local notation "E" => Module.End K W
theorem op_AAAA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):word A N [true,true,true,true]=0 := by
  apply LinearMap.ext
  intro x
  have r0:(1:K) • ((word A N [true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N []) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,true,true,true]) x)=0:=by
    exact r0
  change (word A N [true,true,true,true]) x=0
  linear_combination (norm:=module) (1:K) • row0

#print axioms op_AAAA

theorem op_AAANA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):word A N [true,true,true,false,true]=0 := by
  apply LinearMap.ext
  intro x
  have r0:(2:K) • ((word A N [false,false,true,true,false,true]) x) + (2:K) • ((word A N [false,true,false,true,false,true]) x) + (2:K) • ((word A N [false,true,true,false,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true]) x) + (1:K) • ((word A N [true,true,true,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true]) x))) rel.R4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [false,false,true,true,false,true]) x) + (2:K) • ((word A N [false,true,false,true,false,true]) x) + (2:K) • ((word A N [false,true,true,false,false,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true]) x) + (1:K) • ((word A N [true,true,true,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    exact r0
  have r1:(2:K) • ((word A N [false,false,false,false,true,false,true]) x) + (2:K) • ((word A N [false,false,false,true,false,false,true]) x) + (1:K) • ((word A N [false,false,true,true,false,true]) x) + (2:K) • ((word A N [false,false,true,false,false,false,true]) x) + (1:K) • ((word A N [false,true,false,true,false,true]) x) + (2:K) • ((word A N [false,true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [false,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,true,true,false,true]) x) + (1:K) • ((word A N [false,true,false,true,false,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,true,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,true,false,true] (by decide))),(show (word A N [false,false,false,true,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,true,false,false,true] (by decide))),(show (word A N [false,false,true,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,true,false,false,false,true] (by decide))),(show (word A N [false,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [false,true,true,false,false,true]) x) + (2:K) • ((word A N [false,true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true,true]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,true,true,false,false,true]) x)=0:=by
    simpa only [(show (word A N [false,true,true,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [false,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(1:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,false,false,true,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false,true]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,false,true,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,true,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(1:K) • ((word A N [true,true,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r5
  change (word A N [true,true,true,false,true]) x=0
  linear_combination (norm:=module) (1:K) • row0 + (-2:K) • row1 + (-2:K) • row2 + (-2:K) • row3 + (-2:K) • row4 + (-2:K) • row5

#print axioms op_AAANA

theorem op_AANAA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):word A N [true,true,false,true,true]=0 := by
  apply LinearMap.ext
  intro x
  have r0:(2:K) • ((word A N [true,false,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,true,true,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,true,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [true,false,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,true,false,true]) x) + (1:K) • ((word A N [true,false,true,true,true]) x) + (2:K) • ((word A N [true,false,true,false,false,true]) x) + (1:K) • ((word A N [true,true,false,true,true]) x) + (2:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [true,false,false,true,false,true]) x) + (2:K) • ((word A N [true,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true]) (T ((word A N [false,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [true,false,false,true,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [true,false,true,false,false,true]) x) + (2:K) • ((word A N [true,false,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false,true]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [true,false,true,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,false,true,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,false,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(1:K) • ((word A N [true,true,false,false,false,true]) x) + (2:K) • ((word A N [true,true,false,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,false]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [true,true,false,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,true,false,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,false,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(2:K) • ((word A N [false,false,false,true,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true,true]) x) + (1:K) • ((word A N [false,true,true,true,true]) x) + (2:K) • ((word A N [false,true,false,false,true,true]) x) + (1:K) • ((word A N [true,false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(2:K) • ((word A N [false,false,false,true,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true,true]) x) + (1:K) • ((word A N [false,true,true,true,true]) x) + (2:K) • ((word A N [false,true,false,false,true,true]) x) + (1:K) • ((word A N [true,false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    exact r4
  have r5:(1:K) • ((word A N [false,false,false,true,true,true]) x) + (2:K) • ((word A N [false,false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,false,false,true,true,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r5
  have r6:(1:K) • ((word A N [false,false,true,false,true,true]) x) + (2:K) • ((word A N [false,false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row6:(1:K) • ((word A N [false,false,true,false,true,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r6
  have r7:(1:K) • ((word A N [false,true,false,false,true,true]) x) + (2:K) • ((word A N [false,true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row7:(1:K) • ((word A N [false,true,false,false,true,true]) x)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r7
  have r8:(1:K) • ((word A N [false,true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row8:(1:K) • ((word A N [false,true,true,true,true]) x)=0:=by
    exact r8
  change (word A N [true,true,false,true,true]) x=0
  linear_combination (norm:=module) (1:K) • row0 + (-2:K) • row1 + (-2:K) • row2 + (-2:K) • row3 + (-1:K) • row4 + (2:K) • row5 + (2:K) • row6 + (2:K) • row7 + (1:K) • row8

#print axioms op_AANAA

theorem op_ANAAA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):word A N [true,false,true,true,true]=0 := by
  apply LinearMap.ext
  intro x
  have r0:(2:K) • ((word A N [false,false,false,true,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true,true]) x) + (1:K) • ((word A N [false,true,true,true,true]) x) + (2:K) • ((word A N [false,true,false,false,true,true]) x) + (1:K) • ((word A N [true,false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [true,true]) x))) rel.R3
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(2:K) • ((word A N [false,false,false,true,true,true]) x) + (2:K) • ((word A N [false,false,true,false,true,true]) x) + (1:K) • ((word A N [false,true,true,true,true]) x) + (2:K) • ((word A N [false,true,false,false,true,true]) x) + (1:K) • ((word A N [true,false,true,true,true]) x) + (2:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    exact r0
  have r1:(1:K) • ((word A N [false,false,false,true,true,true]) x) + (2:K) • ((word A N [false,false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N [true,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row1:(1:K) • ((word A N [false,false,false,true,true,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r1
  have r2:(1:K) • ((word A N [false,false,true,false,true,true]) x) + (2:K) • ((word A N [false,false,false,false,false,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N []) (T ((word A N [false,true,true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row2:(1:K) • ((word A N [false,false,true,false,true,true]) x)=0:=by
    simpa only [(show (word A N [false,false,false,false,false,true,true]) x=0 from congrArg (fun T:E=>T x) (long [false,false,false,false,false,true,true] (by decide))),smul_zero,zero_add,add_zero] using r2
  have r3:(1:K) • ((word A N [false,true,false,false,true,true]) x) + (2:K) • ((word A N [false,true,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false,true]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row3:(1:K) • ((word A N [false,true,false,false,true,true]) x)=0:=by
    simpa only [(show (word A N [false,true,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [false,true,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r3
  have r4:(1:K) • ((word A N [true,false,false,false,true,true]) x) + (2:K) • ((word A N [true,false,false,false,false,false,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,false]) (T ((word A N [true]) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row4:(1:K) • ((word A N [true,false,false,false,true,true]) x)=0:=by
    simpa only [(show (word A N [true,false,false,false,false,false,true]) x=0 from congrArg (fun T:E=>T x) (long [true,false,false,false,false,false,true] (by decide))),smul_zero,zero_add,add_zero] using r4
  have r5:(1:K) • ((word A N [false,true,true,true,true]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [false]) (T ((word A N []) x))) rel.A4
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row5:(1:K) • ((word A N [false,true,true,true,true]) x)=0:=by
    exact r5
  change (word A N [true,false,true,true,true]) x=0
  linear_combination (norm:=module) (1:K) • row0 + (-2:K) • row1 + (-2:K) • row2 + (-2:K) • row3 + (-2:K) • row4 + (-1:K) • row5

#print axioms op_ANAAA

theorem op_AAANNA (A N:E)(rel:Relations A N 0 0)
    (long:∀l:List Bool,7≤l.length→word A N l=0)
    (hTwo:(2:K)≠0):word A N [true,true,true,false,false,true]=0 := by
  apply LinearMap.ext
  intro x
  have r0:(1:K) • ((word A N [true,true,true,false,false,true]) x) + (2:K) • ((word A N [true,true,true,false,false,false,false]) x)=0:=by
    have h:=congrArg (fun T:E=>(word A N [true,true,true]) (T ((word A N []) x))) rel.R2
    simp only [word,letter,ite_true,ite_false,Bool.false_eq_true,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,map_add,map_smul,map_zero,smul_zero,zero_smul,add_zero,zero_add] at h ⊢
    linear_combination (norm:=module) h
  have row0:(1:K) • ((word A N [true,true,true,false,false,true]) x)=0:=by
    simpa only [(show (word A N [true,true,true,false,false,false,false]) x=0 from congrArg (fun T:E=>T x) (long [true,true,true,false,false,false,false] (by decide))),smul_zero,zero_add,add_zero] using r0
  change (word A N [true,true,true,false,false,true]) x=0
  linear_combination (norm:=module) (1:K) • row0

#print axioms op_AAANNA

end RankFiveQ1RepeatSZeroCert
