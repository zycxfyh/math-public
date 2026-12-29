import P036F3EpsilonProjectedSeeds
import P10NativeFeature
/- UNCOMPILED joint-word nilpotence from the two pointwise kernels.
   Uses native RankFiveQ1DoubleWord word language, not a new DSL. -/
namespace P036F3Epsilon
open P036F3PointwiseCert P036F3PointwiseSound RankFiveQ1DoubleWord

section Ring
variable {R:Type*}[Ring R]

theorem move_pow_signed (A J:R) (h:J*A=A*J ∨ J*A= -(A*J)) (n:Nat):
    J*A^n=A^n*J ∨ J*A^n= -(A^n*J):=by
  induction n with
  | zero=>left; simp
  | succ n ih=>
    rw [pow_succ,←mul_assoc]
    rcases ih with hn|hn
    · rw [hn,mul_assoc]
      rcases h with hp|hm
      · left; rw [hp,←mul_assoc,←pow_succ]
      · right; rw [hm,mul_neg,←mul_assoc,←pow_succ]
    · rw [hn,neg_mul,mul_assoc]
      rcases h with hp|hm
      · right; rw [hp,←mul_assoc,←pow_succ]
      · left; rw [hm,mul_neg,neg_neg,←mul_assoc,←pow_succ]

theorem normal_word_signed (A J:R) (h:J*A=A*J ∨ J*A= -(A*J)) (l:List Bool):
    ∃a b:Nat,a+b=l.length ∧
      (word A J l=A^a*J^b ∨ word A J l= -(A^a*J^b)):=by
  induction l with
  | nil=>exact ⟨0,0,by simp,Or.inl (by simp [word])⟩
  | cons z l ih=>
    obtain ⟨a,b,hab,hn⟩:=ih
    cases z
    · refine ⟨a,b+1,by simp only [List.length_cons]; omega,?_⟩
      simp only [word,letter,Bool.false_eq_true,if_false]
      rcases move_pow_signed A J h a with hm|hm
      · rcases hn with h1|h1
        · left; rw [h1,←mul_assoc,hm,mul_assoc,pow_succ']
        · right; rw [h1,mul_neg,←mul_assoc,hm,mul_assoc,pow_succ']
      · rcases hn with h1|h1
        · right; rw [h1,←mul_assoc,hm,neg_mul,mul_assoc,pow_succ']
        · left; rw [h1,mul_neg,←mul_assoc,hm,neg_mul,neg_neg,mul_assoc,pow_succ']
    · refine ⟨a+1,b,by simp only [List.length_cons]; omega,?_⟩
      simp only [word,letter,if_true]
      rcases hn with h1|h1
      · rw [h1,←mul_assoc,←pow_succ']; exact Or.inl rfl
      · rw [h1,mul_neg,←mul_assoc,←pow_succ']; exact Or.inr rfl

theorem word_comm_normal (A J:R) (h:J*A=A*J) (l:List Bool):
    ∃a b:Nat,a+b=l.length ∧ word A J l=A^a*J^b:=by
  induction l with
  | nil=>exact ⟨0,0,by simp,by simp [word]⟩
  | cons z l ih=>
    obtain ⟨a,b,hab,hn⟩:=ih
    have hc:Commute J A:=h
    cases z
    · refine ⟨a,b+1,by simp only [List.length_cons]; omega,?_⟩
      simp only [word,letter,Bool.false_eq_true,if_false,hn]
      rw [←mul_assoc,show J*A^a=A^a*J from hc.pow_right a,mul_assoc,pow_succ']
    · refine ⟨a+1,b,by simp only [List.length_cons]; omega,?_⟩
      simp only [word,letter,if_true,hn]
      rw [←mul_assoc,←pow_succ']

theorem word_intertwine (M A J U V:R) (ha:M*A=U*M) (hj:M*J=V*M) (l:List Bool):
    M*word A J l=word U V l*M:=by
  induction l with
  | nil=>simp [word]
  | cons b l ih=>
    cases b <;> simp only [word,letter,if_true,Bool.false_eq_true,if_false]
    · rw [←mul_assoc,hj,mul_assoc,ih,←mul_assoc]
    · rw [←mul_assoc,ha,mul_assoc,ih,←mul_assoc]

theorem word_into_kernel [Algebra F R] (M A J U V:R)
    (ha:M*A=U*M) (hj:M*J=V*M) (hc:V*U=U*V) (hA:A^4=0) (hJ:J^3=0)
    (l:List Bool) (hlen:6≤l.length):M*word A J l=0:=by
  obtain ⟨a,b,hab,hn⟩:=word_comm_normal U V hc l
  have hU:U^4*M=0:=by rw [←inter_pow M A U ha 4,hA,mul_zero]
  have hV:V^3*M=0:=by rw [←inter_pow M J V hj 3,hJ,mul_zero]
  rw [word_intertwine M A J U V ha hj,hn]
  by_cases h:a≥4
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
    have hh:Commute U V:=hc.symm
    rw [show U^(4+k)*V^b=V^b*U^(k+4) from
      by rw [Nat.add_comm 4 k]; exact (hh.pow_pow _ _).eq,
      pow_add, mul_assoc, mul_assoc,hU,mul_zero,mul_zero]
  · have h':b≥3:=by omega
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h'
    rw [Nat.add_comm 3 k,pow_add,mul_assoc,mul_assoc,hV,mul_zero,mul_zero]

theorem anti_word_zero (A J:R) (h:J*A= -(A*J)) (hA:A^4=0) (hJ:J^3=0)
    (l:List Bool) (hlen:6≤l.length):word A J l=0:=by
  obtain ⟨a,b,hab,hn⟩:=normal_word_signed A J (Or.inr h) l
  have hp:A^a*J^b=0:=by
    by_cases ha:a≥4
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le ha
      rw [pow_add,hA,zero_mul,zero_mul]
    · have hb:b≥3:=by omega
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hb
      rw [pow_add,hJ,zero_mul,mul_zero]
  rcases hn with h|h
  · rw [h,hp]
  · rw [h,hp,neg_zero]
end Ring

section Module
variable {W:Type*}[AddCommGroup W][Module F W]
local notation "Ew"=>Module.End F W

theorem restrict_word (K:Submodule F W) (A J:Ew)
    (hA:∀x∈K,A x∈K) (hJ:∀x∈K,J x∈K) (l:List Bool) (x:K):
    ((word (restricted K A hA) (restricted K J hJ) l x:K):W)=word A J l x:=by
  induction l generalizing x with
  | nil=>simp [word]
  | cons b l ih=>
    cases b <;> simp [word,letter,Module.End.mul_apply,ih,restricted_apply]

-- A kernel-local anticommutation theorem plus two commuting quotient
-- intertwiners gives a concrete length12 global bound.
theorem joint_from_two_kernels (A J Mp Mm Up Vp Um Vm:Ew)
    (hAp:Mp*A=Up*Mp) (hJp:Mp*J=Vp*Mp) (hCp:Vp*Up=Up*Vp)
    (hAm:Mm*A=Um*Mm) (hJm:Mm*J=Vm*Mm) (hCm:Vm*Um=Um*Vm)
    (hA4:A^4=0) (hJ3:J^3=0)
    (hAnti:∀x∈LinearMap.ker Mp⊓LinearMap.ker Mm,J (A x)= -(A (J x))):
    ∀l:List Bool,12≤l.length→word A J l=0:=by
  let K:Submodule F W:=LinearMap.ker Mp⊓LinearMap.ker Mm
  have ha:∀x∈K,A x∈K:=stable_common Mp Mm A Up Um hAp hAm
  have hj:∀x∈K,J x∈K:=stable_common Mp Mm J Vp Vm hJp hJm
  let Ak:=restricted K A ha
  let Jk:=restricted K J hj
  have hkAnti:Jk*Ak= -(Ak*Jk):=by
    ext x
    simpa [Ak,Jk,Module.End.mul_apply] using hAnti x x.property
  have hkA:Ak^4=0:=by
    ext x
    have hh:=LinearMap.congr_fun hA4 (x:W)
    simpa [Ak,pow_succ',Module.End.mul_apply,Module.End.one_apply] using hh
  have hkJ:Jk^3=0:=by
    ext x
    have hh:=LinearMap.congr_fun hJ3 (x:W)
    simpa [Jk,pow_succ',Module.End.mul_apply,Module.End.one_apply] using hh
  intro l hl
  let l0:=l.take 6
  let l1:=l.drop 6
  have h0:6≤l0.length:=by simp [l0,List.length_take];omega
  have h1:6≤l1.length:=by simp [l1,List.length_drop];omega
  have hP:=word_into_kernel Mp A J Up Vp hAp hJp hCp hA4 hJ3 l1 h1
  have hM:=word_into_kernel Mm A J Um Vm hAm hJm hCm hA4 hJ3 l1 h1
  have hK:=anti_word_zero Ak Jk hkAnti hkA hkJ l0 h0
  apply LinearMap.ext
  intro x
  let y:K:=⟨word A J l1 x,into_common Mp Mm _ hP hM x⟩
  have hh:=LinearMap.congr_fun hK y
  have he:=congrArg (fun z:K=>(z:W)) hh
  rw [restrict_word K A J ha hj l0 y] at he
  rw [←List.take_append_drop 6 l,word_append,Module.End.mul_apply]
  simpa [l0,l1,y] using he

end Module
end P036F3Epsilon
