import RankFiveQ1RepeatedTransport
import RankFiveQ1MinDistinctStructure

noncomputable section
namespace RankFiveQ1MinSingleRoot
open RankFiveAffineRelation RankFiveQ1DoubleWord RankFiveQ1ShiftWords RankFiveQ1RepeatedTransport
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E" => Module.End K W

theorem right_nil_word (A J:E)(hJA:J*A=0)(hJJ:J*J=0)(l:List Bool):
    word A J l=0 ∨ ∃b:Bool,word A J l=A^(l.count true)*(if b then J else 1):=by
  induction l with
  |nil=>right; exact ⟨false,by simp [word]⟩
  |cons i l ih=>
    rcases ih with hz|⟨b,hb⟩
    · left;cases i <;> simp [word,letter,hz]
    · cases i
      · change J*word A J l=0∨_
        rw [hb]
        by_cases h:l.count true=0
        · rw [h,pow_zero,one_mul]
          cases b
          · right;exact ⟨true,by simp [word,letter,h,hb]⟩
          · left;simpa using hJJ
        · left
          have hj:J*(A^(l.count true))=0:=by
            obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero h
            rw [hk,pow_succ',←mul_assoc,hJA,zero_mul]
          rw [←mul_assoc,hj,zero_mul]
      · right;refine ⟨b,?_⟩
        change A*word A J l=A^((true::l).count true)*(if b then J else 1)
        rw [hb,show (true::l).count true=l.count true+1 from by simp,pow_succ',mul_assoc]

/-- Single actual eigenvalue for a chosen distinct-root tail (the
second chosen root does not occur). Dimension-independent. -/
theorem one_actual_root_words (A B J C:E)(ε r s:K)(hrs:r≠s)
    (hB:B=r • 1+J)(hJA:J*A=0)(hJJ:J*J=0)
    (hAK:∀x,J x=0→A (A x)=0)
    (hC:C=(r-s) • A+A*J)
    (v w:W)(hv:J v=0)(hw:J w=-A v)
    (h2:(r-s) • J (B w+(ε-1) • w+(2:K) • A v)+
      C ((2:K) • B v-v+w)+A (A v)=0):
    (∀l:List Bool,3≤l.count true→word A B l=0)∧
    (∀l:List Bool,2≤l.count true→word A B l w=0):=by
  have hδ:r-s≠0:=sub_ne_zero.mpr hrs
  have hj(x:W):J (A x)=0:=congrArg (fun f:E=>f x) hJA
  have hjj(x:W):J (J x)=0:=congrArg (fun f:E=>f x) hJJ
  have hAv:A (A v)=0:=hAK v hv
  have hA3(x:W):A (A (A x))=0:=hAK (A x) (hj x)
  have hAJw:A (J w)=0:=by rw [hw,map_neg,hAv,neg_zero]
  have hBv:B v=r • v:=by rw [hB];change r • v+J v=r • v;rw [hv,add_zero]
  have hJBw:J (B w)=r • J w:=by rw [hB];change J (r • w+J w)=_;rw [map_add,map_smul,hjj,add_zero]
  have hCwv:C ((2:K) • B v-v+w)=(r-s) • ((2*r-1) • A v+A w):=by
    rw [hC,hBv]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,map_add,map_sub,map_smul,hv,map_zero,smul_zero,zero_sub,zero_add,hAJw,add_zero]
    module
  rw [map_add,map_add,map_smul,map_smul,hJBw,hj,smul_zero,add_zero,hw,hCwv,hAv,add_zero] at h2
  have hlin:(r-s) • (A w+(r-ε) • A v)=0:=by linear_combination (norm:=module) h2
  have haw:A w=(ε-r) • A v:=by
    have hh: A w+(r-ε) • A v=0:=(smul_eq_zero.mp hlin).resolve_left hδ
    linear_combination (norm:=module) hh
  have h2w:A (A w)=0:=by rw [haw,map_smul,hAv,smul_zero]
  have h3:A^3=0:=by ext x;simpa [pow_succ,Module.End.mul_apply] using hA3 x
  have op(l:List Bool)(hl:3≤l.count true):word A J l=0:=by
    rcases right_nil_word A J hJA hJJ l with h|⟨b,h⟩
    · exact h
    · obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hl
      rw [h,hk,pow_add,h3,zero_mul,zero_mul]
  have seed(l:List Bool)(hl:2≤l.count true):word A J l w=0:=by
    rcases right_nil_word A J hJA hJJ l with h|⟨b,h⟩
    · rw [h,LinearMap.zero_apply]
    · obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hl
      rw [h,hk,add_comm 2 k,pow_add]
      cases b
      · change (A^k) ((A^2) w)=0
        rw [pow_two,Module.End.mul_apply,h2w,map_zero]
      · change (A^k) ((A^2) (J w))=0
        rw [pow_two,Module.End.mul_apply,hAJw,map_zero,map_zero]
  exact ⟨shifted_word_zero A J B r hB 3 op,shifted_seed_zero A J B r hB w 2 seed⟩

#print axioms right_nil_word
#print axioms one_actual_root_words
end RankFiveQ1MinSingleRoot