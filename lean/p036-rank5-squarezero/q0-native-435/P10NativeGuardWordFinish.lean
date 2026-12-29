import P10NativeFeature

/-! UNCOMPILED. Thin consumer of arbitrary-gap operator/seed lemmas.
Uses the existing exact word/count decomposition, no new enumeration. -/
noncomputable section
namespace P10NativeGuardWordFinish
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

theorem first_true(l:List Bool)(h:0<l.count true):
    ∃k:ℕ,∃r:List Bool,l=List.replicate k false++true::r:=by
  induction l with
  | nil=>simp at h
  | cons b l ih=>
    cases b
    · have hh:0<l.count true:=by simpa using h
      obtain ⟨k,r,hr⟩:=ih hh
      refine ⟨k+1,r,?_⟩
      rw [hr,List.replicate_succ]
      rfl
    · exact ⟨0,l,by simp⟩

theorem three_decomp(l:List Bool)(h:3≤l.count true):
    ∃k i j:ℕ,∃r:List Bool,
      l=List.replicate k false++true::(List.replicate i false++true::(List.replicate j false++true::r)):=by
  obtain ⟨k,r,hr⟩:=first_true l (by omega)
  have h2:2≤r.count true:=by rw [hr] at h;simp [List.count_append,List.count_replicate] at h;omega
  obtain ⟨i,s,hs⟩:=first_true r (by omega)
  have hc:r.count true=s.count true+1:=by rw [hs];simp [List.count_append,List.count_replicate]
  have h1:1≤s.count true:=by omega
  obtain ⟨j,t,ht⟩:=first_true s (by omega)
  exact ⟨k,i,j,t,by rw [hr,hs,ht]⟩

theorem two_last_decomp(l:List Bool)(h:2≤l.count true):
    ∃r:List Bool,∃i j:ℕ,
      l=r++[true]++List.replicate i false++[true]++List.replicate j false:=by
  have hR:2≤l.reverse.count true:=by simpa using h
  obtain ⟨j,t,ht⟩:=first_true l.reverse (by omega)
  have hc:l.reverse.count true=t.count true+1:=by rw [ht];simp [List.count_append,List.count_replicate]
  have h1:1≤t.count true:=by omega
  obtain ⟨i,s,hs⟩:=first_true t (by omega)
  have he:l.reverse=List.replicate j false++true::(List.replicate i false++true::s):=by rw [ht,hs]
  refine ⟨s.reverse,i,j,?_⟩
  have hh:=congrArg List.reverse he
  simpa [List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc] using hh

theorem word_false(A T:E)(i:ℕ):word A T (List.replicate i false)=T^i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [List.replicate_succ,word,ih,pow_succ'];rfl


def BothGuards(A T:E)(w:W):Prop:=
  (∀l:List Bool,3≤l.count true→word A T l=0)∧Nil A T 2 w

theorem guards_of_gaps(A T:E)(w:W)
    (hop:∀i j:Nat,A*T^i*A*T^j*A=0)
    (hs:∀i j:Nat,(A*T^i*A*T^j) w=0):BothGuards A T w:=by
  constructor
  · intro l hl
    obtain ⟨k,i,j,r,hr⟩:=three_decomp l hl
    have he:word A T l=T^k*(A*T^i*A*T^j*A)*word A T r:=by
      rw [hr]
      simp only [word_append,word_false,word,letter,if_true]
      simp only [mul_assoc]
    rw [he,hop,mul_zero,zero_mul]
  · intro l hl
    obtain ⟨r,i,j,hr⟩:=two_last_decomp l hl
    have he:word A T l=word A T r*(A*T^i*A*T^j):=by
      rw [hr]
      simp only [word_append,word_false,word,letter,if_true,mul_one,mul_assoc]
    rw [he,Module.End.mul_apply,hs,map_zero]

theorem guards_shift(A T:E)(w:W)(c:K)(h:BothGuards A T w):
    BothGuards A (T+c • A) w:=⟨word_guard_shift A T c h.1,nil_shift A T c 2 w h.2⟩

/-- Translate a scalar shift T=N+bI. Unlike recentering by A, this
does not consume an A count, and so preserves both exact guards. -/
theorem nil_scalar_shift(A N:E)(b:K)(i:Nat)(x:W)(h:Nil A N i x):
    Nil A (N+b • 1) i x:=by
  have hStable:∀i z,Nil A N i z→Nil A N i ((N+b • 1) z):=by
    intro k z hz
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply]
    exact nil_add A N k _ _ (nil_B A N k z hz) (nil_smul A N k b z hz)
  have hw:∀l:List Bool,Nil A N (i-l.count true) (word A (N+b • 1) l x):=by
    intro l
    induction l with
    | nil=>simpa [word] using h
    | cons flag l ih=>
      cases flag
      · change Nil A N (i-(false::l).count true) ((N+b • 1) (word A (N+b • 1) l x))
        have he:(false::l).count true=l.count true:=by simp
        rw [he]
        exact hStable _ _ ih
      · change Nil A N (i-(true::l).count true) (A (word A (N+b • 1) l x))
        have he:(true::l).count true=l.count true+1:=by simp
        rw [he]
        cases hk:i-l.count true with
        | zero=>
          have hz:=nil_zero_index A N _ (hk ▸ ih)
          rw [hz,map_zero];exact nil_zero A N _
        | succ j=>
          have he':i-(l.count true+1)=j:=by omega
          rw [he']
          exact nil_A A N j _ (hk ▸ ih)
  intro l hl
  have hh:=hw l
  rw [Nat.sub_eq_zero_of_le hl] at hh
  exact nil_zero_index A N _ hh

theorem guard_scalar_shift(A N:E)(w:W)(b:K)(h:BothGuards A N w):
    BothGuards A (N+b • 1) w:=by
  constructor
  · intro l hl
    ext x
    have hn:Nil A N 3 x:=by intro t ht;rw [h.1 t ht,LinearMap.zero_apply]
    exact nil_scalar_shift A N b 3 x hn l hl
  · exact nil_scalar_shift A N b 2 w h.2

/-- A genuine length-three operator bound plus A²w=0 gives the
count-A guards; the only length-two word with two true letters is AA. -/
theorem length_three_guards(A N:E)(w:W)
    (h:∀l:List Bool,3≤l.length→word A N l=0)(hw:(A^2) w=0):BothGuards A N w:=by
  constructor
  · intro l hl
    exact h l (hl.trans List.count_le_length)
  · intro l hl
    by_cases hk:3≤l.length
    · rw [h l hk,LinearMap.zero_apply]
    · rcases l with _|⟨a,l⟩
      · simp at hl
      rcases l with _|⟨b,l⟩
      · cases a <;> simp at hl
      cases l with
      | nil=>
        cases a <;> cases b <;> simp at hl
        simpa [word,letter,pow_two,Module.End.mul_apply] using hw
      | cons c l=>simp at hk

#print axioms guards_of_gaps
#print axioms guard_scalar_shift
#print axioms length_three_guards
end P10NativeGuardWordFinish
