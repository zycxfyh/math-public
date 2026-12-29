import P10NativeFormalCancellation
import P10NativeGuardRepeatedEps
import Mathlib.Tactic.NoncommRing

/-! UNCOMPILED direct repeated-half proof. Exact word-length descent
from five to three, using the real monogenic generator seeds. -/
noncomputable section
namespace P10NativeGuardRepeatedHalf
open RankFiveQ1DoubleWord RankFiveQ1FeatureLift
open P10NativeFormalCancellation P10NativeGuardRepeatedEps
variable {K W:Type*}[Field K][AddCommGroup W][Module K W]
local notation "E"=>Module.End K W

structure HalfRing(A N:E):Prop where
  n3:N^3=0
  nan:N*A*N=-(A*N^2)
  a2n:A^2*N=0
  n2a2:N^2*A^2=0
  na3:N*A^3=-(A*N*A^2)
  a4:A^4=0

theorem half_aux(A N:E)(h:HalfRing A N):
    N*A*N^2=0 ∧ N^2*A*N=0 ∧ A*N*A*N=0:=by
  have h1:N*A*N^2=0:=by
    calc
      _=(N*A*N)*N:=by noncomm_ring
      _=0:=by rw [h.nan,neg_mul];rw [show A*N^2*N=A*N^3 by noncomm_ring,h.n3,mul_zero,neg_zero]
  have h2:N^2*A*N=0:=by
    calc
      _=N*(N*A*N):=by noncomm_ring
      _=0:=by rw [h.nan,mul_neg,←mul_assoc,h1,neg_zero]
  have h3:A*N*A*N=0:=by
    calc
      _=A*(N*A*N):=by noncomm_ring
      _=0:=by rw [h.nan,mul_neg];rw [show A*(A*N^2)=(A^2*N)*N by noncomm_ring,h.a2n,zero_mul,neg_zero]
  exact ⟨h1,h2,h3⟩

theorem half_four_forms(A N:E)(h:HalfRing A N)(b c d e:Bool):
    let x:=word A N [b,c,d,e]
    x=0∨x=A*N^2*A∨x=-(A*N^2*A)∨x=A*N*A^2∨x=-(A*N*A^2):=by
  obtain ⟨h1,h2,h3⟩:=half_aux A N h
  dsimp
  cases b <;> cases c <;> cases d <;> cases e <;>
    simp only [word,letter,if_true,if_false,mul_one]
  · left
    calc
      _=N^3*N:=by noncomm_ring
      _=0:=by rw [h.n3,zero_mul]
  · left
    calc
      _=N^3*A:=by noncomm_ring
      _=0:=by rw [h.n3,zero_mul]
  · left
    simpa [pow_two,mul_assoc] using h2
  · left
    simpa [pow_two,mul_assoc] using h.n2a2
  · left
    simpa [pow_two,mul_assoc] using h1
  · right;right;left
    calc
      _=(N*A*N)*A:=by noncomm_ring
      _=-(A*N^2*A):=by rw [h.nan,neg_mul]
  · left
    calc
      _=N*(A^2*N):=by noncomm_ring
      _=0:=by rw [h.a2n,mul_zero]
  · right;right;right;right
    simpa [pow_succ,mul_assoc] using h.na3
  · left
    calc
      _=A*N^3:=by noncomm_ring
      _=0:=by rw [h.n3,mul_zero]
  · right;left
    noncomm_ring
  · left
    simpa [mul_assoc] using h3
  · right;right;right;left
    noncomm_ring
  · left
    calc
      _=(A^2*N)*N:=by noncomm_ring
      _=0:=by rw [h.a2n,zero_mul]
  · left
    calc
      _=(A^2*N)*A:=by noncomm_ring
      _=0:=by rw [h.a2n,zero_mul]
  · left
    calc
      _=A*(A^2*N):=by noncomm_ring
      _=0:=by rw [h.a2n,mul_zero]
  · left
    simpa [pow_succ,mul_assoc] using h.a4

theorem half_five(A N:E)(h:HalfRing A N)(a b c d e:Bool):
    word A N [a,b,c,d,e]=0:=by
  obtain ⟨h1,h2,h3⟩:=half_aux A N h
  have hn1:N*(A*N^2*A)=0:=by rw [show N*(A*N^2*A)=(N*A*N^2)*A by noncomm_ring,h1,zero_mul]
  have ha1:A*(A*N^2*A)=0:=by
    calc
      _=(A^2*N)*N*A:=by noncomm_ring
      _=0:=by rw [h.a2n,zero_mul,zero_mul]
  have hn2:N*(A*N*A^2)=0:=by
    calc
      _=(N*A*N)*A^2:=by noncomm_ring
      _=-(A*(N^2*A^2)):=by rw [h.nan,neg_mul,mul_assoc]
      _=0:=by rw [h.n2a2,mul_zero,neg_zero]
  have ha2:A*(A*N*A^2)=0:=by
    calc
      _=(A^2*N)*A^2:=by noncomm_ring
      _=0:=by rw [h.a2n,zero_mul]
  change letter A N a*word A N [b,c,d,e]=0
  have hf:=half_four_forms A N h b c d e
  dsimp at hf
  rcases hf with h0|h0|h0|h0|h0 <;> rw [h0] <;> cases a <;>
    simp [letter,mul_neg,hn1,ha1,hn2,ha2]

theorem half_long5(A N:E)(h:HalfRing A N)(l:List Bool)(hl:5≤l.length):
    word A N l=0:=by
  rcases l with _|⟨a,l⟩
  · simp at hl
  rcases l with _|⟨b,l⟩
  · simp at hl
  rcases l with _|⟨c,l⟩
  · simp at hl
  rcases l with _|⟨d,l⟩
  · simp at hl
  rcases l with _|⟨e,l⟩
  · simp at hl
  change word A N ([a,b,c,d,e]++l)=0
  rw [word_append,half_five A N h,zero_mul]

/-- All sufficiently long word annihilators are a native submodule. -/
def LongKer(A N:E)(k:Nat):Submodule K W where
  carrier:={x|∀l:List Bool,k≤l.length→word A N l x=0}
  zero_mem':=by intro l hl;simp
  add_mem':=by intro x y hx hy l hl;rw [map_add,hx l hl,hy l hl,add_zero]
  smul_mem':=by intro c x hx l hl;rw [map_smul,hx l hl,smul_zero]

theorem long_stable_A(A N:E)(k:Nat)(x:W)(hx:x∈LongKer A N k):
    A x∈LongKer A N k:=by
  intro l hl
  have hh:=hx (l++[true]) (by simp;omega)
  rw [word_append] at hh
  simpa [word,letter,Module.End.mul_apply] using hh
theorem long_stable_N(A N:E)(k:Nat)(x:W)(hx:x∈LongKer A N k):
    N x∈LongKer A N k:=by
  intro l hl
  have hh:=hx (l++[false]) (by simp;omega)
  rw [word_append] at hh
  simpa [word,letter,Module.End.mul_apply] using hh

theorem long_cancel_tail(A N:E)(k:Nat)
    (h:∀l:List Bool,k+1≤l.length→word A N l=0)
    (f t:List Bool)(hf:k+1≤f.length+t.length)(x:W):
    word A N f (word A N t x)=0:=by
  have hh:=h (f++t) (by simpa using hf)
  rw [word_append] at hh
  simpa [Module.End.mul_apply] using congrArg (fun a:E=>a x) hh

/-- Three mixed source row equalities imply all length-two tails on w
are killed after any prefix of the necessary length. -/
theorem half_tail2(A N:E)(v w:W)(d:K)(hd:d≠0)(hTwo:(2:K)≠0)
    (hY1:(2:K) • ((N^2*A) v)+(d/2) • ((N^2) w)=0)
    (hY2:(2:K) • ((N*A^2+A*N*A) v)+(N^2*A) w+
      (d/2) • ((N*A+A*N) w)=0)
    (hY3:(2:K) • ((A^3) v)+(N*A^2+A*N*A) w+(d/2) • ((A^2) w)=0)
    (k:Nat)(hHigh:∀l:List Bool,k+1≤l.length→word A N l=0)
    (f:List Bool)(hf:k≤f.length+2):
    word A N f ((N^2) w)=0 ∧
    word A N f ((N*A+A*N) w)=0 ∧
    word A N f ((A^2) w)=0:=by
  have hLong:∀t:List Bool,t.length=3→∀x:W,word A N f (word A N t x)=0:=by
    intro t ht x
    exact long_cancel_tail A N k hHigh f t (by omega) x
  have hNNA:∀x:W,word A N f ((N^2*A) x)=0:=by
    intro x;simpa [word,letter,pow_two,mul_assoc,Module.End.mul_apply] using hLong [false,false,true] rfl x
  have hNAA:∀x:W,word A N f ((N*A^2) x)=0:=by
    intro x;simpa [word,letter,pow_two,mul_assoc,Module.End.mul_apply] using hLong [false,true,true] rfl x
  have hANA:∀x:W,word A N f ((A*N*A) x)=0:=by
    intro x;simpa [word,letter,mul_assoc,Module.End.mul_apply] using hLong [true,false,true] rfl x
  have hAAA:∀x:W,word A N f ((A^3) x)=0:=by
    intro x;simpa [word,letter,pow_succ,mul_assoc,Module.End.mul_apply] using hLong [true,true,true] rfl x
  have hd2:d/2≠0:=div_ne_zero hd hTwo
  have hh1:=congrArg (fun x:W=>word A N f x) hY1
  simp only [map_add,map_smul,map_zero,hNNA,smul_zero,zero_add] at hh1
  have hN2:=cancel_scalar _ hd2 _ hh1
  have hh2:=congrArg (fun x:W=>word A N f x) hY2
  simp only [LinearMap.add_apply,map_add,map_smul,map_zero,hNNA,hNAA,hANA,smul_zero,
    zero_add,add_zero] at hh2
  have hC':(d/2) • word A N f ((N*A+A*N) w)=0:=by
    simpa only [LinearMap.add_apply,map_add,smul_add] using hh2
  have hC:=cancel_scalar _ hd2 _ hC'
  have hh3:=congrArg (fun x:W=>word A N f x) hY3
  simp only [LinearMap.add_apply,map_add,map_smul,map_zero,hAAA,hNAA,hANA,
    smul_zero,zero_add,add_zero] at hh3
  exact ⟨hN2,hC,cancel_scalar _ hd2 _ hh3⟩

/-- The eight length-three suffixes, explicitly separated. -/
theorem half_tail3(A N:E)(w:W)(h:HalfRing A N)(k:Nat)
    (g:List Bool)(hg:k≤g.length+3)
    (hTail:∀f:List Bool,k≤f.length+2→
      word A N f ((N^2) w)=0∧word A N f ((N*A+A*N) w)=0∧word A N f ((A^2) w)=0)
    (a b c:Bool):word A N g (word A N [a,b,c] w)=0:=by
  obtain ⟨hN2N,hCN,hA2N⟩:=hTail (g++[false]) (by simp;omega)
  obtain ⟨hN2A,hCA,hA2A⟩:=hTail (g++[true]) (by simp;omega)
  simp only [word_append,word,letter,if_true,if_false,mul_one,Module.End.mul_apply] at hN2N hCN hA2N hN2A hCA hA2A
  have hNAN:word A N g (N (A (N w)))=0:=by
    have hh:=congrArg (fun z:E=>word A N g (z w)) h.nan
    have hz:word A N g (A (N (N w)))=0:=by simpa [pow_two,Module.End.mul_apply] using hN2A
    simpa [pow_two,Module.End.mul_apply,LinearMap.neg_apply,map_neg,hz] using hh
  have hAAN:word A N g (A (A (N w)))=0:=by
    have hh:=congrArg (fun z:E=>word A N g (z w)) h.a2n
    simpa [pow_two,Module.End.mul_apply] using hh
  have hNNA:word A N g (N (N (A w)))=0:=by
    simpa [LinearMap.add_apply,map_add,Module.End.mul_apply,hNAN] using hCN
  have hANA:word A N g (A (N (A w)))=0:=by
    simpa [LinearMap.add_apply,map_add,Module.End.mul_apply,hAAN] using hCA
  cases a <;> cases b <;> cases c <;>
    simp only [word,letter,if_true,if_false,mul_one,Module.End.mul_apply]
  · simpa [pow_two,Module.End.mul_apply] using hN2N
  · exact hNNA
  · exact hNAN
  · simpa [pow_two,Module.End.mul_apply] using hA2N
  · simpa [pow_two,Module.End.mul_apply] using hN2A
  · exact hANA
  · exact hAAN
  · simpa [pow_two,Module.End.mul_apply] using hA2A

theorem suffix3(l:List Bool)(h:3≤l.length):
    ∃g:List Bool,∃a b c:Bool,l=g++[a,b,c]:=by
  induction l with
  | nil=>simp at h
  | cons a l ih=>
    by_cases hl:3≤l.length
    · obtain ⟨g,b,c,d,he⟩:=ih hl
      exact ⟨a::g,b,c,d,by simp [he]⟩
    · have h2:l.length=2:=by simp at h;omega
      rcases l with _|⟨b,l⟩
      · simp at h2
      rcases l with _|⟨c,l⟩
      · simp at h2
      cases l with
      | nil=>exact ⟨[],a,b,c,rfl⟩
      | cons d l=>simp at h2

/-- Single genuine monogenic descent step. All high-degree words kill
the true generating seeds, not merely the auxiliary v,w. -/
theorem half_descend(A N:E)(v w:W)(d:K)(hd:d≠0)(hTwo:(2:K)≠0)
    (hR:HalfRing A N)
    (hGen:Generated A N ((2:K) • N v+N w+(d/2) • w+(2:K) • A v+A w)
      (d^2 • w+(4*d) • A v+(2*d) • A w))
    (hY1:(2:K) • ((N^2*A) v)+(d/2) • ((N^2) w)=0)
    (hY2:(2:K) • ((N*A^2+A*N*A) v)+(N^2*A) w+
      (d/2) • ((N*A+A*N) w)=0)
    (hY3:(2:K) • ((A^3) v)+(N*A^2+A*N*A) w+(d/2) • ((A^2) w)=0)
    (k:Nat)(hk:3≤k)
    (hHigh:∀l:List Bool,k+1≤l.length→word A N l=0):
    ∀l:List Bool,k≤l.length→word A N l=0:=by
  have hTail:=half_tail2 A N v w d hd hTwo hY1 hY2 hY3 k hHigh
  have hw:w∈LongKer A N k:=by
    intro l hl
    obtain ⟨g,a,b,c,he⟩:=suffix3 l (hk.trans hl)
    rw [he,List.length_append] at hl
    rw [he,word_append,Module.End.mul_apply]
    exact half_tail3 A N w hR k g (by simpa using hl) hTail a b c
  have hv1:(2:K) • N v+N w+(d/2) • w+(2:K) • A v+A w∈LongKer A N k:=by
    intro l hl
    have hn:∀x:W,word A N l (N x)=0:=by
      intro x;simpa [word,letter,Module.End.mul_apply] using
        long_cancel_tail A N k hHigh l [false] (by simp;omega) x
    have ha:∀x:W,word A N l (A x)=0:=by
      intro x;simpa [word,letter,Module.End.mul_apply] using
        long_cancel_tail A N k hHigh l [true] (by simp;omega) x
    simp [map_add,map_smul,hn,ha,hw l hl]
  have hw1:d^2 • w+(4*d) • A v+(2*d) • A w∈LongKer A N k:=by
    intro l hl
    have ha:∀x:W,word A N l (A x)=0:=by
      intro x;simpa [word,letter,Module.End.mul_apply] using
        long_cancel_tail A N k hHigh l [true] (by simp;omega) x
    simp [map_add,map_smul,ha,hw l hl]
  have hh:=hGen (LongKer A N k) hv1 hw1 (long_stable_A A N k) (long_stable_N A N k)
  intro l hl
  ext x
  have hx:x∈LongKer A N k:=by rw [hh];exact Submodule.mem_top
  simpa using hx l hl

/-- Core repeated-half result, before changing N=T−1/2 back to T. -/
theorem repeated_half_length_three(A N:E)(v w:W)(d:K)(hd:d≠0)(hTwo:(2:K)≠0)
    (hR:HalfRing A N)
    (hGen:Generated A N ((2:K) • N v+N w+(d/2) • w+(2:K) • A v+A w)
      (d^2 • w+(4*d) • A v+(2*d) • A w))
    (hY1:(2:K) • ((N^2*A) v)+(d/2) • ((N^2) w)=0)
    (hY2:(2:K) • ((N*A^2+A*N*A) v)+(N^2*A) w+
      (d/2) • ((N*A+A*N) w)=0)
    (hY3:(2:K) • ((A^3) v)+(N*A^2+A*N*A) w+(d/2) • ((A^2) w)=0):
    (∀l:List Bool,3≤l.length→word A N l=0)∧ (A^2) w=0:=by
  have h5:=half_long5 A N hR
  have h4:=half_descend A N v w d hd hTwo hR hGen hY1 hY2 hY3 4 (by decide) h5
  have h3:=half_descend A N v w d hd hTwo hR hGen hY1 hY2 hY3 3 (by decide) h4
  have ht:=half_tail2 A N v w d hd hTwo hY1 hY2 hY3 2 h3 [] (by decide)
  exact ⟨h3,by simpa [word,Module.End.one_apply] using ht.2.2⟩
#print axioms half_five
#print axioms half_descend
#print axioms repeated_half_length_three
end P10NativeGuardRepeatedHalf
