/- UNCOMPILED OPL154; sharpen Zeng arXiv:2612.14981v1 Lemma 4.1:
one Boolean output at index k depends only on the tail beginning at k.
Uses classical quotient representatives, not a computable encoding. -/
import Mathlib.Data.Quot
import Mathlib.Data.Nat.Pairing

namespace OPL154

abbrev NSeq := ℕ → ℕ
abbrev BSeq := ℕ → Bool

def TailEq (a b : NSeq) : Prop := ∃ N : ℕ, ∀ i, N≤i → a i=b i

def tailSetoid : Setoid NSeq where
  r := TailEq
  iseqv := ⟨fun a => ⟨0,fun _ _ => rfl⟩,
    fun ⟨N,h⟩ => ⟨N,fun i hi => (h i hi).symm⟩,
    fun ⟨N,h⟩ ⟨M,g⟩ => ⟨max N M,fun i hi =>
      (h i ((le_max_left N M).trans hi)).trans (g i ((le_max_right N M).trans hi))⟩⟩

noncomputable def rep (a : NSeq) : NSeq :=
  (Quotient.mk tailSetoid a).out

theorem rep_tail (a : NSeq) : TailEq (rep a) a :=
  Quotient.exact (Quotient.out_eq (Quotient.mk tailSetoid a))

theorem rep_eq {a b : NSeq} (h : TailEq a b) : rep a=rep b := by
  have he : Quotient.mk tailSetoid a = Quotient.mk tailSetoid b := Quotient.sound h
  exact congrArg Quotient.out he

-- A binary sequence encoding the graph of a natural sequence, using the
-- existing Nat pairing equivalence, rather than a new arithmetic decoder.
def binaryCode (a : NSeq) (k : ℕ) : Bool :=
  decide (a (Nat.unpair k).1 = (Nat.unpair k).2)

theorem binaryCode_injective : Function.Injective binaryCode := by
  intro a b h
  funext i
  have he := congrFun h (Nat.pair i (a i))
  simp [binaryCode] at he
  exact he.symm

-- Unlike Zeng's paired coordinates, each k has its own tail threshold.
noncomputable def encode (a : NSeq) (k : ℕ) : Bool :=
  if k%2=0 then decide (a k=rep a k) else binaryCode (rep a) (k/2)

theorem encode_tail (a b : NSeq) (k : ℕ)
    (h : ∀ j, k≤j → a j=b j) : encode a k=encode b k := by
  have hr := rep_eq (show TailEq a b from ⟨k,h⟩)
  unfold encode
  rw [hr,h k le_rfl]

theorem encode_even (a : NSeq) (i : ℕ) :
    encode a (2*i) = decide (a (2*i)=rep a (2*i)) := by
  have he : (2*i)%2=0 := by omega
  simp [encode,he]

def odds (z : BSeq) : BSeq := fun i => z (2*i+1)

theorem encode_odds (a : NSeq) : odds (encode a)=binaryCode (rep a) := by
  funext i
  have he : (2*i+1)%2≠0 := by omega
  have hd : (2*i+1)/2=i := by omega
  simp [odds,encode,he,hd]

def Witness (z : BSeq) (p : NSeq × ℕ) : Prop :=
  binaryCode p.1 = odds z ∧ z (2*p.2)=true

noncomputable def decode (z : BSeq) : ℕ := by
  classical
  exact if h : ∃ p, Witness z p then
    let p := Classical.choose h
    p.1 (2*p.2)+1
  else 0

theorem encode_has_witness (a : NSeq) : ∃ p, Witness (encode a) p := by
  obtain ⟨N,h⟩ := rep_tail a
  refine ⟨(rep a,N), (encode_odds a).symm,?_⟩
  change encode a (2*N)=true
  rw [encode_even]
  simp [h (2*N) (by omega : N≤2*N)]

theorem decode_encode_descends (a : NSeq) : ∃ j, a j < decode (encode a) := by
  classical
  let h := encode_has_witness a
  let p := Classical.choose h
  have hp : Witness (encode a) p := Classical.choose_spec h
  have he : p.1=rep a := binaryCode_injective (hp.1.trans (encode_odds a))
  have hf : a (2*p.2)=rep a (2*p.2) := by
    have hh := hp.2
    change encode a (2*p.2)=true at hh
    rw [encode_even] at hh
    simpa using hh
  refine ⟨2*p.2,?_⟩
  have hd : decode (encode a)=p.1 (2*p.2)+1 := by simp [decode,h,p]
  rw [hd,he,hf]
  omega

end OPL154
