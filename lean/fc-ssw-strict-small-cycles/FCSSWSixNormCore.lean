/- Small finite orientation normalization certificate. Direction and indexing
   reversal are both included: relabel i↦r-i AND reverse all arrows. The
   lookup code must be checked against every normalized edge literal. -/
import FCSSWSixCatalog
namespace FCSSWSix

def bitFlag (b : Bool) (i : Nat) : Nat := if b then 2^i else 0

theorem bitFlag_testBit (b : Bool) (j i : Nat) :
    (bitFlag b j).testBit i = (b && decide (j=i)) := by
  cases b <;> simp [bitFlag,Nat.testBit_two_pow]

def bitsNat (m : Fin 9→Bool) : Nat :=
  bitFlag (m 0) 0 ||| bitFlag (m 1) 1 ||| bitFlag (m 2) 2 |||
  bitFlag (m 3) 3 ||| bitFlag (m 4) 4 ||| bitFlag (m 5) 5 |||
  bitFlag (m 6) 6 ||| bitFlag (m 7) 7 ||| bitFlag (m 8) 8

def bitsCode (m : Fin 9→Bool) : Fin 512 :=
  ⟨bitsNat m % 2^9,Nat.mod_lt _ (by decide)⟩

/-- Bit packing is symbolic in all nine input Booleans. No function-space
    enumeration or new Fintype instance is needed. -/
theorem bitsCode_correct (m : Fin 9→Bool) (i : Fin 9) :
    (bitsCode m).val.testBit i.val=m i := by
  change (bitsNat m % 2^9).testBit i.val = m i
  rw [Nat.testBit_mod_two_pow]
  simp only [i.isLt,decide_true,Bool.true_and,bitsNat,Nat.testBit_or,bitFlag_testBit]
  have tab : ∀ i : Fin 9, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨
      i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by decide
  rcases tab i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

def reindex (r : Pt) (rev : Bool) (i : Pt) : Pt :=
  if rev then r-i else i+r

def liftPair (r : Pt) (rev : Bool) (p : Pt×Pt) : Pt×Pt :=
  if rev then (reindex r rev p.2,reindex r rev p.1)
  else (reindex r rev p.1,reindex r rev p.2)

def pairIndex (a b : Pt) : Ix :=
  if b=a+1 then ⟨a.val,by have h := a.isLt; omega⟩
  else if a=b+1 then ⟨b.val,by have h := b.isLt; omega⟩
  else if b=a+2 then ⟨6+a.val,by have h := a.isLt; omega⟩
  else if a=b+2 then ⟨6+b.val,by have h := b.isLt; omega⟩
  else ⟨(12+min a.val b.val)%15,Nat.mod_lt _ (by decide)⟩

def repOf (code : Nat) : Nat := code/12
def rotOf (code : Nat) : Pt := ⟨(code/2)%6,Nat.mod_lt _ (by decide)⟩
def revOf (code : Nat) : Bool := decide (code%2=1)

def normOK (m code : Nat) : Bool :=
  decide (repOf code ∈ reps) &&
  decide (∀ e : Ix,
    let p := liftPair (rotOf code) (revOf code) (edge (repOf code) e)
    edge m (pairIndex p.1 p.2)=p)

theorem normOK_sound {m code : Nat} (h : normOK m code=true) :
    repOf code∈reps ∧ (∀ e : Ix,
      let p := liftPair (rotOf code) (revOf code) (edge (repOf code) e)
      edge m (pairIndex p.1 p.2)=p) := by
  simpa only [normOK,Bool.and_eq_true,decide_eq_true_eq] using h
end FCSSWSix
