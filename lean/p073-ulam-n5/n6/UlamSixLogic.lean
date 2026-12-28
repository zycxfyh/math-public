import UlamBound
import Mathlib.GroupTheory.Perm.Finite
namespace UlamSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev Sym := Fin 6
abbrev Perm6 := Equiv.Perm Sym
abbrev Quad := Sym × Sym × Sym × Sym
abbrev Quint := Sym × Sym × Sym × Sym × Sym

def Before4 (p : Perm6) (a b c d : Sym) : Prop := p a < p b ∧ p b < p c ∧ p c < p d
def Before5 (p : Perm6) (a b c d e : Sym) : Prop :=
  p a < p b ∧ p b < p c ∧ p c < p d ∧ p d < p e
def Near4 (p q : Perm6) : Prop := ∃ a b c d, Before4 p a b c d ∧ Before4 q a b c d
def Near5 (p q : Perm6) : Prop := ∃ a b c d e, Before5 p a b c d e ∧ Before5 q a b c d e

def quads : List Quad := [(0,1,2,3),(0,1,2,4),(0,1,2,5),(0,1,3,4),(0,1,3,5),(0,1,4,5),(0,2,3,4),(0,2,3,5),(0,2,4,5),(0,3,4,5),(1,2,3,4),(1,2,3,5),(1,2,4,5),(1,3,4,5),(2,3,4,5)]
def quints : List Quint := [(0,1,2,3,4),(0,1,2,3,5),(0,1,2,4,5),(0,1,3,4,5),(0,2,3,4,5),(1,2,3,4,5)]
theorem quad_complete : ∀ a b c d : Sym, (a,b,c,d) ∈ quads ↔ a<b ∧ b<c ∧ c<d := by decide
theorem quint_complete : ∀ a b c d e : Sym, (a,b,c,d,e) ∈ quints ↔ a<b ∧ b<c ∧ c<d ∧ d<e := by decide

def check4 (p q : Perm6) : Bool :=
  quads.any fun (a,b,c,d) => decide
    (q (p.symm a) < q (p.symm b) ∧ q (p.symm b) < q (p.symm c) ∧
      q (p.symm c) < q (p.symm d))
def check5 (p q : Perm6) : Bool :=
  quints.any fun (a,b,c,d,e) => decide
    (q (p.symm a) < q (p.symm b) ∧ q (p.symm b) < q (p.symm c) ∧
      q (p.symm c) < q (p.symm d) ∧ q (p.symm d) < q (p.symm e))

theorem check4_exact (p q : Perm6) : check4 p q = true ↔ Near4 p q := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c,d⟩,hm,hh⟩ := List.any_eq_true.mp h
    have hp := (quad_complete a b c d).mp hm
    refine ⟨p.symm a,p.symm b,p.symm c,p.symm d,?_,?_⟩
    · simpa [Before4] using hp
    · unfold Before4
      exact decide_eq_true_eq.mp hh
  · rintro ⟨a,b,c,d,hp,hq⟩
    apply List.any_eq_true.mpr
    refine ⟨(p a,p b,p c,p d),(quad_complete _ _ _ _).mpr hp,?_⟩
    simp [Before4] at hq
    simpa using hq

theorem check5_exact (p q : Perm6) : check5 p q = true ↔ Near5 p q := by
  constructor
  · intro h
    obtain ⟨⟨a,b,c,d,e⟩,hm,hh⟩ := List.any_eq_true.mp h
    have hp := (quint_complete a b c d e).mp hm
    refine ⟨p.symm a,p.symm b,p.symm c,p.symm d,p.symm e,?_,?_⟩
    · simpa [Before5] using hp
    · unfold Before5
      exact decide_eq_true_eq.mp hh
  · rintro ⟨a,b,c,d,e,hp,hq⟩
    apply List.any_eq_true.mpr
    refine ⟨(p a,p b,p c,p d,p e),(quint_complete _ _ _ _ _).mpr hp,?_⟩
    simp [Before5] at hq
    simpa using hq

def LCSAtLeast (m : Nat) (p q : Perm6) : Prop :=
  ∃ (i j : Fin m → Sym), StrictMono i ∧ StrictMono j ∧
    ∀ k, p.symm (i k) = q.symm (j k)
theorem lcs_symbols (m : Nat) (p q : Perm6) :
    LCSAtLeast m p q ↔ ∃ s : Fin m → Sym, StrictMono (p ∘ s) ∧ StrictMono (q ∘ s) := by
  constructor
  · rintro ⟨i,j,hi,hj,h⟩
    refine ⟨p.symm ∘ i,?_,?_⟩
    · intro a b hab
      simpa using hi hab
    · intro a b hab
      change q (p.symm (i a)) < q (p.symm (i b))
      rw [h a,h b,q.apply_symm_apply,q.apply_symm_apply]
      exact hj hab
  · rintro ⟨s,hp,hq⟩
    refine ⟨p ∘ s,q ∘ s,hp,hq,?_⟩
    intro k
    simp

theorem near4_lcs (p q : Perm6) : Near4 p q ↔ LCSAtLeast 4 p q := by
  rw [lcs_symbols]
  constructor
  · rintro ⟨a,b,c,d,hp,hq⟩
    let s : Fin 4 → Sym := ![a,b,c,d]
    refine ⟨s,?_,?_⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact hq.1
      · exact hq.2.1
      · exact hq.2.2
  · rintro ⟨s,hp,hq⟩
    exact ⟨s 0,s 1,s 2,s 3,⟨hp (by decide),hp (by decide),hp (by decide)⟩,
      ⟨hq (by decide),hq (by decide),hq (by decide)⟩⟩

theorem near5_lcs (p q : Perm6) : Near5 p q ↔ LCSAtLeast 5 p q := by
  rw [lcs_symbols]
  constructor
  · rintro ⟨a,b,c,d,e,hp,hq⟩
    let s : Fin 5 → Sym := ![a,b,c,d,e]
    refine ⟨s,?_,?_⟩
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2.1
      · exact hp.2.2.2
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact hq.1
      · exact hq.2.1
      · exact hq.2.2.1
      · exact hq.2.2.2
  · rintro ⟨s,hp,hq⟩
    exact ⟨s 0,s 1,s 2,s 3,s 4,⟨hp (by decide),hp (by decide),hp (by decide),hp (by decide)⟩,
      ⟨hq (by decide),hq (by decide),hq (by decide),hq (by decide)⟩⟩

def Relabel (p : Perm6) : Perm6 ≃ Perm6 where
  toFun := fun q => p.symm.trans q
  invFun := fun q => p.trans q
  left_inv := by intro q; ext x; simp
  right_inv := by intro q; ext x; simp

theorem near4_relabel (p q r : Perm6) : Near4 q r → Near4 (Relabel p q) (Relabel p r) := by
  rintro ⟨a,b,c,d,hq,hr⟩
  refine ⟨p a,p b,p c,p d,?_,?_⟩
  · simpa [Before4,Relabel] using hq
  · simpa [Before4,Relabel] using hr

theorem near5_relabel (p q r : Perm6) : Near5 q r → Near5 (Relabel p q) (Relabel p r) := by
  rintro ⟨a,b,c,d,e,hq,hr⟩
  refine ⟨p a,p b,p c,p d,p e,?_,?_⟩
  · simpa [Before5,Relabel] using hq
  · simpa [Before5,Relabel] using hr

theorem near4_sym {p q : Perm6} : Near4 p q → Near4 q p := by
  rintro ⟨a,b,c,d,hp,hq⟩
  exact ⟨a,b,c,d,hq,hp⟩
theorem near5_sym {p q : Perm6} : Near5 p q → Near5 q p := by
  rintro ⟨a,b,c,d,e,hp,hq⟩
  exact ⟨a,b,c,d,e,hq,hp⟩

def Anticode (F : Finset Perm6) : Prop := ∀ p ∈ F, ∀ q ∈ F, p ≠ q → LCSAtLeast 4 p q
def InCylinder (F : Finset Perm6) : Prop := ∃ a b c d, ∀ p ∈ F, Before4 p a b c d
def InRadiusOne (F : Finset Perm6) : Prop := ∃ center : Perm6, ∀ p ∈ F, LCSAtLeast 5 p center

theorem near4_reflexive (p : Perm6) : Near4 p p :=
  ⟨p.symm 0,p.symm 1,p.symm 2,p.symm 3,by simp [Before4],by simp [Before4]⟩
theorem near5_reflexive (p : Perm6) : Near5 p p :=
  ⟨p.symm 0,p.symm 1,p.symm 2,p.symm 3,p.symm 4,by simp [Before5],by simp [Before5]⟩
end UlamSix


