import UlamWitness
namespace UlamFive
set_option maxRecDepth 10000

-- A common subsequence of length m is witnessed by strictly increasing
-- positions in each of the two one-line permutations.
def LCSAtLeast (m : Nat) (p q : Equiv.Perm (Fin 5)) : Prop :=
  ∃ (i j : Fin m → Fin 5), StrictMono i ∧ StrictMono j ∧
    ∀ k, p.symm (i k) = q.symm (j k)

theorem lcs_symbols (m : Nat) (p q : Equiv.Perm (Fin 5)) :
    LCSAtLeast m p q ↔ ∃ s : Fin m → Fin 5,
      StrictMono (p ∘ s) ∧ StrictMono (q ∘ s) := by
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

theorem near2_lcs (p q : Equiv.Perm (Fin 5)) :
    UlamNear2 p q ↔ LCSAtLeast 3 p q := by
  rw [lcs_symbols]
  constructor
  · rintro ⟨x,y,z,hp,hq⟩
    let s : Fin 3 → Fin 5 := ![x,y,z]
    refine ⟨s,?_,?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [s,Before3] <;> omega
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [s,Before3] <;> omega
  · rintro ⟨s,hp,hq⟩
    refine ⟨s 0,s 1,s 2,⟨hp (by decide),hp (by decide)⟩,⟨hq (by decide),hq (by decide)⟩⟩

theorem near1_lcs (p q : Equiv.Perm (Fin 5)) :
    UlamNear1 p q ↔ LCSAtLeast 4 p q := by
  rw [lcs_symbols]
  constructor
  · rintro ⟨x,y,z,w,hp,hq⟩
    let s : Fin 4 → Fin 5 := ![x,y,z,w]
    refine ⟨s,?_,?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [s,Before4] <;> omega
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [s,Before4] <;> omega
  · rintro ⟨s,hp,hq⟩
    refine ⟨s 0,s 1,s 2,s 3,⟨hp (by decide),hp (by decide),hp (by decide)⟩,⟨hq (by decide),hq (by decide),hq (by decide)⟩⟩

def InCylinder (F : Finset (Equiv.Perm (Fin 5))) : Prop :=
  ∃ x y z : Fin 5, ∀ p ∈ F, Before3 p x y z
def InRadiusOne (F : Finset (Equiv.Perm (Fin 5))) : Prop :=
  ∃ q : Equiv.Perm (Fin 5), ∀ p ∈ F, LCSAtLeast 4 p q

def Anticode (F : Finset (Equiv.Perm (Fin 5))) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → LCSAtLeast 3 p q

theorem original_nonlifted_upper (F : Finset (Equiv.Perm (Fin 5)))
    (h : Anticode F) (hc : ¬ InCylinder F) (hb : ¬ InRadiusOne F) : F.card ≤ 18 := by
  exact (original_five_bound F (fun p hp q hq hn => (near2_lcs p q).mpr (h p hp q hq hn))).resolve_right hc

theorem original_nonlifted_maximum :
    ∃ F : Finset (Equiv.Perm (Fin 5)), F.card = 18 ∧
      Anticode F ∧ ¬ InCylinder F ∧ ¬ InRadiusOne F := by
  obtain ⟨hcard,hpair,hc,hb⟩ := original_five_witness
  refine ⟨nativeWitness,hcard,?_,hc,?_⟩
  · intro p hp q hq hne
    exact (near2_lcs p q).mp (hpair p hp q hq hne)
  · rintro ⟨q,hq⟩
    exact hb ⟨q,fun p hp => (near1_lcs p q).mpr (hq p hp)⟩
end UlamFive


