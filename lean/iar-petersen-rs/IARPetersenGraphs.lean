/- UNCOMPILED. Exact IAR target and explicit 11-vertex cospectral witness graphs. -/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace IARPetersen
abbrev Graph (n : Nat) := Fin n → Fin n → Bool
def fromEdges {n : Nat} (E : List (Fin n × Fin n)) : Graph n :=
  fun i j => E.contains (i,j) || E.contains (j,i)
def simple {n : Nat} (G : Graph n) : Prop :=
  (∀ i, G i i = false) ∧ (∀ i j, G i j = G j i)
def induced {m n : Nat} (P : Graph m) (G : Graph n) (f : Fin m → Fin n) : Prop :=
  Function.Injective f ∧ ∀ i j, G (f i) (f j) = P i j
def degree {n : Nat} (G : Graph n) (T : Finset (Fin n)) (v : Fin n) : Nat :=
  (T.filter (fun j => G v j = true)).card

def petersen : Graph 10 := fromEdges [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,6),(2,7),(3,8),(4,9),(5,7),(7,9),(9,6),(6,8),(8,5)]
def hostA : Graph 11 := fromEdges [(0,1),(0,4),(0,5),(1,2),(1,6),(1,10),(2,3),(2,7),(3,4),(3,8),(3,10),(4,9),(4,10),(5,7),(5,8),(5,10),(6,8),(6,9),(7,9),(7,10),(8,10),(9,10)]
def hostB : Graph 11 := fromEdges [(0,1),(0,3),(0,7),(0,8),(0,9),(1,2),(1,6),(1,10),(2,4),(2,5),(2,8),(2,9),(3,4),(3,6),(3,8),(4,6),(4,9),(5,6),(5,7),(5,8),(6,7),(7,9)]
def hostMutant : Graph 11 := fromEdges [(0,3),(0,7),(0,8),(0,9),(1,2),(1,6),(1,10),(2,4),(2,5),(2,8),(2,9),(3,4),(3,6),(3,8),(4,6),(4,9),(5,6),(5,7),(5,8),(6,7),(7,9)]
def incl (i : Fin 10) : Fin 11 := ⟨i.val,by omega⟩

theorem petersen_simple : simple petersen := by unfold simple; decide +kernel
theorem hostA_simple : simple hostA := by unfold simple; decide +kernel
theorem hostB_simple : simple hostB := by unfold simple; decide +kernel
theorem hostMutant_simple : simple hostMutant := by unfold simple; decide +kernel
theorem incl_induced : induced petersen hostA incl := by
  constructor
  · intro i j h
    exact Fin.ext (congrArg (fun x : Fin 11 => x.val) h)
  · decide +kernel
theorem petersen_cubic : ∀ i : Fin 10, degree petersen Finset.univ i = 3 := by decide +kernel
theorem hostB_degree5 : degree hostB Finset.univ 0 = 5 ∧
    degree hostB Finset.univ 2 = 5 ∧ degree hostB Finset.univ 6 = 5 := by decide +kernel
theorem delete_bad : ∀ d : Fin 11, ∃ v : Fin 11, v ≠ d ∧
    degree hostB (Finset.univ.erase d) v ≠ 3 := by decide +kernel

theorem image_degree {m n : Nat} {P : Graph m} {G : Graph n}
    {f : Fin m → Fin n} (h : induced P G f) (i : Fin m) :
    degree G (Finset.univ.image f) (f i) = degree P Finset.univ i := by
  let S : Finset (Fin m) := Finset.univ.filter (fun j => P i j = true)
  have eq : (Finset.univ.image f).filter (fun w => G (f i) w = true) = S.image f := by
    ext w
    constructor
    · intro hw
      obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
      have hp : P i j = true := (h.2 i j).symm.trans he
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hp⟩,rfl⟩
    · intro hw
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,hj,rfl⟩,(h.2 i j).trans he⟩
  unfold degree
  rw [eq, Finset.card_image_of_injective S h.1]

theorem ten_set_delete (T : Finset (Fin 11)) (hc : T.card = 10) :
    ∃ d : Fin 11, T = Finset.univ.erase d := by
  have huniv : (Finset.univ : Finset (Fin 11)).card = 11 := by decide +kernel
  have ht : T ≠ Finset.univ := by
    intro eq
    rw [eq,huniv] at hc
    omega
  have hm : ∃ d : Fin 11, d ∉ T := by
    by_contra hn
    apply ht
    ext d
    constructor
    · intro _; exact Finset.mem_univ _
    · intro _
      by_contra hd
      exact hn ⟨d,hd⟩
  obtain ⟨d,hd⟩ := hm
  refine ⟨d,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hv
    exact Finset.mem_erase.mpr ⟨fun h => hd (h ▸ hv), Finset.mem_univ _⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ d),huniv,hc]

theorem hostB_no_induced : ¬ ∃ f : Fin 10 → Fin 11, induced petersen hostB f := by
  rintro ⟨f,h⟩
  let T : Finset (Fin 11) := Finset.univ.image f
  have hT : T.card = 10 := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ h.1]
    decide +kernel
  obtain ⟨d,hd⟩ := ten_set_delete T hT
  obtain ⟨v,hvd,hbad⟩ := delete_bad d
  have hv : v ∈ T := hd.symm ▸ Finset.mem_erase.mpr ⟨hvd,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
  have he : degree hostB T v = 3 := by
    rw [← hi]
    exact (image_degree h i).trans (petersen_cubic i)
  rw [hd] at he
  exact hbad he

end IARPetersen
