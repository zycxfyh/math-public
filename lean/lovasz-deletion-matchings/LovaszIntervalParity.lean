import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace LovaszMin.IntervalParity
open Classical

/-- Strict interior vertices with parity equal/opposite to the left endpoint. -/
def same (i j : ℕ) : Finset ℕ :=
  (Finset.Ioo i j).filter (fun x => x % 2 = i % 2)

def opp (i j : ℕ) : Finset ℕ :=
  (Finset.Ioo i j).filter (fun x => x % 2 ≠ i % 2)

theorem opp_image {i j : ℕ} (hij : i < j) (hp : i % 2 = j % 2) :
    opp i j = (Finset.range ((j-i)/2)).image (fun k => i+2*k+1) := by
  have hd : j = i+2*((j-i)/2) := by omega
  ext x
  simp only [opp, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hix,hxj⟩,hxpar⟩
    have hx : x = i+2*((x-i)/2)+1 := by omega
    refine ⟨(x-i)/2, ?_, hx.symm⟩
    omega
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem same_image {i j : ℕ} (hij : i < j) (hp : i % 2 = j % 2) :
    same i j = (Finset.range (((j-i)/2)-1)).image (fun k => i+2*(k+1)) := by
  have hd : j = i+2*((j-i)/2) := by omega
  ext x
  simp only [same, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hix,hxj⟩,hxpar⟩
    have hx : x = i+2*((x-i)/2) := by omega
    let k := (x-i)/2-1
    refine ⟨k, ?_, ?_⟩ <;> dsimp [k] <;> omega
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem opp_card {i j : ℕ} (hij : i < j) (hp : i % 2 = j % 2) :
    (opp i j).card = (j-i)/2 := by
  have hf : Function.Injective (fun k : ℕ => i+2*k+1) := by
    intro a b h
    dsimp only at h
    omega
  rw [opp_image hij hp,Finset.card_image_of_injective _ hf,Finset.card_range]

theorem same_card {i j : ℕ} (hij : i < j) (hp : i % 2 = j % 2) :
    (same i j).card = (j-i)/2-1 := by
  have hf : Function.Injective (fun k : ℕ => i+2*(k+1)) := by
    intro a b h
    dsimp only at h
    omega
  rw [same_image hij hp,Finset.card_image_of_injective _ hf,Finset.card_range]

theorem surplus {i j : ℕ} (hij : i < j) (hp : i % 2 = j % 2) :
    (same i j).card+1 = (opp i j).card := by
  rw [same_card hij hp,opp_card hij hp]
  omega

private theorem erase_not_mem {A : Finset ℕ} {s : ℕ} (hs : s ∉ A) :
    A.erase s = A := by
  ext x
  simp only [Finset.mem_erase]
  constructor
  · exact And.right
  · intro hx
    refine ⟨?_,hx⟩
    rintro rfl
    exact hs hx

theorem surplus_erase_outside {i j s : ℕ} (hij : i < j) (hp : i % 2 = j % 2)
    (hs : ¬(i < s ∧ s < j)) :
    ((same i j).erase s).card+1 = ((opp i j).erase s).card := by
  have ha : s ∉ same i j := by
    simp only [same,Finset.mem_filter,Finset.mem_Ioo]
    exact fun h => hs h.1
  have hb : s ∉ opp i j := by
    simp only [opp,Finset.mem_filter,Finset.mem_Ioo]
    exact fun h => hs h.1
  rw [erase_not_mem ha,erase_not_mem hb]
  exact surplus hij hp

theorem surplus_erase_same {i j s : ℕ} (hij : i < j) (hp : i % 2 = j % 2)
    (his : i < s) (hsj : s < j) (hsp : s % 2 = i % 2) :
    ((same i j).erase s).card+2 = ((opp i j).erase s).card := by
  have ha : s ∈ same i j := by
    simp only [same,Finset.mem_filter,Finset.mem_Ioo]
    exact ⟨⟨his,hsj⟩,hsp⟩
  have hb : s ∉ opp i j := by
    simp only [opp,Finset.mem_filter,Finset.mem_Ioo]
    exact fun h => h.2 hsp
  rw [Finset.card_erase_of_mem ha,erase_not_mem hb,same_card hij hp,opp_card hij hp]
  omega

/-- Useful explicit control: erasing an opposite interior parity makes counts equal. -/
theorem balanced_erase_opp {i j s : ℕ} (hij : i < j) (hp : i % 2 = j % 2)
    (his : i < s) (hsj : s < j) (hsp : s % 2 ≠ i % 2) :
    ((same i j).erase s).card = ((opp i j).erase s).card := by
  have ha : s ∉ same i j := by
    simp only [same,Finset.mem_filter,Finset.mem_Ioo]
    exact fun h => hsp h.2
  have hb : s ∈ opp i j := by
    simp only [opp,Finset.mem_filter,Finset.mem_Ioo]
    exact ⟨⟨his,hsj⟩,hsp⟩
  rw [erase_not_mem ha,Finset.card_erase_of_mem hb,same_card hij hp,opp_card hij hp]

#print axioms surplus
#print axioms surplus_erase_outside
#print axioms surplus_erase_same
#print axioms balanced_erase_opp
end LovaszMin.IntervalParity
