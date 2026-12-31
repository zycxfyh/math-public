import IARCover1943TripleExcess

open scoped BigOperators
namespace IARCover1943

theorem duplicate_triple_ge_two (B : Blocks) {i j : Fin 257}
    (hij : i ≠ j) (he : B i = B j) {x y z : Point}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ B i) (hy : y ∈ B i) (hz : z ∈ B i) :
    2 ≤ tripleCount B x y z := by
  have hx' : x ∈ B j := by rw [← he]; exact hx
  have hy' : y ∈ B j := by rw [← he]; exact hy
  have hz' : z ∈ B j := by rw [← he]; exact hz
  have hh := pair_le (fun b : Fin 257 =>
    if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
       x ∈ B b ∧ y ∈ B b ∧ z ∈ B b then (1 : Nat) else 0) hij
  unfold tripleCount
  simpa [hxy,hxz,hyz,hx,hy,hz,hx',hy',hz'] using hh

/-- Hypothetical critical coverings cannot have duplicate four-blocks,
    even though Covers itself permits repeated entries. -/
theorem no_duplicate_blocks (B : Blocks) (h : Covers B) : Function.Injective B := by
  intro i j he
  by_contra hij
  obtain ⟨a,b,hab,_,_,_,_,hp⟩ := critical_profile B h
  let s := B i
  have hs : s.card = 4 := h.1 i
  let t := (s.erase a).erase b
  have h1 : s.card - 1 ≤ (s.erase a).card := Finset.pred_card_le_card_erase
  have h2 : (s.erase a).card - 1 ≤ t.card := Finset.pred_card_le_card_erase
  have htpos : 0 < t.card := by omega
  obtain ⟨x,hxt⟩ := Finset.card_pos.mp htpos
  obtain ⟨hxb,hxt'⟩ := Finset.mem_erase.mp hxt
  obtain ⟨hxa,hxs⟩ := Finset.mem_erase.mp hxt'
  have h3 : (s.erase x).card = 3 := by
    rw [Finset.card_erase_of_mem hxs,hs] <;> decide
  obtain ⟨y,hys'⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase x).card)
  obtain ⟨hyx,hys⟩ := Finset.mem_erase.mp hys'
  let r := (s.erase x).erase y
  have hr : r.card = 2 := by
    dsimp [r]
    rw [Finset.card_erase_of_mem hys',h3] <;> decide
  obtain ⟨z,hzr⟩ := Finset.card_pos.mp (by omega : 0 < r.card)
  have h4 : (r.erase z).card = 1 := by rw [Finset.card_erase_of_mem hzr,hr] <;> decide
  obtain ⟨w,hwr'⟩ := Finset.card_pos.mp (by omega : 0 < (r.erase z).card)
  obtain ⟨hwz,hwr⟩ := Finset.mem_erase.mp hwr'
  obtain ⟨hzy,hzr'⟩ := Finset.mem_erase.mp hzr
  obtain ⟨hzx,hzs⟩ := Finset.mem_erase.mp hzr'
  obtain ⟨hwy,hwr''⟩ := Finset.mem_erase.mp hwr
  obtain ⟨hwx,hws⟩ := Finset.mem_erase.mp hwr''
  have hn : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
    rintro (⟨hxa',_⟩ | ⟨hxb',_⟩)
    · exact hxa hxa'
    · exact hxb hxb'
  have hrow := ordinary_excess_row B h hyx.symm (hp x y hyx.symm hn)
  have hz2 := duplicate_triple_ge_two B hij he hyx.symm hzx.symm hzy.symm hxs hys hzs
  have hw2 := duplicate_triple_ge_two B hij he hyx.symm hwx.symm hwy.symm hxs hys hws
  have hz3 := triple_restore B h x y z
  have hw3 := triple_restore B h x y w
  simp [tripleBase,hyx.symm,hzx.symm,hzy.symm] at hz3
  simp [tripleBase,hyx.symm,hwx.symm,hwy.symm] at hw3
  have hsum := pair_le (tripleExcess B x y) hwz.symm
  rw [hrow] at hsum
  omega

end IARCover1943
