import Conjectures.ConnectedEdgePartitions.FinalCounting
namespace ConnectedEdgePartitions
open Finset Table
set_option maxRecDepth 2000
set_option maxHeartbeats 0

def copyA (i : Fin 3) : Finset (Fin 83) := univ.filter fun a => rel i (labA a) ≠ 0
def copyC (i : Fin 3) : Finset (Fin 83) := univ.filter fun c => rel i (labC c) ≠ 0
def copyBoundary (i : Fin 3) : Finset (Fin 83 × Fin 3) :=
  univ.filter fun p => p.1 ∈ copyC i ∧ nb p.1 p.2 ∉ copyA i

set_option maxRecDepth 2000 in
set_option maxHeartbeats 0 in
theorem copy_sizes : ∀ i : Fin 3, #(copyA i) = 26 ∧ #(copyC i) = 27 ∧ #(copyBoundary i) = 3 := by decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 0 in
theorem copy_A_closed : ∀ (i : Fin 3) (c : Fin 83) (k : Fin 3),
    nb c k ∈ copyA i → c ∈ copyC i := by decide +kernel

def badSet (F : Fin 83 → Fin 3 → Prop) [∀ c k, Decidable (F c k)] : Finset (Fin 83 ⊕ Fin 83) :=
  (univ.filter fun a => degA nb F a ≠ 2).disjSum (univ.filter fun c => degC F c ≠ 2)

def inCopy (i : Fin 3) (v : Fin 83 ⊕ Fin 83) : Prop :=
  rel i (v.elim (fun a => labA a.1) fun c => labC c.1) ≠ 0

open scoped Classical in
theorem copy_degree_boundary {F : Fin 83 → Fin 3 → Prop} [∀ c k, Decidable (F c k)]
    (i : Fin 3) :
    (∑ c ∈ copyC i, degC F c) ≤ (∑ a ∈ copyA i, degA nb F a) + 3 := by
  classical
  let X : Finset (Fin 83 × Fin 3) := univ.filter fun p => p.1 ∈ copyC i ∧ F p.1 p.2
  let Y : Finset (Fin 83 × Fin 3) := univ.filter fun p => nb p.1 p.2 ∈ copyA i ∧ F p.1 p.2
  have hyx : Y ⊆ X := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,copy_A_closed i p.1 p.2 hp'.1,hp'.2⟩
  have hxy : X \ Y ⊆ copyBoundary i := by
    intro p hp
    have hpx := (mem_sdiff.mp hp).1
    have hpy := (mem_sdiff.mp hp).2
    have hp' := (mem_filter.mp hpx).2
    refine mem_filter.mpr ⟨mem_univ _,hp'.1,?_⟩
    intro ha
    exact hpy (mem_filter.mpr ⟨mem_univ _,ha,hp'.2⟩)
  have hx : #X = ∑ c ∈ copyC i, degC F c := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := copyC i)
      (fun p hp => (mem_filter.mp hp).2.1)]
    refine sum_congr rfl fun c hc => ?_
    unfold degC
    refine card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      have hpx := (mem_filter.mp hp).1
      have hpc := (mem_filter.mp hp).2
      have hf := (mem_filter.mp hpx).2.2
      exact mem_filter.mpr ⟨mem_univ _,by simpa [hpc] using hf⟩
    · intro p hp q hq he
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
    · intro k hk
      refine ⟨(c,k),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc,(mem_filter.mp hk).2⟩,rfl⟩,rfl⟩
  have hy : #Y = ∑ a ∈ copyA i, degA nb F a := by
    rw [card_eq_sum_card_fiberwise (f := fun p : Fin 83 × Fin 3 => nb p.1 p.2) (t := copyA i)
      (fun p hp => (mem_filter.mp hp).2.1)]
    refine sum_congr rfl fun a ha => ?_
    unfold degA
    congr 1
    ext p
    simp only [Y,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      exact ⟨h.2,h.1.2⟩
    · intro h
      exact ⟨⟨by rwa [h.1],h.2⟩,h.1⟩
  have hc := card_le_card hxy
  rw [(copy_sizes i).2.2, card_sdiff_of_subset hyx] at hc
  have hh := card_le_card hyx
  omega

open scoped Classical in
theorem zero_not_sole_bad {F : Fin 83 → Fin 3 → Prop} [∀ c k, Decidable (F c k)]
    (i : Fin 3) (a : Fin 83) (ha : a ∈ copyA i) (hz : degA nb F a = 0)
    (hA : ∀ b ∈ copyA i, b ≠ a → degA nb F b = 2)
    (hC : ∀ c ∈ copyC i, degC F c = 2) : False := by
  have hc : (∑ c ∈ copyC i, degC F c) = 54 := by
    rw [sum_congr rfl hC, sum_const,smul_eq_mul,(copy_sizes i).2.1]
  have hsum : (∑ b ∈ (copyA i).erase a, degA nb F b) = 50 := by
    have hpoint : ∀ b ∈ (copyA i).erase a, degA nb F b = 2 := fun b hb =>
      hA b (mem_erase.mp hb).2 (mem_erase.mp hb).1
    rw [sum_congr rfl hpoint, sum_const,smul_eq_mul,card_erase_of_mem ha,(copy_sizes i).1]
  have hb : (∑ b ∈ copyA i, degA nb F b) = 50 := by
    rw [← sum_erase_add _ _ ha, hsum,hz,add_zero]
  have hh := copy_degree_boundary (F := F) i
  omega

open scoped Classical in
theorem three_zero_obstruction {F : Fin 83 → Fin 3 → Prop} [∀ c k, Decidable (F c k)]
    (hF : ∀ (TA TC : Fin 83 → Prop), (∀ c k, F c k → (TA (nb c k) ↔ TC c)) →
      ∀ c c', TC c → TC c')
    (hbad : #{a | degA nb F a ≠ 2} + #{c | degC F c ≠ 2} ≤ 3)
    (a : Fin 83) (ha : degA nb F a = 0) : False := by
  classical
  have hB : #(badSet F) ≤ 3 := by simpa [badSet,card_disjSum] using hbad
  have h : ∀ i : Fin 3, ∃ v : Fin 83 ⊕ Fin 83, v ∈ badSet F ∧ inCopy i v := by
    intro i
    rcases copy_exception hF i i.2 with ⟨b,h1,h2⟩ | ⟨c,h1,h2⟩
    · exact ⟨.inl b,by simpa [badSet] using h2,h1⟩
    · exact ⟨.inr c,by simpa [badSet] using h2,h1⟩
  choose v hv hr using h
  have hinj : Function.Injective v := by
    intro i j he
    exact Fin.ext (rel_unique (hr i) (by rw [he];exact hr j))
  have hs : univ.image v ⊆ badSet F := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact hv i
  have hcard : #(univ.image v) = 3 := by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have heq : univ.image v = badSet F := eq_of_subset_of_card_le hs (by omega)
  have hzero : Sum.inl a ∈ badSet F := by simp [badSet,ha]
  rw [← heq] at hzero
  obtain ⟨i,_,hi⟩ := mem_image.mp hzero
  have hia : inCopy i (Sum.inl a) := hi ▸ hr i
  have hmemA : a ∈ copyA i := by simpa [copyA,inCopy] using hia
  have hsole : ∀ w ∈ badSet F, inCopy i w → w = Sum.inl a := by
    intro w hw hwi
    rw [←heq] at hw
    obtain ⟨j,_,hj⟩ := mem_image.mp hw
    have hji : j = i := Fin.ext (rel_unique (hj ▸ hr j) hwi)
    subst j
    exact hj.symm.trans hi
  apply zero_not_sole_bad i a hmemA ha
  · intro b hb hne
    by_contra hbad
    have hmem : Sum.inl b ∈ badSet F := by simpa [badSet] using hbad
    have hc : inCopy i (Sum.inl b) := by simpa [copyA,inCopy] using hb
    exact hne (Sum.inl.inj (hsole _ hmem hc))
  · intro c hc
    by_contra hbad
    have hmem : Sum.inr c ∈ badSet F := by simpa [badSet] using hbad
    have hci : inCopy i (Sum.inr c) := by simpa [copyC,inCopy] using hc
    cases hsole _ hmem hci

def pruneLeaf (F : Fin 83 → Fin 3 → Prop) (a : Fin 83) (c : Fin 83) (k : Fin 3) : Prop :=
  F c k ∧ nb c k ≠ a

open scoped Classical in
theorem leaf_obstruction {F : Fin 83 → Fin 3 → Prop} [∀ c k, Decidable (F c k)]
    (hF : ∀ (TA TC : Fin 83 → Prop), (∀ c k, F c k → (TA (nb c k) ↔ TC c)) →
      ∀ c c', TC c → TC c')
    (hbad : #{a | degA nb F a ≠ 2} + #{c | degC F c ≠ 2} ≤ 4)
    (c : Fin 83) (k : Fin 3) (hck : F c k) (hc3 : degC F c = 3)
    (ha1 : degA nb F (nb c k) = 1) : False := by
  classical
  let a := nb c k
  let G := pruneLeaf F a
  have hmem : (c,k) ∈ univ.filter (fun p : Fin 83 × Fin 3 => nb p.1 p.2 = a ∧ F p.1 p.2) :=
    mem_filter.mpr ⟨mem_univ _,rfl,hck⟩
  have hunique : ∀ u j, nb u j = a → F u j → (u,j) = (c,k) := by
    obtain ⟨p,hp⟩ := card_eq_one.1 ha1
    have hc' := hmem
    rw [hp,mem_singleton] at hc'
    intro u j hu hj
    have hmem' : (u,j) ∈ univ.filter (fun p : Fin 83 × Fin 3 => nb p.1 p.2 = a ∧ F p.1 p.2) :=
      mem_filter.mpr ⟨mem_univ _,hu,hj⟩
    rw [hp,mem_singleton] at hmem'
    exact hmem'.trans hc'.symm
  have hAZ : degA nb G a = 0 := by
    simp [degA,G,pruneLeaf]
    intro u j h _
    exact h
  have hAeq : ∀ b, b ≠ a → degA nb G b = degA nb F b := by
    intro b hb
    unfold degA
    congr 1
    ext p
    simp only [mem_filter,mem_univ,true_and,G,pruneLeaf]
    constructor
    · rintro ⟨h,hf,_⟩
      exact ⟨h,hf⟩
    · rintro ⟨h,hf⟩
      exact ⟨h,hf,by rwa [h]⟩
  have hCeq : ∀ u, u ≠ c → degC G u = degC F u := by
    intro u hu
    unfold degC
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,G,pruneLeaf]
    constructor
    · exact And.left
    · intro hf
      exact ⟨hf,fun h => hu (Prod.mk.inj (hunique u j h hf)).1⟩
  have hCG : degC G c = 2 := by
    have hset : (univ.filter fun j => G c j) = (univ.filter fun j => F c j).erase k := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_erase,G,pruneLeaf]
      constructor
      · rintro ⟨hf,hn⟩
        exact ⟨fun h => hn (h ▸ rfl),hf⟩
      · rintro ⟨hn,hf⟩
        exact ⟨hf,fun h => hn (nb_injective c h)⟩
    rw [degC,hset,card_erase_of_mem (by simpa using hck)]
    change degC F c - 1 = 2
    omega
  have hbadA : (univ.filter fun b => degA nb G b ≠ 2) = (univ.filter fun b => degA nb F b ≠ 2) := by
    ext b
    by_cases h : b = a
    · subst b
      have ha1' : degA nb F a = 1 := ha1
      simp [hAZ,ha1']
    · simp [hAeq b h]
  have hbadC : (univ.filter fun u => degC G u ≠ 2) = (univ.filter fun u => degC F u ≠ 2).erase c := by
    ext u
    by_cases h : u = c
    · subst u
      simp [hCG]
    · simp [h,hCeq u h]
  have hcount : #{b | degA nb G b ≠ 2} + #{u | degC G u ≠ 2} ≤ 3 := by
    have hpos : 0 < #{u | degC F u ≠ 2} := card_pos.2 ⟨c,by simp [hc3]⟩
    rw [hbadA,hbadC,card_erase_of_mem (by simp [hc3])]
    omega
  have hconn : ∀ (TA TC : Fin 83 → Prop), (∀ u j, G u j → (TA (nb u j) ↔ TC u)) →
      ∀ u u', TC u → TC u' := by
    intro TA TC hG u u' hu
    let TA' := fun b => if b = a then TC c else TA b
    refine hF TA' TC (fun z j hz => ?_) u u' hu
    by_cases h : nb z j = a
    · have hc' := (Prod.mk.inj (hunique z j h hz)).1
      subst z
      simp [TA',h]
    · simpa [TA',h] using hG z j ⟨hz,h⟩
  exact three_zero_obstruction hconn hcount a hAZ

open scoped Classical in
theorem three_obstruction {F : Fin 83 → Fin 3 → Prop} [∀ c k, Decidable (F c k)]
    (hF : ∀ (TA TC : Fin 83 → Prop), (∀ c k, F c k → (TA (nb c k) ↔ TC c)) →
      ∀ c c', TC c → TC c')
    (hcases :
      (#{a | degA nb F a ≠ 2} + #{c | degC F c ≠ 2} ≤ 2) ∨
      ((#{a | degA nb F a ≠ 2} + #{c | degC F c ≠ 2} ≤ 3) ∧ ∃ a, degA nb F a = 0) ∨
      ((#{a | degA nb F a ≠ 2} + #{c | degC F c ≠ 2} ≤ 4) ∧ ∃ c k, F c k ∧ degC F c = 3 ∧ degA nb F (nb c k) = 1)) : False := by
  rcases hcases with h | ⟨h,a,ha⟩ | ⟨h,c,k,hck,hc3,ha1⟩
  · have hh := three_exceptions (F := F) hF
    omega
  · exact three_zero_obstruction hF h a ha
  · exact leaf_obstruction hF h c k hck hc3 ha1

end ConnectedEdgePartitions

