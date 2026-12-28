import LovaszFourSevenAudit
import LovaszBasisCatalogFinal
import LovaszBasisCoreClosure

/- r=1,t=4,n=9 original-meaning reduction to four DISTINCT fixed
singleton labels. No prior SMT outcome is used. The t=3 compressed
core theorem is a previously qualified dependency, not an imported
statement of He's unformalized conjectures. Candidate, not yet run. -/
namespace LovaszMin.FourNineReduction
open Classical
open BasisCatalog
noncomputable section
abbrev W9 := Fin 9
def High9 (g : Graph 9) : Finset W9 := Finset.univ.filter (fun v=>3≤degree g v)
def Roots9 (q : Fin 4→W9) : Finset W9 := Finset.univ.image q
def root9 (i : Fin 4) : W9 := Fin.castLE (by decide : 4≤9) i
def fixed9 : Fin 4→Option W9 := fun i=>some (root9 i)

theorem root9_injective : Function.Injective root9 := by
  intro i j h
  exact Fin.ext (congrArg (fun v : W9=>v.val) h)

theorem singleton9 {g : Graph 9} {ds : Fin 4→Option W9}
    (ha : AdmissibleT g ds) : ∃ q : Fin 4→W9, ds=some∘q := by
  have hex (i : Fin 4) : ∃ r : W9,ds i=some r := by
    cases h : ds i with
    | none =>
      have hp : Perfect g none := h ▸ ha i
      have hh := matching_none_even hp
      omega
    | some r => exact ⟨r,rfl⟩
  exact ⟨fun i=>Classical.choose (hex i),funext (fun i=>Classical.choose_spec (hex i))⟩

theorem root_image_repeat {q : Fin 4→W9} {i j : Fin 4} (hne : i≠j) (he : q i=q j) :
    (Roots9 q).card≤3 := by
  have hs : Roots9 q=(Finset.univ.erase i).image q := by
    ext v
    constructor
    · intro hv
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      by_cases hk : k=i
      · subst k
        exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩,he.symm⟩
      · exact Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩,rfl⟩
    · intro hv
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩
  rw [hs]
  have h := Finset.card_image_le (s:=Finset.univ.erase i) (f:=q)
  simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using h

/-- Compress repeated deletions via EXACT image, transferring both
admissibility and every edge's forcing deletion. No test is dropped
without proving that its deletion vertex remains represented. -/
theorem compress_deletions9 {g : Graph 9} {q : Fin 4→W9}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q)) :
    ∃ r : Fin (Roots9 q).card→W9,
      Function.Injective r ∧
      (∀ v, v∈Roots9 q ↔ ∃ i,r i=v) ∧
      AdmissibleT g (some∘r) ∧ MinimalT g (some∘r) := by
  let R := Roots9 q
  let E : Fin R.card≃{v : W9 // v∈R} :=
    (finCongr (by simp : R.card=Fintype.card {v : W9 // v∈R})).trans
      (Fintype.equivFin {v : W9 // v∈R}).symm
  let r := fun i=> (E i).val
  have hR (v : W9) : v∈R ↔ ∃ i,r i=v := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := E.surjective ⟨v,h⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (E i).property
  refine ⟨r,fun i j he=>E.injective (Subtype.ext he),hR,?_,?_⟩
  · intro i
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (E i).property
    simpa [r,hj] using ha j
  · intro a b he
    obtain ⟨i,hi⟩ := hm a b he
    have hmem : q i∈R := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,hj⟩ := (hR (q i)).mp hmem
    exact ⟨j,by simpa [Function.comp_def,hj] using hi⟩

theorem leaf_degree9 {g : Graph 9} {v w : W9} (h : Leaf g v w) : degree g v≤1 := by
  rw [FourSmall.degree_eq_filter_card]
  have hs : Finset.univ.filter (fun u=>g.adj v u=true) ⊆ ({w}:Finset W9) := by
    intro u hu
    exact Finset.mem_singleton.mpr ((h u).mp (Finset.mem_filter.mp hu).2)
  have hc := Finset.card_le_card hs
  simpa using hc

theorem mid_degree9 {g : Graph 9} {v a b : W9} (h : Mid g v a b) : degree g v≤2 := by
  rw [FourSmall.degree_eq_filter_card]
  have hs : Finset.univ.filter (fun u=>g.adj v u=true) ⊆ ({a,b}:Finset W9) := by
    intro u hu
    have hh := (h.2 u).mp (Finset.mem_filter.mp hu).2
    simpa using hh
  exact (Finset.card_le_card hs).trans Finset.card_le_two

/-- If at least five of the nine vertices have degree >=3, three
distinct singleton deletions are impossible. Such a graph is
already reduced for the *qualified* t3 compression: every root has
degree <=2; at most one unmarked vertex has degree <=2; so no free
K2 and no adjacent unmarked degree-two vertices can occur. -/
theorem three_roots_no_many_high9 {g : Graph 9} {r : Fin 3→W9}
    (hr : Function.Injective r)
    (ha : ∀ i,Perfect g (some (r i))) (hmin : MinimalT g (some∘r))
    (hh : 5≤(High9 g).card) : False := by
  let R : Finset W9 := Finset.univ.image r
  have hR : R.card=3 := by
    change (Finset.univ.image r).card=3
    rw [Finset.card_image_of_injective _ hr];simp
  have hroot (i : Fin 3) : degree g (r i)≤2 :=
    deleted_degree_le_tests_pred ha hmin (r i) i rfl
  have hd : Disjoint (High9 g) R := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv'
    have hdeg := (Finset.mem_filter.mp hv).2
    have hlow := hroot i
    omega
  let L := (High9 g∪R)ᶜ
  have hL : L.card≤1 := by
    have hu := Finset.card_union_of_disjoint hd
    have hc := Finset.card_add_card_compl (High9 g∪R)
    simp only [Fintype.card_fin] at hc
    change (High9 g∪R).card+L.card=9 at hc
    omega
  have lowmem (v : W9) (hv : NonRoot r v) (hl : degree g v≤2) : v∈L := by
    apply Finset.mem_compl.mpr
    rintro h
    rcases Finset.mem_union.mp h with h|h
    · have hdeg := (Finset.mem_filter.mp h).2
      omega
    · obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
      exact hv i he.symm
  have hno : NoFreeK2 g r := by
    intro v w hv hw hleaf hleaf'
    have hvm := lowmem v hv ((leaf_degree9 hleaf).trans (by decide))
    have hwm := lowmem w hw ((leaf_degree9 hleaf').trans (by decide))
    have he := Finset.card_le_one.mp hL v hvm w hwm
    exact adj_ne ((hleaf w).mpr rfl) he
  have hind : IndependentU g r := by
    intro v w hv hw he
    rcases hv with ⟨hv,a,b,hab⟩
    rcases hw with ⟨hw,c,d,hcd⟩
    have hvm := lowmem v hv (mid_degree9 hab)
    have hwm := lowmem w hw (mid_degree9 hcd)
    exact adj_ne he (Finset.card_le_one.mp hL v hvm w hwm)
  let ms := fun i => Classical.choose (ha i)
  let D : ReducedInput g r :=
    ⟨hr,hmin,ms,fun i=>Classical.choose_spec (ha i),hno,hind⟩
  have hret (v : W9) (hv : v∈High9 g) : CoreRetained g r v := by
    have hdeg := (Finset.mem_filter.mp hv).2
    constructor
    · rintro ⟨_,a,b,hab⟩
      have hl := mid_degree9 hab
      omega
    · rintro ⟨i,he,w,hleaf⟩
      have hl := leaf_degree9 hleaf
      rw [he] at hdeg
      omega
  let f : {v : W9 // v∈High9 g}→RetainedVertex g r :=
    fun v=>⟨v.val,hret v.val v.property⟩
  have hfin := Fintype.card_le_of_injective f (fun a b h=>Subtype.ext (congrArg (fun v : RetainedVertex g r => v.val) h))
  have hC : Fintype.card (RetainedVertex g r)≤3 := by
    rcases core_exact_dichotomy D with h|⟨h,_⟩ <;> omega
  have hi : (High9 g).card≤Fintype.card (RetainedVertex g r) := by simpa using hfin
  omega

/-- Repeated marks are now excluded in the ORIGINAL n9 problem,
without assuming the four-root normal form or using an SMT result. -/
theorem distinct9_of_many_high {g : Graph 9} {q : Fin 4→W9}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q))
    (hh : 5≤(High9 g).card) : Function.Injective q := by
  intro i j he
  by_contra hn
  have hcard := root_image_repeat hn he
  obtain ⟨r,hr,hR,ha',hm'⟩ := compress_deletions9 ha hm
  have hlower : 3≤(Roots9 q).card := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(High9 g).card by omega)
    exact ((Finset.mem_filter.mp hv).2).trans (neighbors_le_tests ha' hm' v)
  have h3 : (Roots9 q).card=3 := by omega
  let E := finCongr h3.symm
  let r3 : Fin 3→W9 := r∘E
  have hr3 : Function.Injective r3 := hr.comp E.injective
  have ha3 : ∀ i,Perfect g (some (r3 i)) := fun i=>ha' (E i)
  have hm3 : MinimalT g (some∘r3) := by
    intro a b hadj
    obtain ⟨k,hk⟩ := hm' a b hadj
    obtain ⟨j,hj⟩ := E.surjective k
    exact ⟨j,by simpa [r3,Function.comp_def,hj] using hk⟩
  exact three_roots_no_many_high9 hr3 ha3 hm3 hh

/-- Construct a permutation of nine labels extending the four
distinct root labels. At each of four steps a single swap affects
only the newly assigned value and the new target, preserving the
already assigned prefix. No graph or arbitrary permutation search. -/
theorem permutation_for_roots9 (q : Fin 4→W9) (hq : Function.Injective q) :
    ∃ e : Equiv.Perm W9, ∀ i,e (root9 i)=q i := by
  have build (k : Nat) (hk : k≤4) :
      ∃ e : Equiv.Perm W9, ∀ i : Fin 4,i.val<k→e (root9 i)=q i := by
    induction k with
    | zero => exact ⟨Equiv.refl _,fun i h=>False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨e,he⟩ := ih (by omega)
      let j : Fin 4 := ⟨k,by omega⟩
      let e' := e.trans (Equiv.swap (e (root9 j)) (q j))
      refine ⟨e',?_⟩
      intro i hi
      by_cases hij : i=j
      · subst i
        simp [e']
      · have hprev : i.val<k := by
          have hnval : i.val≠k := fun hh=>hij (Fin.ext hh)
          omega
        have hp := he i hprev
        have h1 : e (root9 i)≠e (root9 j) := fun hh=>hij (root9_injective (e.injective hh))
        have h2 : e (root9 i)≠q j := fun hh=>hij (hq (hp.symm.trans hh))
        change Equiv.swap (e (root9 j)) (q j) (e (root9 i))=q i
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2,hp]
  obtain ⟨e,he⟩ := build 4 (by decide)
  exact ⟨e,fun i=>he i i.isLt⟩

theorem relabel_high9_card (e : W9≃W9) (g : Graph 9) :
    (High9 (encode e.symm (decode g))).card=(High9 g).card := by
  have hdeg (v : W9) : degree (encode e.symm (decode g)) v=degree g (e v) := by
    have h := degree_transport e.symm (decode g) (e v)
    have h' := degree_transport (Equiv.refl W9) (decode g) (e v)
    simp only [e.symm_apply_apply] at h
    simpa [encode_decode] using h.trans (by simpa [encode_decode] using h'.symm)
  have hm : (High9 (encode e.symm (decode g))).map e.toEmbedding=High9 g := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change 3≤degree g (e x)
      simpa only [hdeg] using (Finset.mem_filter.mp hx).2
    · intro hv
      refine Finset.mem_map.mpr ⟨e.symm v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply v⟩
      simpa only [hdeg,e.apply_symm_apply] using (Finset.mem_filter.mp hv).2
  simpa only [Finset.card_map] using congrArg Finset.card hm

/-- Complete original semantic reduction (all Option deletion tuples
and exact high-count transport) to a fixed distinct label instance.
Only the eventual fixed CNF proof remains to establish n9 exclusion. -/
theorem original_bad9_to_fixed (g : Graph 9) (ds : Fin 4→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hv : 5≤(High9 g).card) :
    ∃ G : Graph 9, AdmissibleT G fixed9 ∧ MinimalT G fixed9 ∧ 5≤(High9 G).card := by
  obtain ⟨q,hq⟩ := singleton9 ha
  rw [hq] at ha hm
  have hqin := distinct9_of_many_high ha hm hv
  obtain ⟨e,he⟩ := permutation_for_roots9 q hqin
  let G := encode e.symm (decode g)
  have hroot (i : Fin 4) : e.symm (q i)=root9 i := by rw [←he i,e.symm_apply_apply]
  have ha' : AdmissibleT G fixed9 := by
    intro i
    obtain ⟨m,hm'⟩ := ha i
    refine ⟨labelMate e m,?_⟩
    simpa [G,fixed9,hroot i] using relabel_matching e hm'
  have hm' : MinimalT G fixed9 := by
    intro a b hadj
    obtain ⟨i,hi⟩ := hm (e a) (e b) ((encode_relabel_adj e g _ _).mp hadj)
    refine ⟨i,?_⟩
    intro hp
    let H := nativeRemove (decode g) (e a) (e b)
    let Z : Finset W9 := {q i}
    have hN : NativePerfect H Z := by
      apply (pairing_transport e.symm H Z (some (e.symm (q i)))
        (by intro v; simp [Z,eq_comm])).mpr
      simpa [H,encode_remove,G,fixed9,hroot i] using hp
    have h0 := (pairing_transport (Equiv.refl W9) H Z (some (q i))
      (by intro v; simp [Z,eq_comm])).mp hN
    exact hi (by simpa [H,encode_remove,encode_decode] using h0)
  have hc := relabel_high9_card e g
  change (High9 G).card=(High9 g).card at hc
  exact ⟨G,ha',hm',hc.symm ▸ hv⟩

#print axioms compress_deletions9
#print axioms three_roots_no_many_high9
#print axioms distinct9_of_many_high
#print axioms permutation_for_roots9
#print axioms original_bad9_to_fixed
end
end LovaszMin.FourNineReduction
