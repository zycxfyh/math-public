import LovaszFourGenericRootReduction
import LovaszFiveAllRootBound
import LovaszFourNineUnionFinal
namespace LovaszMin.FourGenericHierarchy
open Classical BasisCatalog FourSmallGeneral FourGenericContractionGeometry FourGenericLowReduction FourGenericRootReduction
noncomputable section

theorem native_bound_of_labeled {N k : Nat}
    (hb : ∀ (g : Graph N) (ds : Fin 4→Option (Fin N)),
      AdmissibleT g ds → MinimalT g ds → (High g).card≤k) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4 → Finset V)
    (hn : Fintype.card V = N) (hZ : ∀ i, (Z i).card ≤ 1)
    (ha : ∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬ ∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ k := by
  classical
  let e := (Fintype.equivFin V).trans (finCongr hn)
  let ds : Fin 4 → Option (Fin N) := fun i =>
    Classical.choose (smallDeletion e (Z i) (hZ i))
  have hd : ∀ i v, v ∈ Z i ↔ ds i = some (e v) :=
    fun i => Classical.choose_spec (smallDeletion e (Z i) (hZ i))
  have hag : AdmissibleT (encode e G) ds := by
    intro i
    exact (pairing_transport e G (Z i) (ds i) (hd i)).mp
      ((nativePerfect_iff_subgraphMatching G (Z i)).mpr (ha i))
  have hmg : MinimalT (encode e G) ds := by
    intro u v he
    obtain ⟨i,hi⟩ := hm (e.symm u) (e.symm v) ((encode_adj e G u v).mp he)
    refine ⟨i,?_⟩
    intro hp
    apply hi
    apply (nativePerfect_iff_subgraphMatching _ _).mp
    apply (pairing_transport e (nativeRemove G (e.symm u) (e.symm v))
      (Z i) (ds i) (hd i)).mpr
    simpa [encode_remove] using hp
  have hs := hb (encode e G) ds hag hmg
  change (Finset.univ.filter (fun v=>3≤degree (encode e G) v)).card ≤ k at hs
  let X : Finset V := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  let Y : Finset (Fin N) :=
    Finset.univ.filter (fun w => 3 ≤ degree (encode e G) w)
  have hdegree (v : V) : degree (encode e G) (e v) = G.degree v := by
    simpa [nativeDegree_eq_mathlib] using degree_transport e G v
  have hmap : X.map e.toEmbedding = Y := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hw
      have hv' : 3 ≤ G.degree v := (Finset.mem_filter.mp hv).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have he' : e v = w := he
      change 3 ≤ degree (encode e G) w
      rw [← he',hdegree v]
      exact hv'
    · intro hw
      have hw' : 3 ≤ degree (encode e G) w := (Finset.mem_filter.mp hw).2
      have hv' : 3 ≤ G.degree (e.symm w) := by
        have hh := hdegree (e.symm w)
        rw [e.apply_symm_apply] at hh
        rw [← hh]
        exact hw'
      exact Finset.mem_map.mpr ⟨e.symm w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩,e.apply_symm_apply w⟩
  have hc : X.card = Y.card := by
    have hh := congrArg Finset.card hmap
    simpa only [Finset.card_map] using hh
  change X.card ≤ k
  rw [hc]
  exact hs


/-- An upper bound on all labeled (n-2)-vertex graphs transfers through
the exact native low nonroot reduction; a counterexample two larger
than that bound cannot contain a low nonroot. -/
theorem no_low_of_smaller_bound {n k : Nat}
    (hsmall : ∀ (g : Graph (n-2)) (ds : Fin 4→Option (Fin (n-2))),
      AdmissibleT g ds → MinimalT g ds → (High g).card ≤ k)
    (g : Graph n) (q : Fin 4→Fin n)
    (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (hh : k+1 < (High g).card) :
    ∀ v,(∀ i,v≠q i)→3≤degree g v := by
  intro v hv
  by_contra hn
  obtain ⟨b,K,z,hcard,hK,hmin,highK⟩ :=
    low_nonroot_reduces ha hm hv (by omega)
  let Z := fun i : Fin 4=>({z i}:Finset (CutV v b))
  have hup := native_bound_of_labeled hsmall K Z hcard (by intro i;simp [Z])
    (fun i=>(nativePerfect_iff_subgraphMatching K (Z i)).mp (hK i))
    (by
      intro x y he
      obtain ⟨i,hi⟩ := hmin x y he
      exact ⟨i,fun hp=>hi ((nativePerfect_iff_subgraphMatching _ _).mpr hp)⟩)
  omega

theorem no_marked_leaf_of_no_low {n : Nat} (g : Graph n) (q : Fin 4→Fin n)
    (hq : Function.Injective q) (ha : AdmissibleT g (marksQ q))
    (hm : MinimalT g (marksQ q))
    (hhigh : ∀ v,(∀ i,v≠q i)→3≤degree g v) :
    ∀ v,2≤degree g v := by
  intro v
  by_cases hr : ∃ i,q i=v
  · obtain ⟨i,rfl⟩ := hr
    have hex : ∃ j : Fin 4, j≠i := by
      by_cases he : i=0
      · exact ⟨1,by simpa [he]⟩
      · exact ⟨0,fun h=>he h.symm⟩
    obtain ⟨j,hj⟩ := hex
    obtain ⟨m,hM⟩ := ha j
    have hret : marksQ q j ≠ some (q i) := fun e=>hj (hq (Option.some.inj e))
    have hpos : 1≤degree g (q i) := by
      rw [FourSmall.degree_eq_filter_card]
      exact Finset.card_pos.mpr ⟨m (q i),Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(hM.2 (q i) hret).2.2⟩⟩
    by_contra hn
    have hd : degree g (q i)=1 := by omega
    obtain ⟨u,hl⟩ := degree_one_has_leaf hd
    obtain ⟨hu,a,hmid⟩ := FourGenericPrune.marked_leaf_neighbor_mid hq ha hm hl
    have hd' := FourGenericContractionDegree.mid_degree_generic hmid
    have hh := hhigh u hu
    omega
  · have hu : ∀ i,v≠q i := fun i he=>hr ⟨i,he.symm⟩
    have h := hhigh v hu
    omega

/-- The remaining seven-vertex high case has four distinct singleton
roots, all three nonroots of degree >=3 and every vertex degree >=2. -/
theorem seven_bad_residual (g : Graph 7) (ds : Fin 4→Option (Fin 7))
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hh : 3≤(High g).card) :
    ∃ q : Fin 4→Fin 7, ds=marksQ q ∧ Function.Injective q ∧
      (∀ v,(∀ i,v≠q i)→3≤degree g v) ∧ ∀ v,2≤degree g v := by
  obtain ⟨q,hq⟩ := singleton_tests (by decide : 7%2=1) ha
  have hds : ds=marksQ q := funext hq
  rw [hds] at ha hm
  have hhigh := no_low_of_smaller_bound
    (n:=7) (k:=1)
    (fun g ds ha hm=>FiveAllRootBound.five_any_tests_high_at_most_one g ds ha hm)
    g q ha hm (by omega)
  have hqi := four_distinct_of_no_low g q (by decide) ha hm hhigh
  exact ⟨q,hds,hqi,hhigh,no_marked_leaf_of_no_low g q hqi ha hm hhigh⟩

/-- Given the stronger seven-vertex result, the already verified full
nine-vertex bound improves from four to three by exact low reduction,
with no new nine-vertex enumeration at all. -/
theorem strong_nine_of_seven
    (hseven : ∀ (g : Graph 7) (ds : Fin 4→Option (Fin 7)),
      AdmissibleT g ds → MinimalT g ds → (High g).card≤2)
    (g : Graph 9) (ds : Fin 4→Option (Fin 9))
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) : (High g).card≤3 := by
  by_contra hn
  obtain ⟨q,hq⟩ := singleton_tests (by decide : 9%2=1) ha
  have hds : ds=marksQ q := funext hq
  have hbound : (High g).card≤4 :=
    FourNineUnionCertificate.original_bad9_excluded g ds ha hm
  rw [hds] at ha hm
  have hhigh := no_low_of_smaller_bound (n:=9) (k:=2) hseven g q ha hm (by omega)
  have hL := nonroot_high_lower g q hhigh
  have hR : (RootSet q).card≤4 := by
    exact Finset.card_image_le.trans (by simp)
  omega

/-- With the strengthened nine-point bound, every eleven-point
counterexample is exactly in the high residual structural domain. -/
theorem eleven_bad_residual
    (hnine : ∀ (g : Graph 9) (ds : Fin 4→Option (Fin 9)),
      AdmissibleT g ds → MinimalT g ds → (High g).card≤3)
    (g : Graph 11) (ds : Fin 4→Option (Fin 11))
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hh : 5≤(High g).card) :
    ∃ q : Fin 4→Fin 11, ds=marksQ q ∧ Function.Injective q ∧
      (∀ v,(∀ i,v≠q i)→3≤degree g v) ∧ ∀ v,2≤degree g v := by
  obtain ⟨q,hq⟩ := singleton_tests (by decide : 11%2=1) ha
  have hds : ds=marksQ q := funext hq
  rw [hds] at ha hm
  have hhigh := no_low_of_smaller_bound (n:=11) (k:=3) hnine g q ha hm (by omega)
  have hqi := four_distinct_of_no_low g q (by decide) ha hm hhigh
  exact ⟨q,hds,hqi,hhigh,no_marked_leaf_of_no_low g q hqi ha hm hhigh⟩

#print axioms native_bound_of_labeled
#print axioms no_low_of_smaller_bound
#print axioms no_marked_leaf_of_no_low
#print axioms seven_bad_residual
#print axioms strong_nine_of_seven
#print axioms eleven_bad_residual
end
end LovaszMin.FourGenericHierarchy
