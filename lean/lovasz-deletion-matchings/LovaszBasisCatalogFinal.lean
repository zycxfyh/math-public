/-
UNCOMPILED candidate: exact root-preserving classification by the
twelve native signatures. Connect actual selected matchings of the
input graph to the induced core, apply the unrestricted structural
bound, then lift the triangle/singleton isomorphism back over arms.
The proof uses the local original-operation predecessor predicate;
its equivalence with the full transitive generation relation remains
a separately stated qualification obligation.
-/
import LovaszBasisCanonical

namespace LovaszMin.BasisCatalog

open Classical
noncomputable section

theorem native_pairing_pull_iso {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
    (e:G≃g H) {v:V} {w:W} (hw:e v=w)
    {R:W→W→Prop} (h:NativePairing H {w} R) :
    NativePairing G {v} (fun x y=>R (e x) (e y)) := by
  refine ⟨fun x y he=>h.1 _ _ he,?_,?_⟩
  · intro x y he
    obtain ⟨hx,hy,hadj⟩ := h.2.1 _ _ he
    exact ⟨by simpa [←hw] using hx,by simpa [←hw] using hy,e.map_adj_iff.mp hadj⟩
  · intro x hx
    have hx' : e x∉({w}:Finset W) := by simpa [←hw] using hx
    obtain ⟨y,hy,huniq⟩ := h.2.2 _ hx'
    refine ⟨e.symm y,by simpa using hy,?_⟩
    intro z hz
    exact (e.symm_apply_apply z).symm.trans (congrArg e.symm (huniq (e z) hz))

theorem native_perfect_iso {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
    (e:G≃g H) {v:V} {w:W} (hw:e v=w) :
    NativePerfect G {v} ↔ NativePerfect H {w} := by
  constructor
  · rintro ⟨R,hR⟩
    have hw' : e.symm w=v := by rw [←hw,e.symm_apply_apply]
    exact ⟨_,native_pairing_pull_iso e.symm hw' hR⟩
  · rintro ⟨R,hR⟩
    exact ⟨_,native_pairing_pull_iso e hw hR⟩

def native_remove_iso {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
    (e:G≃g H) (a b:V) :
    nativeRemove G a b ≃g nativeRemove H (e a) (e b) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    simp [nativeRemove,e.map_adj_iff,e.injective.eq_iff]

theorem native_minimal_pull_iso {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
    (e:G≃g H) {r:I→V} {s:I→W} (hs:∀ i,e (r i)=s i)
    (hm:NativeMinimal H (fun i=>{s i})) :
    NativeMinimal G (fun i=>{r i}) := by
  intro a b hab
  obtain ⟨i,hi⟩ := hm (e a) (e b) (e.map_adj_iff.mpr hab)
  exact ⟨i,fun h=>hi ((native_perfect_iso (native_remove_iso e a b) (hs i)).mp h)⟩

/-- Extract the mate function of an actual NativePairing, preserving
its exact pairs. This is stronger than simply obtaining some Perfect
witness via pairing_transport, which could lose the chosen color. -/
def pairMate {V:Type*} {G:SimpleGraph V} {q:V} {R:V→V→Prop}
    (h:NativePairing G {q} R) (x:V) : V :=
  if hx:x=q then x else Classical.choose (h.2.2 x (by simpa using hx))

theorem pairMate_relation {V:Type*} {G:SimpleGraph V} {q:V} {R:V→V→Prop}
    (h:NativePairing G {q} R) {x:V} (hx:x≠q) :
    R x (pairMate h x) := by
  simp [pairMate,hx,(Classical.choose_spec (h.2.2 x (by simpa using hx))).1]

theorem pairMate_unique {V:Type*} {G:SimpleGraph V} {q:V} {R:V→V→Prop}
    (h:NativePairing G {q} R) {x y:V} (he:R x y) :
    pairMate h x=y := by
  have hx:x≠q := by simpa using (h.2.1 _ _ he).1
  obtain ⟨v,hv,huniq⟩ := h.2.2 x (by simpa using hx)
  exact (huniq _ (pairMate_relation h hx)).trans (huniq _ he).symm

theorem encoded_pairMate_matching {V:Type*} {G:SimpleGraph V} {n:ℕ}
    (e:V≃Fin n) {q:V} {R:V→V→Prop} (h:NativePairing G {q} R) :
    Matching (encode e G) (some (e q)) (e ∘ pairMate h ∘ e.symm) := by
  refine ⟨?_,?_⟩
  · intro x hx
    have he : e.symm x=q := by simpa using congrArg e.symm (Option.some.inj hx).symm
    change e (pairMate h (e.symm x))=x
    unfold pairMate
    rw [dif_pos he,e.apply_symm_apply]
  · intro x hx
    have hq : e.symm x≠q := by
      intro hh
      exact hx (congrArg some (by simpa using congrArg e hh.symm))
    have hr := pairMate_relation h hq
    obtain ⟨_,hy,ha⟩ := h.2.1 _ _ hr
    have hback := pairMate_unique h (h.1 _ _ hr)
    refine ⟨?_,?_,?_⟩
    · intro he
      have hy' : pairMate h (e.symm x)=q := by
        simpa using congrArg e.symm (Option.some.inj he).symm
      exact hy (by simp [hy'])
    · simp [hback]
    · simpa [encode] using ha

def SignatureV : Signature→Type
  | .inl A=>ExpandedV I A
  | .inr c=>ExpandedV Unit (starArms c)

def SignatureGraph (s:Signature) : SimpleGraph (SignatureV s) :=
  match s with
  | .inl A=>TriangleGraph A
  | .inr c=>SingletonGraph c

def SignatureRoot (s:Signature) : I→SignatureV s :=
  match s with
  | .inl A=>TriangleRoot A
  | .inr c=>SingletonRoot c

def Represents {V:Type*} (G:SimpleGraph V) (r:I→V) (s:Signature) : Prop :=
  ∃ e:G≃g SignatureGraph s,∀ i,e (r i)=SignatureRoot s i

section CompressionProof
variable {n:ℕ} {g:Graph n} {r:I→Fin n} (D:ReducedInput g r)
local notation "C" => RetainedVertex g r
local notation "A" => leafIndices g r
local notation "G0" => inducedCore g r
local notation "q0" => coreRoot D
include D

/-- Exact chosen original pairing, with the deleted vertex excluded
from the directed relation. -/
theorem selected_pairing (i:I) :
    NativePairing (decode g) {r i} (fun x y=>x≠r i ∧ D.selected i x=y) := by
  refine ⟨?_,?_,?_⟩
  · rintro x y ⟨hx,rfl⟩
    have hd : some (r i)≠some x := fun h=>hx (Option.some.inj h).symm
    obtain ⟨hn,hi,_⟩ := D.valid i |>.2 x hd
    exact ⟨fun h=>hn (congrArg some h.symm),hi⟩
  · rintro x y ⟨hx,rfl⟩
    have hd : some (r i)≠some x := fun h=>hx (Option.some.inj h).symm
    obtain ⟨hn,_,he⟩ := D.valid i |>.2 x hd
    exact ⟨by simpa using hx,by simpa using (fun h=>hn (congrArg some h.symm)),he⟩
  · intro x hx
    exact ⟨D.selected i x,⟨by simpa using hx,rfl⟩,fun y hy=>hy.2.symm⟩

/-- Retained vertices are actual original vertices. Pull the original
matching through restoration isomorphism and restrict using the proved
arm pairing correspondence. The result has exact original edges. -/
theorem selected_core_pairing (i:I) :
    NativePairing G0 {q0 i}
      (fun x y:C=>x.val≠r i ∧ D.selected i x.val=y.val) := by
  have hfull := native_pairing_pull_iso (restoreIso D)
    (restoreIso_root D i) (selected_pairing D i)
  exact restrict_arm_pairing G0 A q0 i hfull

theorem selected_core_native_minimal :
    NativeMinimal G0 (fun i=>{q0 i}) := by
  have hnative : NativeMinimal (decode g) (fun i=>{r i}) := by
    apply (minimal_transport (Equiv.refl (Fin n)) (decode g) (fun i=>{r i})
      (marks r) (by intro i v; simp [marks,eq_comm])).mpr
    simpa [encode_decode] using D.minimal
  exact native_expand_minimal_to_core G0 A q0
    (native_minimal_pull_iso (restoreIso D)
      (restoreIso_root D) hnative)

theorem selected_core_encoded_single {m:ℕ} (e:C≃Fin m) :
    SingleColor (encode e G0) (fun i=>e ∘ pairMate (selected_core_pairing D i) ∘ e.symm) := by
  intro a b hab i j hi hj
  let x := e.symm a
  let y := e.symm b
  have he : g.adj x.val y.val=true := by simpa [encode,inducedCore,decode,x,y] using hab
  have hne : a≠b := adj_ne hab
  have hxq (k:I) (hk:(e ∘ pairMate (selected_core_pairing D k) ∘ e.symm) a=b) :
      x≠q0 k := by
    intro hh
    have hh' : pairMate (selected_core_pairing D k) x=x := by simp [pairMate,hh]
    exact hne (by simpa [Function.comp_apply,x,hh'] using hk)
  have pairEq (k:I) (hk:(e ∘ pairMate (selected_core_pairing D k) ∘ e.symm) a=b) :
      D.selected k x.val=y.val := by
    have hr := pairMate_relation (selected_core_pairing D k) (hxq k hk)
    have he' : pairMate (selected_core_pairing D k) x=y := by
      simpa [x,y] using congrArg e.symm hk
    simpa [he'] using hr.2
  exact retained_edges_single_color D.roots_inj D.minimal D.valid D.noFree
    x.property y.property he (pairEq i hi) (pairEq j hj)

theorem core_exact_dichotomy :
    Fintype.card C=1 ∨ (Fintype.card C=3 ∧ Function.Injective q0) := by
  let m := Fintype.card C
  let e : C≃Fin m := Fintype.equivFin C
  let q' := fun i=>e (q0 i)
  have hm : ∀ i,Matching (encode e G0) (some (q' i))
      (e ∘ pairMate (selected_core_pairing D i) ∘ e.symm) :=
    fun i=>encoded_pairMate_matching e (selected_core_pairing D i)
  have hmin : Minimal (encode e G0) (marks q') :=
    (minimal_transport e G0 (fun i=>{q0 i}) (marks q')
      (by intro i v; simp [marks,q',eq_comm])).mp (selected_core_native_minimal D)
  rcases core_shape_unrestricted hmin hm (selected_core_encoded_single D e) with h|⟨h,hq⟩
  · exact Or.inl h
  · exact Or.inr ⟨h,fun i j hij=>hq (congrArg e hij)⟩

/-- The compressed triangle has exactly the original three distinct
compressed marks; all three edges result from the third deletion. -/
theorem core_tri_iso (hc:Fintype.card C=3) (hq:Function.Injective q0) :
    ∃ e:G0≃g TriangleCore, ∀ i,e (q0 i)=i := by
  let hqSurj : Function.Surjective q0 := (Finite.injective_iff_surjective_of_equiv
      ((Fintype.equivFin C).trans (finCongr hc)).symm).mp hq
  let f : I≃C := Equiv.ofBijective q0 ⟨hq,hqSurj⟩
  let e := f.symm
  have heq (i:I) : e (q0 i)=i := f.symm_apply_apply i
  have hc' (x y:C) : (G0).Adj x y ↔ x≠y := by
    constructor
    · exact (G0).ne_of_adj
    · intro hxy
      have neq : e x≠e y := fun h=>hxy (e.injective h)
      have third : ∀ a b:I,a≠b→∃ k:I,k≠a ∧ k≠b := by decide
      obtain ⟨k,hkx,hky⟩ := third (e x) (e y) neq
      have hxq : x≠q0 k := by
        intro h
        exact hkx ((heq k).symm.trans (congrArg e h.symm))
      have hyq : y≠q0 k := by
        intro h
        exact hky ((heq k).symm.trans (congrArg e h.symm))
      obtain ⟨z,hz,_⟩ := (selected_core_pairing D k).2.2 x (by simpa using hxq)
      obtain ⟨_,hr,hEdge⟩ := (selected_core_pairing D k).2.1 x z hz
      have hzq : z≠q0 k := by simpa using hr
      have hzx : z≠x := ((G0).ne_of_adj hEdge).symm
      have only : ∀ a b k z:I, a≠b→k≠a→k≠b→z≠a→z≠k→z=b := by decide
      have hez : e z=e y := only (e x) (e y) k (e z) neq hkx hky
        (fun h=>hzx (e.injective h))
        (fun h=>hzq (e.injective (h.trans (heq k).symm)))
      simpa [e.injective hez] using hEdge
  refine ⟨⟨e,?_⟩,?_⟩
  · intro x y
    change e x≠e y ↔ (G0).Adj x y
    rw [hc']
    exact ⟨fun h he=>h (congrArg e he),fun h he=>h (e.injective he)⟩
  · intro i
    exact f.symm_apply_apply i

theorem core_single_iso (hc:Fintype.card C=1) :
    ∃ (e:G0≃g SingletonCore) (c:Option I), A=starArms c := by
  let e0 : C≃Unit := ((Fintype.equivFin C).trans (finCongr hc)).trans finOneEquiv
  have hall (x y:C) : x=y := e0.injective (Subsingleton.elim _ _)
  let ec : G0≃g SingletonCore := ⟨e0,by
    intro x y
    change False ↔ (G0).Adj x y
    rw [hall x y]
    simp⟩
  have only (i j:I) (hi:i∉A) (hj:j∉A) : i=j := by
    have h : expandedRoot A q0 i=expandedRoot A q0 j := by
      simp [expandedRoot,hi,hj,hall (q0 i) (q0 j)]
    have h' := congrArg (fun x=>restoreIso D x) h
    change restoreIso D (expandedRoot A q0 i)=restoreIso D (expandedRoot A q0 j) at h'
    rw [restoreIso_root D i,restoreIso_root D j] at h'
    exact D.roots_inj h' 
  by_cases h : ∃ i:I,i∉A
  · obtain ⟨i,hi⟩ := h
    refine ⟨ec,some i,?_⟩
    ext j
    simp only [starArms,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro hj he
      exact hi (he ▸ hj)
    · intro hji
      by_contra hj
      exact hji (only j i hj hi)
  · refine ⟨ec,none,?_⟩
    ext j
    simp only [starArms,Finset.mem_univ,iff_true]
    by_contra hj
    exact h ⟨j,hj⟩

theorem reduced_has_signature :
    ∃ s:Signature, Represents (decode g) r s := by
  rcases core_exact_dichotomy D with hc|⟨hc,hq⟩
  · obtain ⟨ec,c,hA⟩ := core_single_iso D hc
    have hmap : (A).map (Equiv.refl I).toEmbedding=starArms c := by simpa using hA
    have hroot : ∀ i,ec (q0 i)=() := by intro i; exact Subsingleton.elim _ _
    let e := (restoreIso D).symm.trans (expandIso (q := q0) (r := fun _=>()) ec (Equiv.refl I) hmap hroot)
    refine ⟨.inr c,e,?_⟩
    intro i
    change expandIso (q := q0) (r := fun _=>()) ec (Equiv.refl I) hmap hroot ((restoreIso D).symm (r i))=_
    rw [←restoreIso_root D i]
    simpa [SignatureRoot,SingletonRoot] using expandIso_root (q := q0) (r := fun _=>()) ec (Equiv.refl I) hmap hroot i
  · obtain ⟨ec,he⟩ := core_tri_iso D hc hq
    have hmap : (A).map (Equiv.refl I).toEmbedding=A := by simp
    let e := (restoreIso D).symm.trans (expandIso (q := q0) (r := id) ec (Equiv.refl I) hmap he)
    refine ⟨.inl A,e,?_⟩
    intro i
    change expandIso (q := q0) (r := id) ec (Equiv.refl I) hmap he ((restoreIso D).symm (r i))=_
    rw [←restoreIso_root D i]
    simpa [SignatureRoot,TriangleRoot] using expandIso_root (q := q0) (r := id) ec (Equiv.refl I) hmap he i

end CompressionProof

theorem signature_unique {V:Type*} {G:SimpleGraph V} {r:I→V}
    {a b:Signature} (ha:Represents G r a) (hb:Represents G r b) : a=b := by
  obtain ⟨ea,ha⟩ := ha
  obtain ⟨eb,hb⟩ := hb
  let e:=ea.symm.trans eb
  have hroot (i:I) : e (SignatureRoot a i)=SignatureRoot b i := by
    rw [←ha i,show e (ea (r i))=eb (r i) by simp [e],hb i]
  rcases a with a|a <;> rcases b with b|b
  · exact congrArg Sum.inl (triangle_shape_injective e hroot)
  · exact False.elim ((triangle_not_singleton a b).false e)
  · exact False.elim ((triangle_not_singleton b a).false e.symm)
  · exact congrArg Sum.inr (singleton_shape_injective e hroot)

/-- Exact all-graphs, pointwise-root-fixed classification of the local
basis predicate (each legal single reverse operation impossible).
This is not merely a count from a finite graph census. -/
theorem basis_catalog_exact {n:ℕ} {g:Graph n} {r:I→Fin n}
    (B:NoAdmissibleLastStep g r) :
    ∃! s:Signature, Represents (decode g) r s := by
  obtain ⟨s,hs⟩ := reduced_has_signature (basis_reducedInput B)
  exact ⟨s,hs,fun t ht=>signature_unique ht hs⟩

/-- Full graph isomorphism when root labels may permute. -/
def PermRep (a b:Signature) : Prop :=
  ∃ (p:I≃I) (e:SignatureGraph a≃g SignatureGraph b),
    ∀ i,e (SignatureRoot a i)=SignatureRoot b (p i)

theorem permutation_shape_iff_key (a b:Signature) :
    PermRep a b ↔ permutationKey a=permutationKey b := by
  constructor
  · rintro ⟨p,e,he⟩
    rcases a with A|a <;> rcases b with B|b
    · change TriangleGraph A ≃g TriangleGraph B at e
      change ∀ i,e (TriangleRoot A i)=TriangleRoot B (p i) at he
      have hset : A.map p.toEmbedding=B := by
        ext j
        obtain ⟨i,rfl⟩ := p.surjective j
        have hl := leaf_iff_iso e (TriangleRoot A i)
        rw [he i,triangle_root_leaf_iff,triangle_root_leaf_iff] at hl
        exact (show p i∈A.map p.toEmbedding ↔ i∈A by simp).trans hl
      have hc := congrArg Finset.card hset
      simpa [permutationKey] using hc
    · exact False.elim ((triangle_not_singleton A b).false e)
    · exact False.elim ((triangle_not_singleton B a).false e.symm)
    · change SingletonGraph a ≃g SingletonGraph b at e
      change ∀ i,e (SingletonRoot a i)=SingletonRoot b (p i) at he
      have hset : (starArms a).map p.toEmbedding=starArms b := by
        ext j
        obtain ⟨i,rfl⟩ := p.surjective j
        have hl := leaf_iff_iso e (SingletonRoot a i)
        rw [he i,singleton_root_leaf_iff,singleton_root_leaf_iff] at hl
        exact (show p i∈(starArms a).map p.toEmbedding ↔ i∈starArms a by simp).trans hl
      have hc := congrArg Finset.card hset
      simpa [permutationKey] using hc
  · intro he
    rcases a with A|a <;> rcases b with B|b
    · exact triangle_permute A B (by simpa [permutationKey] using he)
    · simp [permutationKey] at he
    · simp [permutationKey] at he
    · exact singleton_permute a b (by simpa [permutationKey] using he)

#print axioms selected_core_pairing
#print axioms selected_core_encoded_single
#print axioms core_exact_dichotomy
#print axioms reduced_has_signature
#print axioms basis_catalog_exact
#print axioms permutation_shape_iff_key

end
end LovaszMin.BasisCatalog
