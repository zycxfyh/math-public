/-
UNCOMPILED candidate: finite coordinate transport, exact unrestricted
core bound from Path + Alternation + Chord and reverse qualification of
native expanded graphs. No enumeration of graphs or matching choices.
-/
import LovaszBasisPath
import LovaszBasisInverse

namespace LovaszMin.BasisCatalog

open Classical
noncomputable section

def labelMate {n : ℕ} (e : Fin n≃Fin n) (m : Fin n→Fin n) :
    Fin n→Fin n := e.symm ∘ m ∘ e

theorem encode_relabel_adj {n : ℕ} (e : Fin n≃Fin n) (g:Graph n)
    (a b : Fin n) :
    (encode e.symm (decode g)).adj a b=true ↔ g.adj (e a) (e b)=true := by
  cases h : g.adj (e a) (e b) <;> simp [encode,decode,h]

theorem relabel_matching {n : ℕ} (e : Fin n≃Fin n) {g:Graph n}
    {q:Fin n} {m:Fin n→Fin n} (hm:Matching g (some q) m) :
    Matching (encode e.symm (decode g)) (some (e.symm q)) (labelMate e m) := by
  constructor
  · intro v hv
    have hd : some q=some (e v) := by
      have he := congrArg e (Option.some.inj hv)
      simpa using congrArg some he
    simp [labelMate,hm.1 _ hd]
  · intro v hv
    have hd : some q≠some (e v) := by
      intro he
      exact hv (congrArg some (by simpa using congrArg e.symm (Option.some.inj he)))
    obtain ⟨h1,h2,h3⟩ := hm.2 (e v) hd
    refine ⟨?_,?_,?_⟩
    · intro h
      apply h1
      simpa [labelMate] using congrArg some (congrArg e (Option.some.inj h))
    · simp [labelMate,h2]
    · exact (encode_relabel_adj e g _ _).mpr (by simpa [labelMate] using h3)

/-- The unrestricted bound: repeated compressed marks are already
settled by the singleton theorem. Distinct marks give an actual
Mathlib alternating path, then the coordinate chord proof applies.
No imported Prop.2.5 bound stands as an assumption. -/
theorem core_shape_unrestricted {n : ℕ} {g : Graph n} {q : I→Fin n}
    {ms : I→Fin n→Fin n} (hmin : Minimal g (marks q))
    (hm : ∀ i,Matching g (some (q i)) (ms i)) (hs : SingleColor g ms) :
    n=1 ∨ (n=3 ∧ Function.Injective q) := by
  rcases core_marks_dichotomy hmin hm hs with hq | hsingle
  · obtain ⟨e,he⟩ := alternating_coordinate_exists hm hq hmin hs
    let g' := encode e.symm (decode g)
    let q' := fun i=>e.symm (q i)
    let ms' := fun i=>labelMate e (ms i)
    have hNative : NativeMinimal (decode g) (fun i=>{q i}) := by
      apply (minimal_transport (Equiv.refl (Fin n)) (decode g)
        (fun i=>{q i}) (marks q) (by intro i v; simp [marks,eq_comm])).mpr
      simpa [encode_decode] using hmin
    have hmin' : Minimal g' (marks q') :=
      (minimal_transport e.symm (decode g) (fun i=>{q i}) (marks q')
        (by intro i v; simp [marks,q',eq_comm])).mp hNative
    have hm' : ∀ i, Matching g' (some (q' i)) (ms' i) :=
      fun i=>relabel_matching e (hm i)
    have hs' : SingleColor g' ms' := by
      intro a b hab i j hi hj
      apply hs (e a) (e b) ((encode_relabel_adj e g a b).mp hab) i j
      · simpa [ms',labelMate] using congrArg e hi
      · simpa [ms',labelMate] using congrArg e hj
    have hpath' : Along ms' := by
      intro k hk
      have h := he k hk
      have hi : e.symm (ms (pathColor k) (e ⟨k,by omega⟩))=⟨k+1,hk⟩ :=
        by simpa using congrArg e.symm h
      simpa [coord,ms',labelMate,show k < n by omega] using congrArg Fin.val hi
    rcases ordered_single_color_core_small hmin' hm' hs' hpath' with h1|h3
    · exact Or.inl h1
    · exact Or.inr ⟨h3,hq⟩
  · exact Or.inl hsingle

/-- Converse of the two inverse-operation implications, in the same
precise local basis formulation. Both smaller-graph operations are
geometrically impossible when the two reduced hypotheses hold. -/
noncomputable def reducedInput_basis {n : ℕ} {g : Graph n} {r : I→Fin n}
    (D : ReducedInput g r) : NoAdmissibleLastStep g r where
  admissible := selectedPerfect D
  roots_inj := D.roots_inj
  noEdgePredecessor := D.minimal
  noK2Predecessor := by
    intro u v hu hv hlu hlv _
    exact D.noFree u v hu hv hlu hlv
  noSubdivisionPredecessor := by
    intro u v a b P _
    exact D.independent u v ⟨P.hu,a,v,P.uMid⟩ ⟨P.hv,u,b,P.vMid⟩
      ((P.uMid.2 v).mpr (Or.inr rfl))

/-- Exact equivalence, not a claim of the original transitive-generation
relation yet. The local no-predecessor version uses the actual smaller
graphs, while the right side packages the original minimality and
two reduced necessary conditions. -/
theorem last_step_basis_iff_reduced {n : ℕ} {g : Graph n} {r : I→Fin n} :
    NoAdmissibleLastStep g r ↔ Nonempty (ReducedInput g r) :=
  ⟨fun B=>⟨basis_reducedInput B⟩,fun h=>h.elim reducedInput_basis⟩

theorem native_pairing_of_edge_removal {V : Type*} {G : SimpleGraph V}
    {Z : Finset V} {a b : V} {R : V→V→Prop}
    (h : NativePairing (nativeRemove G a b) Z R) : NativePairing G Z R := by
  exact ⟨h.1,fun x y hxy=>⟨(h.2.1 x y hxy).1,(h.2.1 x y hxy).2.1,
    (h.2.1 x y hxy).2.2.1⟩,h.2.2⟩

/-- A forced native pair proves that removing the underlying edge
destroys perfect matching existence. -/
theorem native_forced_remove {V : Type*} {G : SimpleGraph V}
    {Z : Finset V} {a b : V}
    (hforce : ∀ R, NativePairing G Z R → R a b) :
    ¬NativePerfect (nativeRemove G a b) Z := by
  rintro ⟨R,hR⟩
  have he := hforce R (native_pairing_of_edge_removal hR)
  exact (hR.2.1 a b he).2.2.2 (Or.inl ⟨rfl,rfl⟩)

/-- Minimality in the native expansion is precisely preserved for
core edges and each arm edge is forced in the appropriate deletion.
The core proof uses existing native_expand_minimal_to_core in the
reverse direction, so there is no independently maintained solver. -/
theorem native_expand_minimal_of_core {C : Type*} (G : SimpleGraph C)
    (A : Finset I) (q : I→C)
    (hc : NativeMinimal G (fun k=>{q k})) :
    NativeMinimal (expand G A q) (fun k=>{expandedRoot A q k}) := by
  rintro (x|⟨i,b⟩) (y|⟨j,c⟩) hxy
  · obtain ⟨k,hk⟩ := hc x y hxy
    refine ⟨k,?_⟩
    rw [←expand_remove_core]
    exact fun h=>hk ((native_expand_perfect_iff (nativeRemove G x y) A q k).mp h)
  · obtain ⟨rfl,rfl⟩ := hxy
    exact ⟨j.val,native_forced_remove (fun R hR=>
      hR.1 _ _ (native_arm_inner_forced G A q j.val j.property hR))⟩
  · obtain ⟨rfl,rfl⟩ := hxy
    exact ⟨i.val,native_forced_remove (fun R hR=>
      native_arm_inner_forced G A q i.val i.property hR)⟩
  · obtain ⟨rfl,hbc⟩ := hxy
    obtain ⟨k,hki⟩ : ∃ k:I,k≠i.val := by
      by_cases h : i.val=0
      · exact ⟨1,by rw [h]; decide⟩
      · exact ⟨0,fun he=>h he.symm⟩
    refine ⟨k,native_forced_remove ?_⟩
    intro R hR
    have he := native_arm_outer_forced G A q k i hki.symm hR
    cases b <;> cases c <;> simp_all [hR.1 _ _ he]

/-- The native triangle's deletion pairing is the edge between the
other two marks. The only computation here is over the three labels,
not over graph instances. -/
def triPair (k : I) (x y : I) : Prop := x≠k ∧ y≠k ∧ x≠y

theorem triangle_core_pairing (k : I) :
    NativePairing TriangleCore {k} (triPair k) := by
  constructor
  · intro x y h
    exact ⟨h.2.1,h.1,h.2.2.symm⟩
  constructor
  · intro x y h
    exact ⟨by simpa using h.1,by simpa using h.2.1,h.2.2⟩
  · intro x hx
    have hx' : x≠k := by simpa using hx
    have hex : ∀ k x : I, x≠k →
        ∃ y : I, y≠k ∧ x≠y := by decide
    have hu : ∀ k x y z : I, x≠k → y≠k → x≠y → z≠k → x≠z → z=y := by decide
    obtain ⟨y,hy1,hy2⟩ := hex k x hx'
    refine ⟨y,⟨hx',hy1,hy2⟩,?_⟩
    intro z hz
    exact hu k x y z hx' hy1 hy2 hz.2.1 hz.2.2

theorem triangle_core_admissible : NativeAdmissible TriangleCore (fun k=>{id k}) :=
  fun k=>⟨triPair k,triangle_core_pairing k⟩

theorem triangle_core_minimal : NativeMinimal TriangleCore (fun k=>{id k}) := by
  intro a b hab
  have hthird : ∀ a b : I, a≠b → ∃ k : I, k≠a ∧ k≠b := by decide
  obtain ⟨k,hka,hkb⟩ := hthird a b hab
  refine ⟨k,native_forced_remove ?_⟩
  intro R hR
  obtain ⟨y,hy,_⟩ := hR.2.2 a (by simpa using hka.symm)
  obtain ⟨_,hn,he⟩ := hR.2.1 a y hy
  have hy1 : y≠k := by simpa using hn
  have only : ∀ a b k y : I, a≠b → k≠a → k≠b → y≠k → a≠y → y=b := by decide
  simpa [only a b k y hab hka hkb hy1 he] using hy

theorem singleton_core_admissible :
    NativeAdmissible SingletonCore (fun _=>{()}) := by
  intro k
  refine ⟨fun _ _=>False,?_⟩
  refine ⟨by simp,by simp,?_⟩
  intro x hx
  cases x
  simp at hx

theorem singleton_core_minimal :
    NativeMinimal SingletonCore (fun _=>{()}) := by
  intro x y h
  cases x
  cases y
  simp [SingletonCore] at h

theorem triangle_expanded_admissible (A : Finset I) :
    NativeAdmissible (TriangleGraph A) (fun i=>{TriangleRoot A i}) :=
  (native_expand_admissible_iff TriangleCore A id).mpr triangle_core_admissible

theorem triangle_expanded_minimal (A : Finset I) :
    NativeMinimal (TriangleGraph A) (fun i=>{TriangleRoot A i}) :=
  native_expand_minimal_of_core TriangleCore A id triangle_core_minimal

theorem singleton_expanded_admissible (c : Option I) :
    NativeAdmissible (SingletonGraph c) (fun i=>{SingletonRoot c i}) :=
  (native_expand_admissible_iff SingletonCore (starArms c) (fun _=>())).mpr singleton_core_admissible

theorem singleton_expanded_minimal (c : Option I) :
    NativeMinimal (SingletonGraph c) (fun i=>{SingletonRoot c i}) :=
  native_expand_minimal_of_core SingletonCore (starArms c) (fun _=>()) singleton_core_minimal

#print axioms core_shape_unrestricted
#print axioms last_step_basis_iff_reduced
#print axioms native_expand_minimal_of_core
#print axioms triangle_expanded_admissible
#print axioms triangle_expanded_minimal
#print axioms singleton_expanded_admissible
#print axioms singleton_expanded_minimal

end
end LovaszMin.BasisCatalog
