import LovaszBipartiteBasisGreg
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace LovaszMin.BipartiteBasis
open Classical BipartitePairing BipartiteStructure
open BipartiteDegrees BipartiteUpper
noncomputable section
universe u v

def removeIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a b : V) : nativeRemove G a b ≃g nativeRemove H (e a) (e b) where
  toEquiv := e.toEquiv
  map_rel_iff' := by intro x y; simp [nativeRemove,e.map_adj_iff,e.injective.eq_iff]

theorem Step.transportTarget {I : Type v} {A B C : MarkedGraph.{u,v} I}
    (h : Step A B) (e : B.G ≃g C.G) (hr : ∀ i,e (B.roots i)=C.roots i) : Step A C := by
  cases h with
  | edge a b he f hf =>
    exact Step.edge (e a) (e b) (e.map_adj_iff.mpr he) (f.trans (removeIso e a b))
      (fun i=>by change e (f (A.roots i))=C.roots i; rw [hf,hr])
  | pair f hf =>
    exact Step.pair (f.trans e) (fun i=>by change e (f (.inl (A.roots i)))=C.roots i; rw [hf,hr])
  | subdivision a b he f hf =>
    exact Step.subdivision a b he (f.trans e)
      (fun i=>by change e (f (.inl (A.roots i)))=C.roots i; rw [hf,hr])

theorem basis_pull_iso {I : Type v} {A B : MarkedGraph.{u,v} I}
    (e : A.G ≃g B.G) (hr : ∀ i,e (A.roots i)=B.roots i) (hB : Basis B) : Basis A := by
  apply (basis_iff_last A).mpr
  refine ⟨?_,?_⟩
  · intro i
    apply (perfect_iso e _).mpr
    rw [hr]
    exact hB.1 i
  · rintro ⟨C,hC,he⟩
    exact ((basis_iff_last B).mp hB).2 ⟨C,hC,he.transportTarget e hr⟩

/-- Fixed-root isomorphism to one subdivision of a native tree with
all unmarked old vertices high. These are precisely the labeled Greg
trees when the roots are identified with their distinct labels. -/
def GregRep {V : Type u} {I : Type v} [Fintype V] (G : SimpleGraph V) (roots : I→V) : Prop :=
  ∃ (A : Type u) (f : Fintype A) (T : SimpleGraph A) (rs : I→A)
    (e : onceSub T ≃g G),
    T.IsTree ∧ (∀ i,e (.inl (rs i))=roots i) ∧
      ∀ a,Unmarked rs a→3≤T.degree a

theorem bipartite_basis_iff_greg {V : Type u} {I : Type v} [Fintype V]
    (G : SimpleGraph V) (roots : I→V) (i0 : I) :
    NativeBipartite G ∧ Basis (mark G roots) ↔ GregRep G roots := by
  constructor
  · rintro ⟨hb,hB⟩
    obtain ⟨w,hw⟩ := (original_basis_iff_tree G roots i0).mp ⟨hb,hB⟩
    let T := fullTree w
    let rs (i : I) : Left w.c := ⟨roots i,w.root_left i⟩
    let e := onceSub_iso w hw
    refine ⟨Left w.c,inferInstance,T,rs,e,fullTree_isTree w hw,fun _=>rfl,?_⟩
    intro a hu
    have hun : Unmarked roots a.val := by
      intro i he
      exact hu i (Subtype.ext he)
    have hh := hw.2 a hun
    rw [nativeDegree_eq_mathlib] at hh
    have hdeg := e.degree_eq (.inl a)
    change G.degree a.val=(onceSub T).degree (.inl a) at hdeg
    rwa [hdeg,onceSub_degree] at hh
  · rintro ⟨A,f,T,rs,e,ht,hr,hhi⟩
    let := f
    have hB := greg_tree_basis ht rs i0 hhi
    refine ⟨?_,?_⟩
    · let c (v : V) := sideColor (e.symm v)
      refine ⟨c,?_⟩
      intro a b he
      have hh := e.symm.map_adj_iff.mpr he
      change sideColor (e.symm a) ≠ sideColor (e.symm b)
      obtain ⟨x,hx⟩ := e.symm.surjective (e.symm a)
      generalize ha : e.symm a = va at hh ⊢
      generalize hb : e.symm b = vb at hh ⊢
      cases va <;> cases vb <;> first | exact False.elim hh | simp [sideColor]
    · let P := mark (onceSub T) (Sum.inl ∘ rs)
      let Q := mark G roots
      let ei : Q.G ≃g P.G := e.symm
      exact basis_pull_iso ei (fun i=>by change e.symm (roots i)=Sum.inl (rs i); rw [←hr]; simp) hB

def BasisOrders (d : Nat) : Set Nat :=
  {n | ∃ (V : Type) (f : Fintype V) (G : SimpleGraph V) (roots : Fin d→V),
    Function.Injective roots ∧ NativeBipartite G ∧ Basis (mark G roots) ∧ Fintype.card V=n}

/-- Exact greatest order of the original bipartite r=1 basis, for d
distinct singleton deletion tests (fixed marks). -/
theorem basis_order_sharp (d : Nat) (hd : 0<d) :
    IsGreatest (BasisOrders d) (if d=1 then 1 else 4*d-5) := by
  refine ⟨maximal_basis_exists d hd,?_⟩
  rintro n ⟨V,f,G,rs,hinj,hb,hB,hc⟩
  let := f
  have hu := basis_order_bound G rs (⟨0,hd⟩ : Fin d) hb hB
  have hh : (Finset.univ.image rs).card=d := by
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  simpa [hh,hc] using hu

/-- At the sharp order, the unsubdivided native tree has exactly
the distinguished vertices as leaves, and all other vertices have
degree three. This is the usual full cubic tree of labeled leaves. -/
theorem maximal_basis_greg_degrees {V : Type u} {I : Type v} [Fintype V] [Fintype I]
    (G : SimpleGraph V) (roots : I→V) (i0 : I)
    (hb : NativeBipartite G) (hB : Basis (mark G roots))
    (hd : 2≤(Finset.univ.image roots).card)
    (hmax : Fintype.card V=4*(Finset.univ.image roots).card-5) :
    ∃ (A : Type u) (f : Fintype A) (T : SimpleGraph A) (rs : I→A)
      (e : onceSub T ≃g G), T.IsTree ∧ (∀ i,e (.inl (rs i))=roots i) ∧
      ∀ a,T.degree a=if Unmarked rs a then 3 else 1 := by
  obtain ⟨w,hw,hdeg⟩ := basis_maximal_degrees G roots i0 hb hB hd hmax
  let T := fullTree w
  let rs (i : I) : Left w.c := ⟨roots i,w.root_left i⟩
  let e := onceSub_iso w hw
  refine ⟨Left w.c,inferInstance,T,rs,e,fullTree_isTree w hw,fun _=>rfl,?_⟩
  intro a
  have heq : Unmarked roots a.val ↔ Unmarked rs a :=
    ⟨fun h i he=>h i (congrArg Subtype.val he),fun h i he=>h i (Subtype.ext he)⟩
  have hh := hdeg a
  rw [nativeDegree_eq_mathlib,heq] at hh
  have hdeg' := e.degree_eq (.inl a)
  change G.degree a.val=(onceSub T).degree (.inl a) at hdeg'
  rwa [hdeg',onceSub_degree] at hh

#print axioms bipartite_basis_iff_greg
#print axioms basis_order_sharp
#print axioms maximal_basis_greg_degrees
end
end LovaszMin.BipartiteBasis
