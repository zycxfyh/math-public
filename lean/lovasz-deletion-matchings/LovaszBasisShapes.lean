/-
Native canonical families for Lovasz singleton-root basis catalog (r=1,t=3).
UNCOMPILED candidate: these are actual SimpleGraph objects and native
isomorphism relations, not a result from re-enumerating the stored 12 graphs.
The universal basis → arm compression → core proof is a separate obligation.
-/
import LovaszBasisCore
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum

namespace LovaszMin.BasisCatalog

abbrev ArmIdx (A : Finset I) := {i : I // i ∈ A}
abbrev ExpandedV (C : Type*) (A : Finset I) := C ⊕ (ArmIdx A × Bool)

/-- An extension by length-two arms. Each new marked leaf and each
    intervening midvertex is a distinct native sum-type vertex. -/
def expandedAdj {C : Type*} (H : SimpleGraph C) (A : Finset I)
    (q : I → C) : ExpandedV C A → ExpandedV C A → Prop
  | .inl x, .inl y => H.Adj x y
  | .inl x, .inr (i,b) => b=true ∧ x=q i.val
  | .inr (i,b), .inl x => b=true ∧ x=q i.val
  | .inr (i,b), .inr (j,c) => i=j ∧ b≠c

def expand {C : Type*} (H : SimpleGraph C) (A : Finset I)
    (q : I → C) : SimpleGraph (ExpandedV C A) where
  Adj := expandedAdj H A q
  symm := by
    constructor
    rintro (a|⟨i,b⟩) (c|⟨j,d⟩) h
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless := by
    constructor
    rintro (a|⟨i,b⟩) h
    · exact H.ne_of_adj h rfl
    · exact h.2 rfl

def expandedRoot {C : Type*} (A : Finset I) (q : I → C) (i : I) :
    ExpandedV C A :=
  if hi : i∈A then .inr (⟨i,hi⟩,false) else .inl (q i)

theorem arm_root_neighbor {C : Type*} (H : SimpleGraph C) (A : Finset I)
    (q : I → C) (i : ArmIdx A) (x : ExpandedV C A) :
    (expand H A q).Adj (.inr (i,false)) x ↔ x=.inr (i,true) := by
  rcases x with c | ⟨j,b⟩
  · simp [expand,expandedAdj]
  · cases b <;> simp [expand,expandedAdj,eq_comm]

theorem arm_middle_neighbors {C : Type*} (H : SimpleGraph C) (A : Finset I)
    (q : I → C) (i : ArmIdx A) (x : ExpandedV C A) :
    (expand H A q).Adj (.inr (i,true)) x ↔
      x=.inl (q i.val) ∨ x=.inr (i,false) := by
  rcases x with c | ⟨j,b⟩
  · simp [expand,expandedAdj]
  · cases b <;> simp [expand,expandedAdj,eq_comm]

/-- A root's original leaf status is the intrinsic invariant that
    distinguishes two different arm subsets within a fixed core kind. -/
def IsLeafG {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ w : V, ∀ z, G.Adj v z ↔ z=w

theorem leaf_iff_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : IsLeafG G v ↔ IsLeafG H (e v) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨e w, fun z => ?_⟩
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [e.map_adj_iff,hw]
    exact ⟨fun h => congrArg e h, fun h=>e.injective h⟩
  · rintro ⟨w,hw⟩
    obtain ⟨x,rfl⟩ := e.surjective w
    refine ⟨x,fun z => ?_⟩
    rw [←e.map_adj_iff,hw]
    exact ⟨fun h=>e.injective h,fun h => congrArg e h⟩

theorem armed_root_leaf {C : Type*} (H : SimpleGraph C) (A : Finset I)
    (q : I → C) {i : I} (hi : i∈A) :
    IsLeafG (expand H A q) (expandedRoot A q i) := by
  simp only [expandedRoot,dif_pos hi]
  exact ⟨.inr (⟨i,hi⟩,true),arm_root_neighbor H A q ⟨i,hi⟩⟩

theorem expanded_card {C : Type*} [Fintype C] (A : Finset I) :
    Fintype.card (ExpandedV C A) = Fintype.card C + 2*A.card := by
  simp [ExpandedV,ArmIdx,Fintype.card_sum,Fintype.card_prod,Nat.mul_comm]

def TriangleCore : SimpleGraph I := ⊤
def SingletonCore : SimpleGraph Unit := ⊥
def TriangleGraph (A : Finset I) := expand TriangleCore A id

/-- some i means the single central vertex is itself root i;
    none means all three roots are the ends of arms. -/
def starArms : Option I → Finset I
  | none => Finset.univ
  | some i => Finset.univ.erase i

def SingletonGraph (c : Option I) :=
  expand SingletonCore (starArms c) (fun _ => ())

def TriangleRoot (A : Finset I) (i : I) := expandedRoot A id i
def SingletonRoot (c : Option I) (i : I) :=
  expandedRoot (starArms c) (fun _ => ()) i

private theorem two_others :
    ∀ i : I, ∃ j k : I, j≠k ∧ j≠i ∧ k≠i := by decide

theorem triangle_root_leaf_iff (A : Finset I) (i : I) :
    IsLeafG (TriangleGraph A) (TriangleRoot A i) ↔ i∈A := by
  constructor
  · intro h
    by_contra hn
    simp only [TriangleRoot, expandedRoot, dif_neg hn] at h
    obtain ⟨j,k,hjk,hji,hki⟩ := two_others i
    have hj : (TriangleGraph A).Adj (.inl i) (.inl j) := by
      simpa [TriangleGraph,TriangleCore,expand,expandedAdj] using hji.symm
    have hk : (TriangleGraph A).Adj (.inl i) (.inl k) := by
      simpa [TriangleGraph,TriangleCore,expand,expandedAdj] using hki.symm
    obtain ⟨w,hw⟩ := h
    exact hjk (Sum.inl.inj (((hw _).mp hj).trans ((hw _).mp hk).symm))
  · exact armed_root_leaf TriangleCore A id

theorem singleton_root_leaf_iff (c : Option I) (i : I) :
    IsLeafG (SingletonGraph c) (SingletonRoot c i) ↔ i∈starArms c := by
  constructor
  · intro h
    by_contra hn
    have hc : c=some i := by
      cases c with
      | none => simp [starArms] at hn
      | some j => simp [starArms] at hn; simp [hn]
    subst c
    simp only [SingletonRoot,expandedRoot,dif_neg hn] at h
    obtain ⟨j,k,hjk,hji,hki⟩ := two_others i
    let j' : ArmIdx (starArms (some i)) := ⟨j,by simp [starArms,hji]⟩
    let k' : ArmIdx (starArms (some i)) := ⟨k,by simp [starArms,hki]⟩
    have hj : (SingletonGraph (some i)).Adj (.inl ()) (.inr (j',true)) := by
      simp [SingletonGraph,expand,expandedAdj]
    have hk : (SingletonGraph (some i)).Adj (.inl ()) (.inr (k',true)) := by
      simp [SingletonGraph,expand,expandedAdj]
    obtain ⟨w,hw⟩ := h
    have hEq := ((hw _).mp hj).trans ((hw _).mp hk).symm
    have hsub := congrArg Prod.fst (Sum.inr.inj hEq)
    exact hjk (congrArg Subtype.val hsub)
  · exact armed_root_leaf SingletonCore (starArms c) (fun _ => ())

/-- This is the native graph equivalent of having a 3-cycle;
    looplessness already makes the three vertices distinct. -/
def HasTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ u v w, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u

/-- No outer root or middle vertex in a pendant length-two arm can
    participate in a triangle. -/
theorem expanded_triangle_vertex_core {C : Type*}
    (H : SimpleGraph C) (A : Finset I) (q : I → C)
    {u v w : ExpandedV C A}
    (huv : (expand H A q).Adj u v) (hvw : (expand H A q).Adj v w)
    (hwu : (expand H A q).Adj w u) :
    ∃ c : C, u=.inl c := by
  rcases u with c | ⟨i,b⟩
  · exact ⟨c,rfl⟩
  · exfalso
    cases b
    · have hv := (arm_root_neighbor H A q i v).mp huv
      have hw := (arm_root_neighbor H A q i w).mp hwu.symm
      subst v
      subst w
      exact (expand H A q).ne_of_adj hvw rfl
    · have hv := (arm_middle_neighbors H A q i v).mp huv
      have hw := (arm_middle_neighbors H A q i w).mp hwu.symm
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact (expand H A q).ne_of_adj hvw rfl
      · simp [expand,expandedAdj] at hvw
      · simp [expand,expandedAdj] at hvw
      · exact (expand H A q).ne_of_adj hvw rfl

theorem expanded_triangle_iff {C : Type*} (H : SimpleGraph C) (A : Finset I)
    (q : I → C) : HasTriangle (expand H A q) ↔ HasTriangle H := by
  constructor
  · rintro ⟨u,v,w,huv,hvw,hwu⟩
    obtain ⟨a,rfl⟩ := expanded_triangle_vertex_core H A q huv hvw hwu
    obtain ⟨b,rfl⟩ := expanded_triangle_vertex_core H A q hvw hwu huv
    obtain ⟨c,rfl⟩ := expanded_triangle_vertex_core H A q hwu huv hvw
    exact ⟨a,b,c,huv,hvw,hwu⟩
  · rintro ⟨a,b,c,hab,hbc,hca⟩
    exact ⟨.inl a,.inl b,.inl c,hab,hbc,hca⟩

theorem has_triangle_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasTriangle G ↔ HasTriangle H := by
  constructor
  · rintro ⟨u,v,w,huv,hvw,hwu⟩
    exact ⟨e u,e v,e w,e.map_adj_iff.mpr huv,e.map_adj_iff.mpr hvw,e.map_adj_iff.mpr hwu⟩
  · rintro ⟨u,v,w,huv,hvw,hwu⟩
    exact ⟨e.symm u,e.symm v,e.symm w,e.symm.map_adj_iff.mpr huv,
      e.symm.map_adj_iff.mpr hvw,e.symm.map_adj_iff.mpr hwu⟩

/-- Native rooted isomorphisms fixing the three labeled vertices
    pointwise cannot identify two different arm-indicator sets. -/
theorem triangle_shape_injective {A B : Finset I}
    (e : TriangleGraph A ≃g TriangleGraph B)
    (hr : ∀ i, e (TriangleRoot A i)=TriangleRoot B i) : A=B := by
  ext i
  rw [←triangle_root_leaf_iff A i,leaf_iff_iso e,hr i,triangle_root_leaf_iff B i]

theorem starArms_injective : Function.Injective starArms := by
  intro a b he
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have h : j∈starArms none := by simp [starArms]
      rw [he] at h
      simp [starArms] at h
  | some i =>
    cases b with
    | none =>
      have h : i∈starArms none := by simp [starArms]
      rw [←he] at h
      simp [starArms] at h
    | some j =>
      have h : i∉starArms (some i) := by simp [starArms]
      rw [he] at h
      simpa [starArms] using h

theorem singleton_shape_injective {a b : Option I}
    (e : SingletonGraph a ≃g SingletonGraph b)
    (hr : ∀ i, e (SingletonRoot a i)=SingletonRoot b i) : a=b := by
  apply starArms_injective
  ext i
  rw [←singleton_root_leaf_iff a i,leaf_iff_iso e,hr i,singleton_root_leaf_iff b i]

theorem triangle_not_singleton (A : Finset I) (c : Option I) :
    IsEmpty (TriangleGraph A ≃g SingletonGraph c) := by
  refine ⟨fun e => ?_⟩
  have hT : HasTriangle (TriangleGraph A) := by
    apply (expanded_triangle_iff TriangleCore A id).mpr
    exact ⟨0,1,2,by simp [TriangleCore],by simp [TriangleCore],by simp [TriangleCore]⟩
  have hS := (has_triangle_iso e).mp hT
  have hs := (expanded_triangle_iff SingletonCore (starArms c) (fun _ => ())).mp hS
  rcases hs with ⟨a,b,c,ha,_,_⟩
  cases a; cases b; exact SingletonCore.ne_of_adj ha rfl

/-- Explicit parameter reindexing uses Mathlib's native graph isomorphism,
    not a graph-specific equivalence verifier. If a core isomorphism
    transports every attachment and a root permutation transports the
    arm set, it lifts to an isomorphism of the restored original shapes. -/
def armEquiv {A B : Finset I} (p : I≃I)
    (h : A.map p.toEmbedding=B) : ArmIdx A ≃ ArmIdx B where
  toFun a := ⟨p a.val, by rw [←h]; exact Finset.mem_map.mpr ⟨a.val,a.property,rfl⟩⟩
  invFun b := ⟨p.symm b.val, by
      have hb : b.val ∈ A.map p.toEmbedding := by rw [h]; exact b.property
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hb
      have hx' : x=p.symm b.val := p.injective (by simpa using he)
      rwa [←hx']⟩
  left_inv a := by ext; simp
  right_inv b := by ext; simp

def expandIso {C D : Type*} {G : SimpleGraph C} {H : SimpleGraph D}
    {A B : Finset I} {q : I→C} {r : I→D}
    (ec : G ≃g H) (p : I≃I) (hA : A.map p.toEmbedding=B)
    (hq : ∀ i, ec (q i)=r (p i)) :
    expand G A q ≃g expand H B r where
  __ := Equiv.sumCongr ec.toEquiv (Equiv.prodCongr (armEquiv p hA) (Equiv.refl Bool))
  map_rel_iff' := by
    rintro (u|⟨i,b⟩) (v|⟨j,c⟩)
    · exact ec.map_adj_iff
    · change (c=true ∧ ec u=r (p j.val)) ↔ (c=true ∧ u=q j.val)
      rw [←hq j.val]
      simp [ec.injective.eq_iff]
    · change (b=true ∧ ec v=r (p i.val)) ↔ (b=true ∧ v=q i.val)
      rw [←hq i.val]
      simp [ec.injective.eq_iff]
    · change (armEquiv p hA i=armEquiv p hA j ∧ b≠c) ↔ (i=j ∧ b≠c)
      exact and_congr ⟨fun h=>(armEquiv p hA).injective h,congrArg (armEquiv p hA)⟩ Iff.rfl

theorem expandIso_root {C D : Type*} {G : SimpleGraph C} {H : SimpleGraph D}
    {A B : Finset I} {q : I→C} {r : I→D} (ec : G ≃g H) (p : I≃I)
    (hA : A.map p.toEmbedding=B) (hq : ∀ i, ec (q i)=r (p i))
    (i : I) :
    expandIso ec p hA hq (expandedRoot A q i)=expandedRoot B r (p i) := by
  have hmem : p i∈B ↔ i∈A := by
    rw [←hA]
    simp
  by_cases hi : i∈A
  · have hj := hmem.mpr hi
    simp [expandedRoot,hi,hj,expandIso,armEquiv]
  · have hj : p i∉B := fun h => hi (hmem.mp h)
    simp [expandedRoot,hi,hj,expandIso,hq]

/-- Conditional core-decomposition data. An actual graph is represented by
    the native expanded graph and a rooted native isomorphism. A basis
    proof must construct this data, not simply posit it. -/
structure ArmCompression {V C : Type*} (G : SimpleGraph V) (root : I→V) where
  H : SimpleGraph C
  arms : Finset I
  q : I→C
  iso : expand H arms q ≃g G
  root_eq : ∀ i, iso (expandedRoot arms q i)=root i

/-- Twelve finite signatures: eight triangle arm subsets and four
    singleton centers. This counts signatures, not graph candidates;
    exhaustiveness requires constructing ArmCompression from basis. -/
abbrev Signature := Finset I ⊕ Option I

def signatureOrder : Signature → ℕ
  | .inl A => 3+2*A.card
  | .inr c => 1+2*(starArms c).card

theorem signatures_count : Fintype.card Signature = 12 := by
  norm_num [Signature,Fintype.card_sum,Fintype.card_finset,Fintype.card_option]

theorem triangle_order (A : Finset I) :
    Fintype.card (ExpandedV I A) = signatureOrder (.inl A) := by
  simp [signatureOrder,Nat.mul_comm]

theorem singleton_order (c : Option I) :
    Fintype.card (ExpandedV Unit (starArms c)) = signatureOrder (.inr c) := by
  simp [signatureOrder,Nat.mul_comm]

/-- Kernel computation over the twelve signature parameters only;
    no old graph/matching enumeration is being repeated. -/
theorem signature_order_counts :
    (Finset.univ.filter (fun s : Signature => signatureOrder s=3)).card=1 ∧
    (Finset.univ.filter (fun s : Signature => signatureOrder s=5)).card=6 ∧
    (Finset.univ.filter (fun s : Signature => signatureOrder s=7)).card=4 ∧
    (Finset.univ.filter (fun s : Signature => signatureOrder s=9)).card=1 := by
  decide


/-- Exact labels inherited from the existing result.json, not newly
    enumerated graphs. Triangle signatures list which of the three marks
    are leaves; singleton signatures give the marked center if present. -/
def storedCatalog : List (String × Signature) :=
  [("B1",.inl ∅),("B2",.inl {0}),("B3",.inl {1}),("B4",.inl {2}),
   ("B5",.inr (some 1)),("B6",.inr (some 0)),("B7",.inr (some 2)),
   ("B8",.inr none),("B9",.inl {0,2}),("B10",.inl {1,2}),
   ("B11",.inl {0,1}),("B12",.inl {0,1,2})]

theorem stored_signatures_nodup : (storedCatalog.map Prod.snd).Nodup := by decide
theorem stored_signatures_cover :
    (storedCatalog.map Prod.snd).toFinset=(Finset.univ : Finset Signature) := by decide

/-- Root-permutation class parameter; the Bool discriminant remembers
    triangle versus singleton; the two families have 4 and 2 choices. -/
def permutationKey : Signature → Bool × ℕ
  | .inl A => (true,A.card)
  | .inr c => (false,(starArms c).card)

theorem permutation_keys_count :
    ((Finset.univ : Finset Signature).image permutationKey).card=6 := by decide

/-- Only a finite permutations-of-three check, not candidate graphs.
    expandIso gives the graph-theoretic sufficiency when the core
    attachment permutation is also respected. -/
theorem equal_arm_count_permutation :
    ∀ A B : Finset I, A.card=B.card →
      ∃ p : Equiv.Perm I, A.map p.toEmbedding=B := by decide

/-
Remaining composition obligations:
* Construct ArmCompression for any original basis graph using the local
  matching/forced-edge lemmas in LovaszBasisCore, prove matching
  correspondence and edge-minimality of H by explicitly restricting and
  extending three perfect matchings; use the actual native
  LovaszMin.nativePerfect_iff_subgraphMatching theorem at the boundary.
* Prove He basis-reduction assumptions (IndependentU/NoFreeK2) from
  inverse operations and prove the needed |D| bound or Lemma 2.3.
* If H has 3 vertices, q injective and all edges between distinct
  vertices, q itself gives the appropriate core isomorphism to TriangleCore.
  If H has 1 vertex, injectivity of the original roots implies at most
  one non-armed index, hence arms=starArms c; the core isomorphism to
  SingletonCore is unique. expandIso transports all roots and edges.
* Verify the two canonical native families satisfy the author's exact
  basis predicate, not merely matching existence. The leaf invariants
  and triangle_not_singleton above ensure no duplicates once admissibility,
  minimality and reverse basis obligations are proven. For permutation
  classes complete the native expandIso constructions for equal arm count.
-/

#print axioms arm_root_neighbor
#print axioms arm_middle_neighbors
#print axioms triangle_root_leaf_iff
#print axioms singleton_root_leaf_iff
#print axioms expanded_triangle_iff
#print axioms triangle_shape_injective
#print axioms singleton_shape_injective
#print axioms triangle_not_singleton
#print axioms expandIso_root
#print axioms signatures_count
#print axioms signature_order_counts
#print axioms stored_signatures_nodup
#print axioms stored_signatures_cover
#print axioms permutation_keys_count
#print axioms equal_arm_count_permutation
end LovaszMin.BasisCatalog
