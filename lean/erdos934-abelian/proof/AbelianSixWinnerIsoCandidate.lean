/-
Erdos #934 cyclic-6 maximizing examples and orbit isomorphisms.
UNCOMPILED candidate, not a Lean acceptance statement. The 12 candidates
are copied from the existing cyclic6 receipt (SHA256
D22070833F3D5DD0787F43C222B9862DB4464297C097570F6363856355C2797D).
Unit multipliers and inverses checked only against those stored winners;
no graph enumeration was repeated. The absent-rejection corpus is not
invented: the existing receipt is an aggregate, not all negative witnesses.
-/
import AbelianSixLeeLiftCandidate

namespace Erdos934.AbelianSix
abbrev Cyclic38 := ZMod 38
abbrev TripleCode := ℕ × ℕ × ℕ

def triple38 (t : TripleCode) : Fin 3 → Cyclic38 :=
  fun i => if i=0 then t.1 else if i=1 then t.2.1 else t.2.2

def gen38 (t : TripleCode) : Finset Cyclic38 := signedFin (triple38 t)
abbrev graph38 (t : TripleCode) : SimpleGraph Cyclic38 :=
  SimpleGraph.addCayley (gen38 t : Set Cyclic38)

def repA : TripleCode := (1,7,11)
def repB : TripleCode := (1,8,12)

def winning38 : List TripleCode := [(1,7,11),(3,5,17),(9,13,15),(1,8,12),(2,3,14),(2,5,16),(4,6,9),(4,10,13),(6,10,15),(7,8,18),(11,12,18),(14,16,17)]

/-- Multiplication by a concrete unit as a real additive equivalence.
    The inverse equation is an explicit obligation, not a claim that all
    nonzero residues are units (38 is composite). -/
def multiplyEquiv38 (k l : Cyclic38) (hk : k*l=1) :
    Cyclic38 ≃+ Cyclic38 where
  toFun x := k*x
  invFun x := l*x
  left_inv x := by
    change l * (k*x) = x
    rw [← mul_assoc, mul_comm l k, hk, one_mul]
  right_inv x := by
    change k * (l*x) = x
    rw [← mul_assoc, hk, one_mul]
  map_add' := mul_add k

/-- Additive equivalence of groups and transported generators gives
    an actual Mathlib Cayley graph isomorphism. -/
def native_cayley_iso {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (S : Set G) :
      SimpleGraph.addCayley S ≃g SimpleGraph.addCayley (e '' S) :=
  { e.toEquiv with
    map_rel_iff' := by
      intro u v
      have hm (x : G) : e x ∈ e '' S ↔ x ∈ S := by
        constructor
        · rintro ⟨y,hy,he⟩
          exact (e.injective he) ▸ hy
        · intro hx; exact ⟨x,hx,rfl⟩
      change (SimpleGraph.addCayley (e '' S)).Adj (e u) (e v) ↔ (SimpleGraph.addCayley S).Adj u v
      simp only [SimpleGraph.addCayley_adj, ← map_neg, ← map_add, hm,
        ne_eq, e.injective.eq_iff] }

/-- Explicit action on the actual inverse-closed set must be proved, hence
    neither sorted-code equality nor membership in a stored orbit is trusted. -/
def orbitIso (t₁ t₂ : TripleCode) (k l : Cyclic38) (hk : k*l=1)
    (hs : (gen38 t₁).image (fun x => k*x) = gen38 t₂) :
    graph38 t₁ ≃g graph38 t₂ := by
  let e := multiplyEquiv38 k l hk
  have hm : e '' (gen38 t₁ : Set Cyclic38) = (gen38 t₂ : Set Cyclic38) := by
    rw [← Finset.coe_image]
    change ((gen38 t₁).image (fun x => k*x) : Set Cyclic38) = (gen38 t₂ : Set Cyclic38)
    rw [hs]
  change SimpleGraph.addCayley (gen38 t₁ : Set Cyclic38) ≃g SimpleGraph.addCayley (gen38 t₂ : Set Cyclic38)
  rw [← hm]
  exact native_cayley_iso e (gen38 t₁ : Set Cyclic38)

/-- Exactly the listed winners are *covered* by these two explicit
    native graph isomorphisms. Not a completeness claim about the
    unlisted candidates: that needs the separate rejection census. -/
theorem listed_winner_iso (t : TripleCode) (ht : t ∈ winning38) :
    Nonempty (graph38 repA ≃g graph38 t) ∨ Nonempty (graph38 repB ≃g graph38 t) := by
  simp only [winning38,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨orbitIso (1,7,11) (1,7,11) 1 1 (by decide) (by decide)⟩
  · exact Or.inl ⟨orbitIso (1,7,11) (3,5,17) 3 13 (by decide) (by decide)⟩
  · exact Or.inl ⟨orbitIso (1,7,11) (9,13,15) 9 17 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso (1,8,12) (1,8,12) 1 1 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso (1,8,12) (2,3,14) 3 13 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso (1,8,12) (2,5,16) 5 23 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso (1,8,12) (4,6,9) 9 17 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso (1,8,12) (4,10,13) 13 3 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso (1,8,12) (6,10,15) 15 33 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso (1,8,12) (7,8,18) 7 11 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso (1,8,12) (11,12,18) 11 7 (by decide) (by decide)⟩
  · exact Or.inr ⟨orbitIso (1,8,12) (14,16,17) 17 9 (by decide) (by decide)⟩

theorem gen38_neg_closed (t : TripleCode) :
    ∀ x ∈ (gen38 t : Set Cyclic38), -x ∈ (gen38 t : Set Cyclic38) := by
  change ∀ x ∈ (signedFin (triple38 t) : Set Cyclic38),
    -x ∈ (signedFin (triple38 t) : Set Cyclic38)
  rw [signedFin_coe]
  rintro x ⟨i,rfl|rfl⟩
  · exact ⟨i,Or.inr rfl⟩
  · exact ⟨i,Or.inl (neg_neg _)⟩

/- Two positive exact coverage controls. Fin3 × Fin3 × ZMod38, no graph
   BFS and no search for alternative winners. All point predicates are
   the actual core finite-set operations and are linked by Nine ↔ Covers. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem repA_points : ∀ (i j : Fin 3) (x : Cyclic38),
    Point (triple38 repA) i j x := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem repB_points : ∀ (i j : Fin 3) (x : Cyclic38),
    Point (triple38 repB) i j x := by decide

theorem repA_native_line_bound :
    ∀ e f : (graph38 repA).edgeSet, (graph38 repA).lineGraph.edist e f ≤ 3 := by
  apply covers_imp_native_line_bound (by decide) (gen38_neg_closed repA)
  change Covers (signedFin (triple38 repA) : Set Cyclic38)
  rw [signedFin_coe]
  apply (nine_iff_covers _).mp
  intro i j x
  exact (point_iff_four _ _ _ _).mp (repA_points i j x)

theorem repB_native_line_bound :
    ∀ e f : (graph38 repB).edgeSet, (graph38 repB).lineGraph.edist e f ≤ 3 := by
  apply covers_imp_native_line_bound (by decide) (gen38_neg_closed repB)
  change Covers (signedFin (triple38 repB) : Set Cyclic38)
  rw [signedFin_coe]
  apply (nine_iff_covers _).mp
  intro i j x
  exact (point_iff_four _ _ _ _).mp (repB_points i j x)

theorem repA_gen_card : (gen38 repA).card = 6 := by decide
theorem repB_gen_card : (gen38 repB).card = 6 := by decide

/-- Use the actual 2-colouring function and native graph adjacency,
    without any assumption that graph isomorphisms preserve the group. -/
def parity38 (x : Cyclic38) : Bool := decide (x.val % 2 = 0)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem repA_color :
    ∀ u v : Cyclic38, (graph38 repA).Adj u v → parity38 u ≠ parity38 v := by decide

private theorem repB_01 : (graph38 repB).Adj 0 1 := by decide
private theorem repB_12 : (graph38 repB).Adj 1 2 := by decide
private theorem repB_2_14 : (graph38 repB).Adj 2 14 := by decide
private theorem repB_14_26 : (graph38 repB).Adj 14 26 := by decide
private theorem repB_26_0 : (graph38 repB).Adj 26 0 := by decide

private theorem no_odd_bool_cycle : ∀ a b c d e : Bool,
    a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a → False := by
  intro a b c d e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Non-isomorphism is graph-intrinsic: a two-colouring would be
    transported to the actual odd closed walk 0,1,2,14,26,0. -/
theorem two_representatives_noniso : ¬ Nonempty (graph38 repA ≃g graph38 repB) := by
  rintro ⟨e⟩
  let c : Cyclic38 → Bool := fun v => parity38 (e.symm v)
  have h (u v : Cyclic38) (ha : (graph38 repB).Adj u v) : c u ≠ c v :=
    repA_color (e.symm u) (e.symm v) (e.symm.toHom.map_adj ha)
  exact no_odd_bool_cycle (c 0) (c 1) (c 2) (c 14) (c 26)
    (h _ _ repB_01) (h _ _ repB_12) (h _ _ repB_2_14)
    (h _ _ repB_14_26) (h _ _ repB_26_0)

#print axioms listed_winner_iso
#print axioms repA_native_line_bound
#print axioms repB_native_line_bound
#print axioms two_representatives_noniso

end Erdos934.AbelianSix
