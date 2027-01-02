import WildRamseyTwoLayer

namespace WildRamseyCanonicalPrefix
open Classical WildRamseyOrderedBlocks WildRamseySameColour
open WildRamseyMaximumBridge WildRamseyTwoLayer
noncomputable section
variable {Y : Type*}

/-- On Fin q, pair consecutive points; the last point is unmatched only
    for odd q. This is a native subgraph, not merely designated wild edges. -/
def canonicalMatching (q : ℕ) : (SimpleGraph.completeGraph (Fin q)).Subgraph where
  verts := {x | x.val < 2*(q/2)}
  Adj x y := x.val/2=y.val/2 ∧ x≠y
  adj_sub := fun h=>(SimpleGraph.top_adj _ _).mpr h.2
  edge_vert := by
    intro x y h
    have hx := x.isLt
    have hy := y.isLt
    have hn : x.val≠y.val := fun he=>h.2 (Fin.ext he)
    change x.val < 2*(q/2)
    omega
  symm := ⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩

theorem canonical_matching (q : ℕ) : (canonicalMatching q).IsMatching := by
  intro x hx
  change x.val < 2*(q/2) at hx
  let j := if x.val%2=0 then x.val+1 else x.val-1
  have hj : j<q := by
    dsimp [j]
    split <;> omega
  let y : Fin q := ⟨j,hj⟩
  have hy : (canonicalMatching q).Adj x y := by
    change x.val/2=j/2 ∧ x≠y
    constructor
    · dsimp [j]; split <;> omega
    · intro h
      have hh := congrArg Fin.val h
      change x.val=j at hh
      dsimp [j] at hh
      split at hh <;> omega
  refine ⟨y,hy,?_⟩
  intro z hz
  apply Fin.ext
  have hh := hz.1
  have hn : x.val≠z.val := fun h=>hz.2 (Fin.ext h)
  change z.val=j
  dsimp [j]
  split <;> omega

theorem canonical_support_card (q : ℕ) :
    Nat.card (canonicalMatching q).verts=2*(q/2) := by
  let e : (canonicalMatching q).verts ≃ Fin (2*(q/2)) :=
    { toFun := fun x=>⟨x.val.val,x.property⟩
      invFun := fun x=>⟨⟨x.val,by have h:=x.isLt;omega⟩,x.isLt⟩
      left_inv := fun _=>Subtype.ext (Fin.ext rfl)
      right_inv := fun _=>Fin.ext rfl }
  exact Nat.card_eq_of_equiv_fin e

theorem canonical_is_maximum (q : ℕ) : Maximum (canonicalMatching q) := by
  apply (maximum_iff_support _).mpr
  refine ⟨canonical_matching q,?_⟩
  intro N hn
  have hN := support_le N
  rw [←twice_edges N hn] at hN
  simp only [Fintype.card_fin] at hN
  rw [canonical_support_card,←twice_edges N hn]
  omega

/-- This map makes an arbitrary short prefix of the paired doubled
    coloring. The final odd point has no partner in the prefix. -/
def pairMap (q n : ℕ) (hq : q≤2*n) (x : Fin q) : Sum (Fin n) (Fin n) :=
  let a : Fin n := ⟨x.val/2,by have h:=x.isLt;omega⟩
  if x.val%2=0 then .inl a else .inr a

theorem pairMap_coord (q n : ℕ) (hq : q≤2*n) (x : Fin q) :
    (coord (pairMap q n hq x)).val=x.val/2 := by
  unfold pairMap
  split <;> rfl

theorem pairMap_side (q n : ℕ) (hq : q≤2*n) (x : Fin q) :
    side (pairMap q n hq x)=(if x.val%2=0 then false else true) := by
  unfold pairMap
  split <;> rfl

theorem pairMap_injective (q n : ℕ) (hq : q≤2*n) :
    Function.Injective (pairMap q n hq) := by
  intro x y h
  have hhalf := congrArg (fun z=> (coord z).val) h
  rw [pairMap_coord,pairMap_coord] at hhalf
  have hside := congrArg side h
  rw [pairMap_side,pairMap_side] at hside
  apply Fin.ext
  split at hside <;> split at hside <;> simp_all <;> omega

theorem pairMap_wild (q n : ℕ) (hq : q≤2*n) {x y : Fin q}
    (h : (canonicalMatching q).Adj x y) :
    flipLayer (pairMap q n hq x)=pairMap q n hq y := by
  have hhalf := h.1
  have hne : x.val≠y.val := fun hh=>h.2 (Fin.ext hh)
  unfold pairMap
  split <;> split
  · omega
  · simp only [flipLayer,Sum.inr.injEq]
    exact Fin.ext hhalf
  · simp only [flipLayer,Sum.inl.injEq]
    exact Fin.ext hhalf
  · omega

/-- All short prefixes of the doubled host fail, with a native original
    maximum matching even at odd host orders. -/
theorem all_prefix_bad (H : SimpleGraph Y) (hn : Nonbipartite H)
    (hi : MatchingImmune H) (k n : ℕ) (hbad : ¬RamseyAt H k n)
    (q : ℕ) (hq : q≤2*n) : ¬WildRamseyAt H (k+1) q := by
  classical
  intro hr
  unfold RamseyAt at hbad
  push_neg at hbad
  obtain ⟨c,hc,hcBad⟩ := hbad
  let e := pairMap q n hq
  let M := canonicalMatching q
  let C (a b : Fin q) := layerColour c (e a) (e b)
  have hC (a b : Fin q) : C a b=C b a := layer_sym c hc _ _
  obtain ⟨i,f,hf,ha⟩ := hr M (canonical_is_maximum q) C hC
  have he := pairMap_injective q n hq
  apply layer_bad H hn (immunity_no_matching_cut H hi) c hc hcBad i
  refine ⟨e∘f,he.comp hf,?_⟩
  intro x y hxy
  have hh := ha x y hxy
  refine ⟨fun h=>hh.1 (he h),?_⟩
  rcases hh.2 with h|h
  · exact Or.inl h
  · exact Or.inr (pairMap_wild q n hq h)

/-- Exact numerical inequality between the original least thresholds.
    It uses no monotonicity assertion for WildRamseyAt. Ordinary existence
    and leastness can later be supplied by an independent native theorem. -/
theorem original_least_doubled_bound (H : SimpleGraph Y) (hn : Nonbipartite H)
    (hi : MatchingImmune H) (k r w : ℕ) (hr : 0<r)
    (hR : IsLeast {n | RamseyAt H k n} r)
    (hW : IsLeast {n | WildRamseyAt H (k+1) n} w) :
    2*r-1≤w := by
  have hbad : ¬RamseyAt H k (r-1) := by
    intro h
    have hh := hR.2 (show r-1∈{n | RamseyAt H k n} from h)
    omega
  by_contra h
  have hw : w≤2*(r-1) := by omega
  exact all_prefix_bad H hn hi k (r-1) hbad w hw hW.1

/-- Nonvacuity negative: the canonical odd prefix of length three cannot
    saturate the third point, but its first two points really are paired. -/
theorem odd_prefix_control :
    (canonicalMatching 3).Adj 0 1 ∧
      (2 : Fin 3)∉(canonicalMatching 3).verts := by
  constructor
  · change 0/2=1/2 ∧ (0 : Fin 3)≠1
    decide
  · change ¬ 2<2*(3/2)
    decide

#print axioms canonical_matching
#print axioms canonical_support_card
#print axioms canonical_is_maximum
#print axioms pairMap_injective
#print axioms pairMap_wild
#print axioms all_prefix_bad
#print axioms original_least_doubled_bound
#print axioms odd_prefix_control
end
end WildRamseyCanonicalPrefix
