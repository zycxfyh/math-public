/- UNCOMPILED top-level candidate. Exact finite height-four family, original
   DaTree / FamilyDaEvaluates / Möbius predicates and disjoint/contained guards.
   ArXiv:2608.27416v2 already proves existence mathematically; this is a
   prospective independent mechanisation for one fixed prime, using a
   different finite translation-counting and linear-residual proof.
-/
import Height4ActualBlockingDraft
set_option autoImplicit false

namespace NCIHeight4.Sharp
open NCIHeight3.Poset
open NCIHeight4
open NCIHeight4.Affine
open NCIHeight4.Counting
open NCIHeight4.Mobius (P)
open NCIHeight4.Family (point presentation)
open NCIHeight4.Block
noncomputable section
attribute [local instance] Classical.propDecidable

local instance primeFact : Fact (Nat.Prime 100003) := ⟨fixedPrime⟩
abbrev Pt := PrimeField × PrimeField
abbrev Ln := AffineLine PrimeField

/-- The existing point type is the actual union of the finite family.
    Every proper lattice member is an intersection of members and all
    intersections land in the same presentation. Height is in strict edges,
    with both the upper and lower statements included. -/
theorem height_four_counterexample :
    ∃ G : PlaneSupports Pt Ln,
      (∀ a b c d e f : Closed G,
        ¬ (Lt (P G) a b ∧ Lt (P G) b c ∧ Lt (P G) c d ∧
          Lt (P G) d e ∧ Lt (P G) e f)) ∧
      (∃ a b c d e : Closed G,
        Lt (P G) a b ∧ Lt (P G) b c ∧ Lt (P G) c d ∧ Lt (P G) d e) ∧
      (∀ x : Universe G, ∃ q : Pt, familyMember G q x) ∧
      (∀ q : Pt, ∃ x : Universe G, ¬ familyMember G q x) ∧
      (∀ C : Closed G, ∃ T : Finset Pt, ∀ x : Universe G,
        (presentation G).contains C x ↔ ∀ q ∈ T, familyMember G q x) ∧
      (∀ T : Finset Pt, ∃ C : Closed G, ∀ x : Universe G,
        (presentation G).contains C x ↔ ∀ q ∈ T, familyMember G q x) ∧
      ∃ mu : Closed G → Int, Mobius (P G) mu ∧
        (∀ nu : Closed G → Int, Mobius (P G) nu → mu=nu) ∧
        (¬ ∃ d : DaTree (Closed G), DaEvaluates (P G) mu d (target (P G))) ∧
        (¬ ∃ d : DaTree (Closed G),
          FamilyDaEvaluates (P G) (presentation G) mu d (fun _ => True)) := by
  have hf : Fintype.card PrimeField=100003 := ZMod.card 100003
  have hpX : Fintype.card Pt=100003^2 := by simp [Pt,Fintype.card_prod,hf,pow_two]
  obtain ⟨base,hbase,m,forbid⟩ := actual_marking_exists
  have hs : ∀ l : Ln, ∃ T : Finset (Finset Pt), T.card=100002 ∧
      ∀ e ∈ T, e.card=2 ∧ e⊆marking base l (m l) := by
    intro l
    exact selected_pairs_exists (marking base l (m l)) (by rw [marking_card,hbase])
  choose pairs hcard hpair using hs
  let G : PlaneSupports Pt Ln := {
    p := 100003
    p_large := by decide
    plane_large := by rw [hpX]; norm_num
    line := points
    line_card := fun l => (line_card l).trans hf
    line_inter_small := distinct_lines_intersect_at_most_one
    pairs := pairs
    pair_card := fun l e he => (hpair l e he).1
    pair_on_line := fun l e he =>
      Finset.Subset.trans (hpair l e he).2 (marking_on_line base l (m l))
  }
  have cnt : ∀ l, (G.pairs l).card=G.p-1 := fun l => hcard l
  obtain ⟨mu,hm,huniq⟩ := NCIHeight4.Mobius.mobius_exists_unique G
  have good : ∀ {d : DaTree (Closed G)} {s : Closed G → Bool},
      DaEvaluates (P G) mu d s → Admissible base m (project (point G) s) := by
    intro d s hd
    exact actual_admissibility G mu hm cnt (fun l => marking base l (m l))
      (fun l => marking_on_line base l (m l))
      (fun l e he => (hpair l e he).2) hd
  have hsize : 2*100003 ≤ Fintype.card Pt := by rw [hpX]; norm_num
  have ht : ∀ q, point G q ≠ (P G).top :=
    fun q => (NCIHeight4.Family.nonempty_ne_top G _).mp (by simp [point])
  have medium : ∀ T : Finset Pt, 2*100003≤T.card →
      T.card≤2*(2*100003)-2 → ¬ Admissible base m T := by
    intro T hlo hhi
    exact forbid T hlo (by omega)
  have noTree := no_winning_tree (P G) mu (point G) (2*100003)
    (by norm_num) hsize ht (Admissible base m)
    (leaf_projection_small G mu) @good medium
  -- DecidableEq is proof-irrelevant pointwise. The obstruction lemma has
  -- a classical target instance; the actual family interface uses the
  -- native subtype decidability. Transfer exactly, without weakening.
  have hdec :
      (fun a b : Closed G => Classical.propDecidable (a=b)) =
      (fun a b : Closed G => Subtype.instDecidableEq a b) := Subsingleton.elim _ _
  rw [hdec] at noTree
  have noFamily := NCIHeight4.Family.no_family_expression G mu noTree
  let l : Ln := .vertical 0
  have hnonempty : (G.pairs l).Nonempty := by
    apply Finset.card_pos.mp
    rw [cnt]
    change 0 < (100003:Nat)-1
    decide
  obtain ⟨e,he⟩ := hnonempty
  obtain ⟨a,b,c,d,f,hchain⟩ := four_strict_edges G l e he
  refine ⟨G,?_,?_,family_union G,NCIHeight4.Family.member_not_whole G,
    ?_,?_,mu,hm,huniq,noTree,noFamily⟩
  · intro a b c d e f
    simpa [Lt,P,reflectedLe] using no_five_strict_edges G a b c d e f
  · refine ⟨a,b,c,d,f,?_⟩
    simpa [Lt,P,reflectedLe] using hchain
  · intro C
    exact ⟨C.val,fun x => every_ideal_is_intersection G C x⟩
  · intro T
    exact ⟨closure G T,fun x => (intersection_is_ideal G T x).symm⟩

end
end NCIHeight4.Sharp
