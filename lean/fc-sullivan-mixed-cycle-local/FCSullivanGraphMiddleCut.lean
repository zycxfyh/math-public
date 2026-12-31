/- STATIC, uncompiled. One native actual cycle edge suffices to cut
   all closed walks in the middle level. A rank is given on the ambient
   vertex type; only middle-to-middle retained arcs must increase it. -/
import FCSullivanGraphCutRank
namespace FCSullivanGraph
open FCSullivanLocal
variable {V : Type*}

noncomputable def middleRank {L : Nat} (c : Fin L → V) (k : Fin L)
    (B : Nat) (v : V) : Nat := by
  classical
  exact if hv : ∃ i, v=c i then 2*cutRank k (Classical.choose hv) else 2*B+1

theorem middle_rank_cycle {L : Nat} (c : Fin L → V) (hinj : Function.Injective c)
    (k i : Fin L) (B : Nat) : middleRank c k B (c i) = 2*cutRank k i := by
  classical
  have he : ∃ j, c i=c j := ⟨i,rfl⟩
  have hi : Classical.choose he=i := hinj (Classical.choose_spec he).symm
  simp only [middleRank,dif_pos he,hi]

theorem middle_rank_outside {L : Nat} (c : Fin L → V) (k : Fin L)
    (B : Nat) (v : V) (hv : ∀ i, v≠c i) :
    middleRank c k B v = 2*B+1 := by
  classical
  have hn : ¬∃ i, v=c i := fun ⟨i,hi⟩ => hv i hi
  simp [middleRank,hn]

theorem middle_rank_cycle_edge {G : Digraph V} {L : Nat}
    (h : ShortestClosed G L) (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i))) (k : Fin L) (B : Nat)
    (i j : Fin L) (he : G.Adj (c i) (c j))
    (hcut : (c i,c j) ≠ (c k,c (cyclicNext k))) :
    middleRank c k B (c i) < middleRank c k B (c j) := by
  have hj := shortest_cycle_chordless h c hc i j he
  subst j
  have hne : i≠k := by intro he; subst i; exact hcut rfl
  rw [middle_rank_cycle c hinj,middle_rank_cycle c hinj,cut_rank_next k i hne]
  omega

theorem level_one_cases (G : Digraph V) {L : Nat} (c : Fin L → V) (v : V)
    (hv : graphLevel G c v=1) : (∃ i, v=c i) ∨
      ((∀ i, v≠c i) ∧ (outOnCycle G c v).Nonempty ∧ (inOnCycle G c v).Nonempty) := by
  rcases graph_level_cases G c v with
      ⟨_,hvc⟩ | ⟨hvl,_,_⟩ | ⟨_,hvo,hvO,hvI⟩ | ⟨hvl,_,_⟩
  · exact Or.inl hvc
  · omega
  · exact Or.inr ⟨hvo,hvO,hvI⟩
  · omega

theorem shortest_no_loop {G : Digraph V} {L : Nat} (hL : 1 < L)
    (h : ShortestClosed G L) (x : V) : ¬ G.Adj x x := by
  intro he
  have hw : WalkLen G 1 x x := walk_snoc (walk_refl G x) he
  have hh := h.2 1 (by decide) ⟨x,hw⟩
  omega

/-- One actual cycle arc can be removed so that every remaining edge
    with both endpoints at middle level strictly increases a Nat rank.
    The middle may contain the cycle and a unique mixed exterior vertex. -/
theorem middle_one_cut_rank [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1) :
    ∃ (k : Fin L) (r : V → Nat),
      ∀ a b, graphLevel G c a=1 → graphLevel G c b=1 → G.Adj a b →
        (a,b) ≠ (c k,c (cyclicNext k)) → r a < r b := by
  classical
  by_cases hex : ∃ x, graphLevel G c x=1 ∧ ∀ i, x≠c i
  · obtain ⟨x,hxl,hxo⟩ := hex
    have hxnc : ¬ ∃ i, x=c i := fun ⟨i,hi⟩ => hxo i hi
    obtain ⟨_,hxO,hxI⟩ := (level_one_cases G c x hxl).resolve_left hxnc
    have hL' := mixed_forces_shorter hm hL h c hinj hc hcap x hxo hxO hxI
    obtain ⟨k,B,hI,hO⟩ := mixed_cut_rank_threshold (by omega : 7 ≤ L) h c hc x hxO hxI
    have hcover (v : V) (hv : graphLevel G c v=1) : (∃ i, v=c i) ∨ v=x := by
      rcases level_one_cases G c v hv with hvc|⟨hvo,hvO,hvI⟩
      · exact Or.inl hvc
      · exact Or.inr ((actual_mixed_unique hm hL' h c hinj hc hcap
          x v hxo hvo hxO hxI hvO hvI).symm)
    refine ⟨k,middleRank c k B,?_⟩
    intro a b ha hb he hcut
    rcases hcover a ha with ⟨i,hai⟩ | hax
    · subst a
      rcases hcover b hb with ⟨j,hbj⟩ | hbx
      · subst b
        exact middle_rank_cycle_edge h c hinj hc k B i j he hcut
      · subst b
        have hi : i ∈ inOnCycle G c x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
        have hh := hI i hi
        rw [middle_rank_cycle c hinj,middle_rank_outside c k B x hxo]
        omega
    · subst a
      rcases hcover b hb with ⟨j,hbj⟩ | hbx
      · subst b
        have hj : j ∈ outOnCycle G c x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
        have hh := hO j hj
        rw [middle_rank_outside c k B x hxo,middle_rank_cycle c hinj]
        omega
      · subst b
        exact False.elim ((shortest_no_loop (by omega) h x) he)
  · have hcover (v : V) (hv : graphLevel G c v=1) : ∃ i, v=c i := by
      rcases level_one_cases G c v hv with hvc|⟨hvo,_,_⟩
      · exact hvc
      · exact False.elim (hex ⟨v,hv,hvo⟩)
    let k : Fin L := ⟨0,h.1.1⟩
    refine ⟨k,middleRank c k 0,?_⟩
    intro a b ha hb he hcut
    obtain ⟨i,rfl⟩ := hcover a ha
    obtain ⟨j,rfl⟩ := hcover b hb
    exact middle_rank_cycle_edge h c hinj hc k 0 i j he hcut

theorem strict_rank_path (R : V → V → Prop) (r : V → Nat)
    (hmono : ∀ a b, R a b → r a < r b)
    {a b : V} (h : Relation.TransGen R a b) : r a < r b := by
  induction h with
  | single he => exact hmono _ _ he
  | tail _ he ih => exact ih.trans (hmono _ _ he)

/-- Literal retained middle arcs have no positive closed walk after
    deleting a single actual cycle arc. This is not the whole
    original feedback-arc conjecture: other levels still need repair. -/
theorem middle_one_cut_acyclic [Fintype V] {G : Digraph V} {m L : Nat}
    (hm : 6 ≤ m) (hL : L=m+1 ∨ L=m+2) (h : ShortestClosed G L)
    (c : Fin L → V) (hinj : Function.Injective c)
    (hc : ∀ i, G.Adj (c i) (c (cyclicNext i)))
    (hcap : ∀ v, (nonNeighbors G v).card ≤ m-1) :
    ∃ k : Fin L, G.Adj (c k) (c (cyclicNext k)) ∧
      ∀ x, ¬ Relation.TransGen (fun a b =>
        graphLevel G c a=1 ∧ graphLevel G c b=1 ∧ G.Adj a b ∧
          (a,b)≠(c k,c (cyclicNext k))) x x := by
  obtain ⟨k,r,hr⟩ := middle_one_cut_rank hm hL h c hinj hc hcap
  refine ⟨k,hc k,?_⟩
  intro x hp
  have hh := strict_rank_path _ r (fun a b ⟨ha,hb,he,hcut⟩ => hr a b ha hb he hcut) hp
  exact (lt_irrefl _) hh
end FCSullivanGraph
