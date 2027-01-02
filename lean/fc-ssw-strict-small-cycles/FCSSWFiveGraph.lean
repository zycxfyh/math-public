/- Lift the small equality constraints to arbitrary ambient tournaments.
   All monochromatic paths in a negative StrictArc guard are unrestricted,
   not bounded by the five selected vertices. Selected paths only contradict
   those guards. No assumption that the ambient graph itself has five points. -/
import FCSSWStrictCycle
import FCSSWFiveForward

namespace FCSSWStrictCycle
open FCSSWFiveChecks
variable {V C : Type*} {G : Digraph V} {c : V → V → C}

def edgeColour (c : V → V → C) (v : Fin 5 → V) (m : Fin 5 → Bool)
    (i : Fin 10) : C :=
  c (v (edgeFive m i).1) (v (edgeFive m i).2)

theorem edge_adjacency (v : Fin 5 → V) (m : Fin 5 → Bool)
    (hs : ∀ i, StrictArc G c (v i) (v (i+1)))
    (hm : ∀ i, if m i then G.Adj (v (i+2)) (v i) else G.Adj (v i) (v (i+2))) :
    ∀ e, G.Adj (v (edgeFive m e).1) (v (edgeFive m e).2) := by
  intro e
  by_cases he : e.val<5
  · simpa only [edgeFive,dif_pos he] using (hs ⟨e.val,he⟩).1
  · let i : Fin 5 := ⟨e.val-5,by have ht := e.isLt; omega⟩
    rw [edgeFive,dif_neg he]
    change G.Adj (v (if m i then (i+2,i) else (i,i+2)).1)
      (v (if m i then (i+2,i) else (i,i+2)).2)
    cases hmi : m i <;> simpa [hmi] using hm i

theorem actual_five_checks (hNR : ¬ HasRainbowTriangle G c)
    (v : Fin 5 → V) (m : Fin 5 → Bool) (hinj : Function.Injective v)
    (hs : ∀ i, StrictArc G c (v i) (v (i+1)))
    (hE : ∀ e, G.Adj (v (edgeFive m e).1) (v (edgeFive m e).2)) :
    FiveChecks m (edgeColour c v m) := by
  let A : Fin 10 → V := fun e => v (edgeFive m e).1
  let B : Fin 10 → V := fun e => v (edgeFive m e).2
  have hEdge : ∀ e, G.Adj (A e) (B e) := hE
  have endpoint : ∀ e f, (edgeFive m e).2=(edgeFive m f).1 → B e=A f :=
    fun _ _ h => congrArg v h
  refine ⟨?_,?_,?_,?_⟩
  · intro e f g ht
    obtain ⟨h1,h2,h3,n1,n2,n3⟩ := ht
    have e1 := endpoint e f h1
    have e2 := endpoint f g h2
    have e3 := endpoint g e h3
    have h1' := hEdge e
    have h2' := hEdge f
    have h3' := hEdge g
    rw [e1] at h1'
    rw [e2] at h2'
    rw [e3] at h3'
    have hn1 : A e≠A f := fun h => n1 (hinj h)
    have hn2 : A f≠A g := fun h => n2 (hinj h)
    have hn3 : A g≠A e := fun h => n3 (hinj h)
    have hh := triangle_colors hNR hn1 hn2 hn3 h1' h2' h3'
    change c (A e) (B e)=c (A f) (B f) ∨
      c (A f) (B f)=c (A g) (B g) ∨ c (A e) (B e)=c (A g) (B g)
    rw [e1,e2,e3]
    exact hh
  · intro e f hb heq
    obtain ⟨h1,hEnd⟩ := hb
    have e1 := endpoint e f h1
    have h1' := hEdge e
    rw [e1] at h1'
    change c (A e) (B e)=c (A f) (B f) at heq
    rw [e1] at heq
    have hp := mono2 h1' (hEdge f) heq
    apply (hs (edgeFive m f).2).2
    rw [hEnd]
    exact hp
  · intro e f g hb heq
    obtain ⟨h1,h2,hEnd⟩ := hb
    obtain ⟨ec1,ec2⟩ := heq
    have e1 := endpoint e f h1
    have e2 := endpoint f g h2
    have h1' := hEdge e
    have h2' := hEdge f
    rw [e1] at h1'
    rw [e2] at h2'
    change c (A e) (B e)=c (A f) (B f) at ec1
    change c (A f) (B f)=c (A g) (B g) at ec2
    rw [e1,e2] at ec1
    rw [e2] at ec2
    have hp := mono3 h1' h2' (hEdge g) ec1 ec2
    apply (hs (edgeFive m g).2).2
    rw [hEnd]
    exact hp
  · intro e f g j hb heq
    obtain ⟨h1,h2,h3,hEnd⟩ := hb
    obtain ⟨ec1,ec2,ec3⟩ := heq
    have e1 := endpoint e f h1
    have e2 := endpoint f g h2
    have e3 := endpoint g j h3
    have h1' := hEdge e
    have h2' := hEdge f
    have h3' := hEdge g
    rw [e1] at h1'
    rw [e2] at h2'
    rw [e3] at h3'
    change c (A e) (B e)=c (A f) (B f) at ec1
    change c (A f) (B f)=c (A g) (B g) at ec2
    change c (A g) (B g)=c (A j) (B j) at ec3
    rw [e1,e2] at ec1
    rw [e2,e3] at ec2
    rw [e3] at ec3
    have hp := mono4 h1' h2' h3' (hEdge j) ec1 ec2 ec3
    apply (hs (edgeFive m j).2).2
    rw [hEnd]
    exact hp

/-- A strict five-cycle is the cyclic tournament, up to cyclic reindexing;
    its five distance-two chord colours are distinct. Arbitrary ambient V. -/
theorem strict_five_colour_embedding (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c) (v : Fin 5 → V)
    (hinj : Function.Injective v)
    (hs : ∀ i, StrictArc G c (v i) (v (i+1))) :
    ∃ r : Fin 5, (∀ i, G.Adj (v (i+r)) (v ((i+2)+r))) ∧
      Function.Injective (fun i : Fin 5 => c (v (i+r)) (v ((i+2)+r))) := by
  classical
  let m : Fin 5 → Bool := fun i => decide (G.Adj (v (i+2)) (v i))
  have tabNe : ∀ i : Fin 5, i≠i+2 := by decide
  have base : ∀ i, if m i then G.Adj (v (i+2)) (v i) else G.Adj (v i) (v (i+2)) := by
    intro i
    by_cases h : G.Adj (v (i+2)) (v i)
    · simp [m,h]
    · have hn : v i≠v (i+2) := fun e => tabNe i (hinj e)
      simp [m,h,(hT.2 _ _ hn).mpr h]
  obtain ⟨r,hm⟩ := mask_normalize m
  let w : Fin 5 → V := fun i => v (i+r)
  have tabInj : ∀ r i j : Fin 5, i+r=j+r → i=j := by decide
  have wi : Function.Injective w := by
    intro i j e
    exact tabInj r i j (hinj e)
  have tab1 : ∀ i r : Fin 5, (i+1)+r=(i+r)+1 := by decide
  have tab2 : ∀ i r : Fin 5, (i+2)+r=(i+r)+2 := by decide
  have hws : ∀ i, StrictArc G c (w i) (w (i+1)) := by
    intro i
    simpa only [w,tab1 i r] using hs (i+r)
  have hAdj (k : Nat) (hk : ∀ i, m (i+r)=maskOf k i) :
      ∀ e, G.Adj (w (edgeFive (maskOf k) e).1) (w (edgeFive (maskOf k) e).2) := by
    apply edge_adjacency w (maskOf k) hws
    intro i
    have h := base (i+r)
    rw [hk i] at h
    simpa only [w,tab2 i r] using h
  have good (k : Nat) (hk : ∀ i, m (i+r)=maskOf k i) :
      FiveChecks (maskOf k) (edgeColour c w (maskOf k)) :=
    actual_five_checks hNR w (maskOf k) wi hws (hAdj k hk)
  rcases hm with h0|h1|h3|h5|h7|h11|h15|h31
  · have hcol := forward_five_colours _ (good 0 h0)
    have tabB : ∀ i : Fin 5, edgeFive (maskOf 0) (bIdx i)=(i,i+2) := by decide
    refine ⟨r,?_,?_⟩
    · intro i
      have he := hAdj 0 h0 (bIdx i)
      rw [tabB i] at he
      exact he
    · intro i j he
      apply hcol
      change edgeColour c w (maskOf 0) (bIdx i) =
        edgeColour c w (maskOf 0) (bIdx j)
      unfold edgeColour
      rw [tabB i,tabB j]
      exact he
  · exact False.elim (no_mask_1 _ (good 1 h1))
  · exact False.elim (no_mask_3 _ (good 3 h3))
  · exact False.elim (no_mask_5 _ (good 5 h5))
  · exact False.elim (no_mask_7 _ (good 7 h7))
  · exact False.elim (no_mask_11 _ (good 11 h11))
  · exact False.elim (no_mask_15 _ (good 15 h15))
  · exact False.elim (no_mask_31 _ (good 31 h31))

/-- Exact local lower bound on the colour count (not just on the vertex count). -/
theorem asym_five_needs_five_colours [Fintype C] (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c) (v : Fin 5 → V)
    (hinj : Function.Injective v)
    (hs : ∀ i, AsymmetricMono G c (v i) (v (i+1))) : 5≤Fintype.card C := by
  obtain ⟨r,_,hin⟩ := strict_five_colour_embedding hT hNR v hinj
    (fun i => (asymmetric_iff_strict hT).mp (hs i))
  simpa using Fintype.card_le_of_injective _ hin

theorem no_asym_five_of_at_most_four [Fintype C] (hC : Fintype.card C≤4)
    (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (v : Fin 5 → V) (hinj : Function.Injective v) :
    ¬ (∀ i, AsymmetricMono G c (v i) (v (i+1))) := by
  intro h
  have hc := asym_five_needs_five_colours hT hNR v hinj h
  omega

theorem no_asym_five_fin_three (hT : TournamentLiteral G)
    (c3 : V → V → Fin 3) (hNR : ¬ HasRainbowTriangle G c3)
    (v : Fin 5 → V) (hinj : Function.Injective v) :
    ¬ (∀ i, AsymmetricMono G c3 (v i) (v (i+1))) := by
  intro h
  have hc := asym_five_needs_five_colours hT hNR v hinj h
  have h3 : Fintype.card (Fin 3)=3 := by decide
  omega

end FCSSWStrictCycle
