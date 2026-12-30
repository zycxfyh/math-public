-- Candidate qualification input: candidate. Native undirected edges, original independent cut.
import P060CutEdges
open scoped BigOperators
open Finset
namespace P060
variable {I W : Type*} [DecidableEq I] [DecidableEq W] [Fintype I] [Fintype W]

def cutToSym (e : I×W) : Sym2 (I⊕W) := s(.inl e.1,.inr e.2)

lemma cutToSym_inj : Function.Injective (cutToSym (I:=I) (W:=W)) := by
  intro e f h
  rcases Sym2.eq_iff.mp h with h|h
  · exact Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2)
  · cases h.1

/-- Literal Sym2 edges incident to the left side. -/
def Incident (F : SimpleGraph (I⊕W)) [DecidableRel F.Adj] :
    Finset (Sym2 (I⊕W)) :=
  F.edgeFinset.filter (fun e => ∃ i : I, (Sum.inl i : I⊕W) ∈ e)

lemma cut_image_eq_incident (F : SimpleGraph (I⊕W)) [DecidableRel F.Adj]
    (hind : ∀ i j : I, ¬F.Adj (.inl i) (.inl j)) :
    (CutEdges F).image cutToSym = Incident F := by
  ext e
  constructor
  · intro he
    rcases mem_image.mp he with ⟨p,hp,rfl⟩
    refine mem_filter.mpr ⟨?_,p.1,?_⟩
    · exact F.mem_edgeFinset.mpr (mem_filter.mp hp).2
    · exact Sym2.mem_mk_left _ _
  · intro he
    rcases mem_filter.mp he with ⟨he',i,hi⟩
    obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp hi
    have ha : F.Adj (.inl i) v := by
      rw [hv] at he'
      exact F.mem_edgeFinset.mp he'
    cases v with
    | inl j => exact False.elim (hind i j ha)
    | inr w =>
      exact mem_image.mpr ⟨(i,w),mem_filter.mpr ⟨mem_univ _,ha⟩,hv.symm⟩

lemma incident_card (F : SimpleGraph (I⊕W)) [DecidableRel F.Adj]
    (hind : ∀ i j : I, ¬F.Adj (.inl i) (.inl j)) :
    (Incident F).card = (CutEdges F).card := by
  rw [← cut_image_eq_incident F hind, card_image_of_injective _ cutToSym_inj]

instance graph_dec (H : SimpleGraph W) [DecidableRel H.Adj]
    (N : I → Finset W) : DecidableRel (graph H N).Adj :=
  fun x y => by cases x <;> cases y <;> unfold graph <;> infer_instance

def rowsOf (G : SimpleGraph (I⊕W)) [DecidableRel G.Adj] (i : I) : Finset W :=
  univ.filter (fun w => G.Adj (.inl i) (.inr w))

def outside (G : SimpleGraph (I⊕W)) : SimpleGraph W := G.comap Sum.inr

instance outside_dec (G : SimpleGraph (I⊕W)) [DecidableRel G.Adj] :
    DecidableRel (outside G).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj (.inr x) (.inr y)))

lemma original_eq_graph (G : SimpleGraph (I⊕W)) [DecidableRel G.Adj]
    (hind : ∀ i j : I, ¬ G.Adj (.inl i) (.inl j)) :
    G = graph (outside G) (rowsOf G) := by
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j => simp [graph,hind]
    | inr w => simp [graph,rowsOf]
  | inr w =>
    cases y with
    | inl i => simp [graph,rowsOf,G.adj_comm (.inr w) (.inl i)]
    | inr z => rfl

lemma graph_left_degree (H : SimpleGraph W) [DecidableRel H.Adj]
    (N : I → Finset W) (i : I) : (graph H N).degree (.inl i) = (N i).card := by
  have h : (graph H N).neighborFinset (.inl i) = (N i).image Sum.inr := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset]
    cases z <;> simp [graph]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,h,
    card_image_of_injective _ (fun _ _ e => Sum.inr.inj e)]

lemma graph_right_degree (H : SimpleGraph W) [DecidableRel H.Adj]
    (N : I → Finset W) (w : W) :
    (graph H N).degree (.inr w) = col univ N w + H.degree w := by
  let L := (univ : Finset I).filter (fun i => w∈N i)
  let R := H.neighborFinset w
  have h : (graph H N).neighborFinset (.inr w) = L.image Sum.inl ∪ R.image Sum.inr := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset]
    cases z <;> simp [graph,L,R]
  have hd : Disjoint (L.image (Sum.inl : I→I⊕W)) (R.image Sum.inr) := by
    rw [disjoint_left]
    intro z h1 h2
    obtain ⟨i,_,rfl⟩ := mem_image.mp h1
    simpa using h2
  rw [← SimpleGraph.card_neighborFinset_eq_degree,h,card_union_of_disjoint hd,
    card_image_of_injective _ (fun _ _ e => Sum.inl.inj e),
    card_image_of_injective _ (fun _ _ e => Sum.inr.inj e)]
  have hL : L.card = col univ N w := by
    unfold col
    rw [← sum_filter]
    simp [L]
  rw [hL, SimpleGraph.card_neighborFinset_eq_degree]

lemma mass_eq_incident (H : SimpleGraph W) [DecidableRel H.Adj]
    (N : I → Finset W) :
    mass univ N = (Incident (graph H N)).card := by
  rw [incident_card _ (graph_left_left H N)]
  unfold mass
  apply Eq.symm
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst)
    (t:= (univ : Finset I)) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro i hi
  let E := (CutEdges (graph H N)).filter (fun e => e.1=i)
  have he : E = (N i).image (fun w => (i,w)) := by
    ext p
    rcases p with ⟨j,w⟩
    by_cases h : j = i
    · subst j
      simp only [E,CutEdges,mem_filter,mem_univ,true_and,Prod.fst,Prod.snd,
        graph_left_right,eq_self,and_true] <;> simp
    · simp [E,CutEdges,graph,h,Ne.symm h]
  change E.card = (N i).card
  rw [he,card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)]

-- Transport graph equality through extensional neighbor/edge membership;
-- this avoids dependent rewriting of concrete DecidableRel instances.
lemma degree_congr {G K : SimpleGraph (I⊕W)}
    [DecidableRel G.Adj] [DecidableRel K.Adj] (h : G = K) (v : I⊕W) :
    G.degree v = K.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← K.card_neighborFinset_eq_degree]
  apply congrArg Finset.card
  ext z
  simp only [SimpleGraph.mem_neighborFinset]
  rw [h]

lemma incident_congr {G K : SimpleGraph (I⊕W)}
    [DecidableRel G.Adj] [DecidableRel K.Adj] (h : G = K) :
    Incident G = Incident K := by
  ext e
  simp only [Incident, mem_filter, SimpleGraph.mem_edgeFinset]
  rw [h]

/-- Native original cut before/after finite legal compressions. The outside
    graph and degrees are preserved, and the new numerical cover-cost
    bound holds for every subgraph of max degree two (hence every linear
    forest). Reversal of a linear-forest partition is NOT proved here. -/
theorem original_compressed_bound (G : SimpleGraph (I⊕W)) [DecidableRel G.Adj]
    (a : ℕ) (hind : ∀ i j : I, ¬G.Adj (.inl i) (.inl j))
    (hcap : ∀ i : I,G.degree (.inl i) ≤ a) :
    ∃ M : I → Finset W, Reach univ a (rowsOf G) M ∧
      (∀ i, (graph (outside G) M).degree (.inl i) ≤ a) ∧
      (∀ w, (graph (outside G) M).degree (.inr w) = G.degree (.inr w)) ∧
      (Incident (graph (outside G) M)).card = (Incident G).card ∧
      ∃ r, budget (a/2+1) r ≤ (Incident G).card ∧
        ∀ (F : SimpleGraph (I⊕W)) [DecidableRel F.Adj],
          F ≤ graph (outside G) M → (∀ v,F.degree v ≤ 2) →
          (Incident F).card ≤ 2*r := by
  have hg := original_eq_graph G hind
  have hn : ∀ i,(rowsOf G i).card ≤ a := by
    intro i
    have he := graph_left_degree (outside G) (rowsOf G) i
    have hd := degree_congr hg (.inl i)
    exact (hd.trans he) ▸ hcap i
  obtain ⟨M,hM,hc,hm,hw,r,hr,hbound⟩ := native_compressed_bound (rowsOf G) a hn
  have hmG : mass univ (rowsOf G) = (Incident G).card := by
    rw [mass_eq_incident (outside G),incident_congr hg.symm]
  refine ⟨M,hM,?_,?_,?_,r,hr.trans_eq hmG,?_⟩
  · intro i
    rw [graph_left_degree]
    exact hc i
  · intro w
    rw [graph_right_degree,hw,←graph_right_degree (outside G) (rowsOf G)]
    exact degree_congr hg.symm (.inr w)
  · rw [←mass_eq_incident (outside G),hm,hmG]
  · intro F inst hsub hdeg
    rw [incident_card F]
    · exact hbound (outside G) F hsub hdeg
    · intro i j h
      exact graph_left_left _ _ i j (hsub h)

end P060

