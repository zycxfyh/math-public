/- P074 candidate: UNCOMPILED, exact finite structural primitives.
   Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. -/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.ByContra
import Lean.Elab.Tactic.Omega
namespace P074
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Exact induced claw exclusion, expressed without a separate graph encoding. -/
def NoClaw (G : SimpleGraph V) : Prop :=
  ∀ v a b c : V, G.Adj v a → G.Adj v b → G.Adj v c →
    a≠b → a≠c → b≠c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- Exact induced two-disjoint-triangles exclusion on actual native edges. -/
def NoTwoTriangles (G : SimpleGraph V) : Prop :=
  ∀ T U : Finset V, G.IsNClique 3 T → G.IsNClique 3 U → Disjoint T U →
    ∃ t∈T,∃ u∈U,G.Adj t u

def TriangleFreeOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x∈S,∀ y∈S,∀ z∈S, G.Adj x y → G.Adj x z → ¬G.Adj y z

def IndepTripleFreeOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x∈S,∀ y∈S,∀ z∈S, x≠y → x≠z → y≠z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

theorem clique_card_bound (G : SimpleGraph V) {n : ℕ} (h : G.CliqueFree n)
    (S : Finset V) (hs : G.IsClique (S : Set V)) : S.card<n := by
  by_contra! hn
  obtain ⟨U,hUS,hU⟩ := Finset.exists_subset_card_eq hn
  exact h U ⟨hs.subset (fun _ hx=>hUS hx),hU⟩

theorem vertex_in_triangle (G : SimpleGraph V) (hc : NoClaw G)
    (hδ : ∀ v,3≤G.degree v) (v : V) :
    ∃ x y,G.Adj v x ∧ G.Adj v y ∧ G.Adj x y := by
  have h : 2<(G.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hδ v; omega
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp h
  have hx' : G.Adj v x := (G.mem_neighborFinset v x).mp hx
  have hy' : G.Adj v y := (G.mem_neighborFinset v y).mp hy
  have hz' : G.Adj v z := (G.mem_neighborFinset v z).mp hz
  rcases hc v x y z hx' hy' hz' hxy hxz hyz with h|h|h
  · exact ⟨x,y,hx',hy',h⟩
  · exact ⟨x,z,hx',hz',h⟩
  · exact ⟨y,z,hy',hz',h⟩

/-- Elementary R(3,3) argument, no external Ramsey enumeration. -/
theorem triangle_indep_triple_free_card (G : SimpleGraph V) (S : Finset V)
    (ht : TriangleFreeOn G S) (hi : IndepTripleFreeOn G S) : S.card≤5 := by
  by_contra! h6
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  let W := S.erase v
  let N := W.filter (fun w=>G.Adj v w)
  let M := W.filter (fun w=>¬G.Adj v w)
  have hW : W.card+1=S.card := by
    dsimp [W]; rw [Finset.card_erase_of_mem hv]; omega
  have hNM : N.card+M.card=W.card := by
    exact Finset.card_filter_add_card_filter_not (s:=W) (fun w=>G.Adj v w)
  have hsplit : 2<N.card ∨ 2<M.card := by omega
  rcases hsplit with hN|hM
  · obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp hN
    have hxS := Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
    have hyS := Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
    have hzS := Finset.mem_of_mem_erase (Finset.mem_filter.mp hz).1
    have ax := (Finset.mem_filter.mp hx).2
    have ay := (Finset.mem_filter.mp hy).2
    have az := (Finset.mem_filter.mp hz).2
    rcases hi x hxS y hyS z hzS hxy hxz hyz with e|e|e
    · exact ht v hv x hxS y hyS ax ay e
    · exact ht v hv x hxS z hzS ax az e
    · exact ht v hv y hyS z hzS ay az e
  · obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp hM
    have hxW := (Finset.mem_filter.mp hx).1
    have hyW := (Finset.mem_filter.mp hy).1
    have hzW := (Finset.mem_filter.mp hz).1
    have hxS := Finset.mem_of_mem_erase hxW
    have hyS := Finset.mem_of_mem_erase hyW
    have hzS := Finset.mem_of_mem_erase hzW
    have nvx : v≠x := (Finset.ne_of_mem_erase hxW).symm
    have nvy : v≠y := (Finset.ne_of_mem_erase hyW).symm
    have nvz : v≠z := (Finset.ne_of_mem_erase hzW).symm
    have ax := (Finset.mem_filter.mp hx).2
    have ay := (Finset.mem_filter.mp hy).2
    have az := (Finset.mem_filter.mp hz).2
    have exy := ((hi v hv x hxS y hyS nvx nvy hxy).resolve_left ax).resolve_left ay
    have exz := ((hi v hv x hxS z hzS nvx nvz hxz).resolve_left ax).resolve_left az
    have eyz := ((hi v hv y hyS z hzS nvy nvz hyz).resolve_left ay).resolve_left az
    exact ht x hxS y hyS z hzS exy exz eyz

/-- Every vertex with a nonempty proper set of attachments to a three-set
    appears in exactly two of the six ordered incidence classes. -/
theorem proper_attach_count (O : Finset V) (P Q R : V→Prop)
    :
    2*(O.filter (fun v=>(P v∨Q v∨R v)∧¬(P v∧Q v∧R v))).card =
    (O.filter (fun v=>P v∧¬Q v)).card+
    (O.filter (fun v=>P v∧¬R v)).card+
    (O.filter (fun v=>Q v∧¬P v)).card+
    (O.filter (fun v=>Q v∧¬R v)).card+
    (O.filter (fun v=>R v∧¬P v)).card+
    (O.filter (fun v=>R v∧¬Q v)).card := by
  induction O using Finset.induction_on with
  | empty => simp
  | @insert v O hv ih =>
    by_cases hp:P v <;> by_cases hq:Q v <;> by_cases hr:R v <;>
      simp [Finset.filter_insert,hp,hq,hr,hv] at ih ⊢ <;> omega

#print axioms clique_card_bound
#print axioms vertex_in_triangle
#print axioms triangle_indep_triple_free_card
#print axioms proper_attach_count
end P074
