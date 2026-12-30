import ProfileSparseCutCover

open scoped BigOperators Classical
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

def cutNbrLeft (G : SimpleGraph (A ⊕ B)) (v : A ⊕ B) : Finset A :=
  Finset.univ.filter (fun x=>G.Adj v (.inl x))
def cutNbrRight (G : SimpleGraph (A ⊕ B)) (v : A ⊕ B) : Finset B :=
  Finset.univ.filter (fun y=>G.Adj v (.inr y))

/-- The local (single-vertex move) maximum-cut inequality stated in
literal native graph degrees. No global stability assumption. -/
def CutLocallyMaximal (G : SimpleGraph (A ⊕ B)) : Prop :=
  ∀ v,(G\completeBipartiteGraph A B).degree v≤
    (G⊓completeBipartiteGraph A B).degree v

lemma cutDegree_split (G : SimpleGraph (A ⊕ B)) (v : A ⊕ B) :
    G.degree v=(cutNbrLeft G v).card+(cutNbrRight G v).card := by
  classical
  have he : G.neighborFinset v=(cutNbrLeft G v).disjSum (cutNbrRight G v) := by
    ext w
    cases w <;> simp [cutNbrLeft,cutNbrRight]
  unfold SimpleGraph.degree
  rw [he,Finset.card_disjSum]

lemma cutInner_degree_left (G : SimpleGraph (A ⊕ B)) (x : A) :
    (G\completeBipartiteGraph A B).degree (.inl x)=(cutNbrLeft G (.inl x)).card := by
  have hs := cutDegree_split (G\completeBipartiteGraph A B) (.inl x)
  simp only [← SimpleGraph.ncard_neighborSet] at hs ⊢
  simpa [cutNbrLeft,cutNbrRight,completeBipartiteGraph,-SimpleGraph.ncard_neighborSet] using hs
lemma cutInner_degree_right (G : SimpleGraph (A ⊕ B)) (y : B) :
    (G\completeBipartiteGraph A B).degree (.inr y)=(cutNbrRight G (.inr y)).card := by
  have hs := cutDegree_split (G\completeBipartiteGraph A B) (.inr y)
  simp only [← SimpleGraph.ncard_neighborSet] at hs ⊢
  simpa [cutNbrLeft,cutNbrRight,completeBipartiteGraph,-SimpleGraph.ncard_neighborSet] using hs
lemma cutCross_degree_left (G : SimpleGraph (A ⊕ B)) (x : A) :
    (G⊓completeBipartiteGraph A B).degree (.inl x)=(cutNbrRight G (.inl x)).card := by
  have hs := cutDegree_split (G⊓completeBipartiteGraph A B) (.inl x)
  simp only [← SimpleGraph.ncard_neighborSet] at hs ⊢
  simpa [cutNbrLeft,cutNbrRight,completeBipartiteGraph,-SimpleGraph.ncard_neighborSet] using hs
lemma cutCross_degree_right (G : SimpleGraph (A ⊕ B)) (y : B) :
    (G⊓completeBipartiteGraph A B).degree (.inr y)=(cutNbrLeft G (.inr y)).card := by
  have hs := cutDegree_split (G⊓completeBipartiteGraph A B) (.inr y)
  simp only [← SimpleGraph.ncard_neighborSet] at hs ⊢
  simpa [cutNbrLeft,cutNbrRight,completeBipartiteGraph,-SimpleGraph.ncard_neighborSet] using hs

/-- Triangle-free graph: every cross pair in the rectangle of the two
shore neighborhoods of any vertex is actually missing. -/
lemma cutNeighbor_rectangle (G : SimpleGraph (A ⊕ B)) (ht : G.CliqueFree 3)
    (v : A ⊕ B) :
    (cutNbrLeft G v).card*(cutNbrRight G v).card≤(cutMissingPairs G).card := by
  classical
  have hsub : (cutNbrLeft G v).product (cutNbrRight G v)⊆cutMissingPairs G := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩:=Finset.mem_product.mp h
    have h1 : G.Adj v (.inl x):=by simpa [cutNbrLeft] using hx
    have h2 : G.Adj v (.inr y):=by simpa [cutNbrRight] using hy
    have hne : (.inl x : A ⊕ B)≠.inr y:=by simp
    have hn : ¬G.Adj (.inl x) (.inr y):=
      G.isIndepSet_neighborSet_of_triangleFree ht v h1 h2 hne
    simpa [cutMissingPairs] using hn
  simpa [Finset.card_product] using Finset.card_le_card hsub

theorem cutOwn_degree_square (G : SimpleGraph (A ⊕ B)) (ht : G.CliqueFree 3)
    (hl : CutLocallyMaximal G) (v : A ⊕ B) :
    (G\completeBipartiteGraph A B).degree v *
      (G\completeBipartiteGraph A B).degree v≤(cutMissingPairs G).card := by
  cases v with
  | inl x =>
    have hh:=hl (.inl x)
    rw [cutInner_degree_left,cutCross_degree_left] at hh
    rw [cutInner_degree_left]
    exact (Nat.mul_le_mul_left _ hh).trans (cutNeighbor_rectangle G ht (.inl x))
  | inr y =>
    have hh:=hl (.inr y)
    rw [cutInner_degree_right,cutCross_degree_right] at hh
    rw [cutInner_degree_right]
    exact (Nat.mul_le_mul_right _ hh).trans (cutNeighbor_rectangle G ht (.inr y))

theorem cutOwn_degree_cap (G : SimpleGraph (A ⊕ B)) (ht : G.CliqueFree 3)
    (hl : CutLocallyMaximal G) {d : ℕ}
    (hd : (cutMissingPairs G).card<(d+1)^2) (v : A ⊕ B) :
    (G\completeBipartiteGraph A B).degree v≤d := by
  by_contra! hh
  have hle : d+1≤(G\completeBipartiteGraph A B).degree v:=by omega
  have hp:=Nat.mul_le_mul hle hle
  exact (not_le_of_gt hd) (by simpa [pow_two] using hp.trans (cutOwn_degree_square G ht hl v))

theorem cutLocal_edges_floor [Nonempty A] [Nonempty B]
    (G : SimpleGraph (A ⊕ B)) (ht : G.CliqueFree 3) (hl : CutLocallyMaximal G)
    {d : ℕ} (hd : (cutMissingPairs G).card<(d+1)^2) :
    (G\completeBipartiteGraph A B).edgeSet.ncard≤
      d*((cutMissingPairs G).card/Fintype.card B+(cutMissingPairs G).card/Fintype.card A) :=
  cutInner_edges_floor G ht (cutOwn_degree_cap G ht hl hd)

lemma cutFloor_factor_bound {a b D d E : ℕ}
    (h : E≤d*(D/b+D/a)) : a*b*E≤D*d*(a+b) := by
  have ha : a*(D/a)≤D:=by simpa [mul_comm] using Nat.div_mul_le_self D a
  have hb : b*(D/b)≤D:=by simpa [mul_comm] using Nat.div_mul_le_self D b
  calc
    _≤a*b*(d*(D/b+D/a)) := Nat.mul_le_mul_left _ h
    _=d*(a*(b*(D/b))+b*(a*(D/a))) := by ring
    _≤d*(a*D+b*D) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ ha))
    _=_ := by ring

/-- Factor-one integer counterpart of the prior factor-two estimate. -/
theorem cutLocal_edges_factor_one [Nonempty A] [Nonempty B]
    (G : SimpleGraph (A ⊕ B)) (ht : G.CliqueFree 3) (hl : CutLocallyMaximal G)
    {d : ℕ} (hd : (cutMissingPairs G).card<(d+1)^2) :
    Fintype.card A*Fintype.card B*(G\completeBipartiteGraph A B).edgeSet.ncard≤
      (cutMissingPairs G).card*d*(Fintype.card A+Fintype.card B) :=
  cutFloor_factor_bound (cutLocal_edges_floor G ht hl hd)

#print axioms cutDegree_split
#print axioms cutNeighbor_rectangle
#print axioms cutOwn_degree_square
#print axioms cutOwn_degree_cap
#print axioms cutLocal_edges_floor
#print axioms cutLocal_edges_factor_one
end
end SparsePartition.RealPower
