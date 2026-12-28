import LovaszSevenStrongBound

namespace LovaszMin.SevenStrongAudit
open Classical FourSmallGeneral FourGenericHierarchy SevenResidual
noncomputable section

theorem original_order_five {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4→Finset V)
    (hn : Fintype.card V=5) (hZ : ∀ i,(Z i).card≤1)
    (ha : ∀ i,∃ M : G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
       M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v=>3≤G.degree v)).card≤1 :=
  native_bound_of_labeled
    (fun g ds ha hm=>FiveAllRootBound.five_any_tests_high_at_most_one g ds ha hm)
    G Z hn hZ ha hm

theorem original_order_seven {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4→Finset V)
    (hn : Fintype.card V=7) (hZ : ∀ i,(Z i).card≤1)
    (ha : ∀ i,∃ M : G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
       M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v=>3≤G.degree v)).card≤2 :=
  native_bound_of_labeled seven_high_at_most_two G Z hn hZ ha hm

theorem original_order_nine {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4→Finset V)
    (hn : Fintype.card V=9) (hZ : ∀ i,(Z i).card≤1)
    (ha : ∀ i,∃ M : G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
       M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v=>3≤G.degree v)).card≤3 :=
  native_bound_of_labeled nine_high_at_most_three G Z hn hZ ha hm

/-- C5 plus one chord: every deletion is feasible, two vertices have
degree 3, but not minimal. This lies beyond the newly stronger bound,
while the previous ≤2 bound alone would not reject it. -/
def chordAdj (a b : Fin 5) : Bool :=
  decide (a.val+1=b.val ∨ b.val+1=a.val ∨
    (a=0∧b=4)∨(a=4∧b=0)∨(a=0∧b=2)∨(a=2∧b=0))

def chord5 : Graph 5 := ⟨chordAdj,by decide +kernel,by decide +kernel⟩
def marks5 (i : Fin 4) : Option (Fin 5) := some (Fin.castLE (by decide) i)
theorem chord5_adm : AdmissibleT chord5 marks5 := by
  intro i
  apply (perfectB_iff _ _).mp
  revert i
  decide +kernel
theorem chord5_high_exact : (High chord5).card=2 := by decide +kernel
theorem chord5_not_minimal : ¬MinimalT chord5 marks5 := by
  intro hm
  have h := FiveAllRootBound.five_any_tests_high_at_most_one chord5 marks5 chord5_adm hm
  rw [chord5_high_exact] at h
  omega

/-- Two triangles sharing a center, with one outer root expanded into
a two-edge path. It supplies two high vertices and a marked leaf; all
four deletion matchings are feasible and original edge-minimality holds. -/
def positive7Adj (a b : Fin 7) : Bool :=
  let e := [(0,5),(5,6),(1,6),(4,6),(1,4),(2,4),(3,4),(2,3)]
  e.any fun (u,v)=>decide ((a.val=u∧b.val=v)∨(a.val=v∧b.val=u))
def positive7 : Graph 7 := ⟨positive7Adj,by decide +kernel,by decide +kernel⟩
theorem positive7_adm : AdmissibleT positive7 SevenResidual.marks := by
  intro i
  apply (perfectB_iff _ _).mp
  revert i
  decide +kernel
theorem positive7_minimal : MinimalT positive7 SevenResidual.marks := by
  intro a b he
  have h : ∀ (x y : Fin 7),positive7.adj x y=true →
      ∃ i : Fin 4,perfectB (removeEdge positive7 x y) (SevenResidual.marks i)=false := by decide +kernel
  obtain ⟨i,hi⟩ := h a b he
  refine ⟨i,?_⟩
  intro hp
  have hh := (perfectB_iff _ _).mpr hp
  rw [hi] at hh
  contradiction
theorem positive7_high_exact : (High positive7).card=2 := by decide +kernel

theorem reject_missing_certificate : checkBoard #[] 0 1 (choose4 3 5 5 6)=false := by decide +kernel
theorem reject_empty_mates : valid (board 0 1 (choose4 3 5 5 6)) (.avoid 0 4 #[])=false := by decide +kernel

#print axioms original_order_five
#print axioms original_order_seven
#print axioms original_order_nine
#print axioms chord5_not_minimal
#print axioms positive7_adm
#print axioms positive7_minimal
#print axioms positive7_high_exact
#print axioms reject_missing_certificate
#print axioms reject_empty_mates
end
end LovaszMin.SevenStrongAudit

