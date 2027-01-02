import Q810CoverWord
import Q810CounterexampleBase
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Prod

namespace Q810.Counterexample.CoverVoltage
open CoverWord

def label (x y : BaseV) : EdgeLabel :=
  ⟨(x.val+y.val)%25, by omega⟩

theorem label_symm (x y : BaseV) : label x y = label y x := by
  apply Fin.ext
  simp [label,Nat.add_comm]

theorem label_local {x y z : BaseV} (h : x ≠ z) : label x y ≠ label y z := by
  intro he
  have hh := congrArg Fin.val he
  change (x.val+y.val)%25 = (y.val+z.val)%25 at hh
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  apply h
  apply Fin.ext
  omega

abbrev Sheet (L : Nat) := Equiv.Perm (Word L)
abbrev Vertex (L : Nat) := BaseV × Sheet L

theorem sheet_finite (L : Nat) : Finite (Sheet L) := by
  apply Finite.of_injective (fun p : Sheet L => (p : Word L → Word L))
  intro p q h
  apply Equiv.ext
  intro w
  exact congrFun h w

/-- Sheet update is Equiv.trans, not an abstract action assumption. -/
def liftGraph (X : SimpleGraph BaseV) (L : Nat) : SimpleGraph (Vertex L) where
  Adj p q := X.Adj p.1 q.1 ∧ q.2 = p.2.trans (sigma L (label p.1 q.1))
  symm := ⟨by
    intro p q h
    refine ⟨h.1.symm, ?_⟩
    rw [label_symm q.1 p.1,h.2]
    ext w
    simp only [Equiv.trans_apply,sigma_twice]⟩
  loopless := ⟨fun _ h => X.irrefl h.1⟩

theorem lift_map_adj {X : SimpleGraph BaseV} {L : Nat}
    {p q : Vertex L} (h : (liftGraph X L).Adj p q) : X.Adj p.1 q.1 := h.1

theorem lift_neighbor {X : SimpleGraph BaseV} {L : Nat}
    (p : Vertex L) (z : BaseV) (h : X.Adj p.1 z) :
    ∃! q : Vertex L, (liftGraph X L).Adj p q ∧ q.1 = z := by
  refine ⟨(z,p.2.trans (sigma L (label p.1 z))),⟨⟨h,rfl⟩,rfl⟩,?_⟩
  rintro q ⟨hq,hz⟩
  apply Prod.ext hz
  have he := hq.2
  simpa only [hz] using he

theorem same_neighbor {X : SimpleGraph BaseV} {L : Nat}
    {p q r : Vertex L} (hq : (liftGraph X L).Adj p q)
    (hr : (liftGraph X L).Adj p r) (he : q.1 = r.1) : q = r := by
  apply Prod.ext he
  have hq' := hq.2
  have hr' := hr.2
  rw [he] at hq'
  exact hq'.trans hr'.symm

/-- Literal edge labels along the actual finite native walk. -/
def walkLabels {X : SimpleGraph BaseV} {L : Nat} {a b : Vertex L}
    (p : (liftGraph X L).Walk a b) : List EdgeLabel :=
  List.ofFn (fun i : Fin p.length =>
    label (p.getVert i.val).1 (p.getVert (i.val+1)).1)

@[simp] theorem labels_length {X : SimpleGraph BaseV} {L : Nat} {a b : Vertex L}
    (p : (liftGraph X L).Walk a b) : (walkLabels p).length = p.length := by
  simp [walkLabels]

theorem labels_cons {X : SimpleGraph BaseV} {L : Nat} {a b c : Vertex L}
    (h : (liftGraph X L).Adj a b) (p : (liftGraph X L).Walk b c) :
    walkLabels (p.cons h) = label a.1 b.1 :: walkLabels p := by
  simp [walkLabels, List.ofFn_succ, SimpleGraph.Walk.getVert_cons_succ]

theorem walk_eval {X : SimpleGraph BaseV} {L : Nat} {a b : Vertex L}
    (p : (liftGraph X L).Walk a b) (w : Word L) :
    (walkLabels p).foldl (stepList L) (a.2 w).val = (b.2 w).val := by
  induction p with
  | nil => simp [walkLabels]
  | @cons u v z h p ih =>
    rw [labels_cons,List.foldl_cons]
    have he : (v.2 w).val = stepList L (u.2 w).val (label u.1 v.1) := by
      rw [h.2]
      rfl
    rw [←he]
    exact ih

theorem labels_chain {X : SimpleGraph BaseV} {L : Nat} {a : Vertex L}
    (p : (liftGraph X L).Walk a a) (hp : p.IsCycle) :
    (walkLabels p).IsChain (fun x y => x ≠ y) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hil : i+1 < p.length := by simpa using hi
  have hilt : i < p.length := by omega
  simp only [walkLabels,List.getElem_ofFn]
  intro he
  have ht : (p.getVert i).1 = (p.getVert (i+2)).1 := by
    by_contra hn
    exact label_local hn he
  have h1 : (liftGraph X L).Adj (p.getVert i) (p.getVert (i+1)) :=
    p.adj_getVert_succ hilt
  have h2 : (liftGraph X L).Adj (p.getVert (i+1)) (p.getVert (i+2)) :=
    p.adj_getVert_succ hil
  have hh := same_neighbor h1.symm h2 ht
  have hn := hp.getVert_sub_one_ne_getVert_add_one (i := i+1) (by omega)
  exact hn (by simpa using hh)

theorem high_girth (X : SimpleGraph BaseV) (L : Nat) (a : Vertex L)
    (p : (liftGraph X L).Walk a a) (hp : p.IsCycle) : L < p.length := by
  by_contra hn
  have hl : p.length ≤ L := by omega
  have hw : ValidWord L (walkLabels p) :=
    ⟨by simpa using hl,labels_chain p hp⟩
  let w : Word L := a.2.symm (empty L)
  have hs : a.2 w = empty L := by simp [w]
  have he := walk_eval p w
  rw [hs] at he
  change (walkLabels p).foldl (stepList L) [] = [] at he
  rw [fold_word L _ hw] at he
  have hzero : (walkLabels p).reverse.length = 0 := congrArg List.length he
  rw [List.length_reverse,labels_length] at hzero
  have hthree := hp.three_le_length
  omega

end Q810.Counterexample.CoverVoltage
