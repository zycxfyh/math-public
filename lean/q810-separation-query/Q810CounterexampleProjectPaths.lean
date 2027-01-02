import Q810CounterexampleLiftPaths

namespace Q810.Counterexample
open SimpleGraph

/-- The base-type word of a native cover walk, omitting its initial vertex. -/
def walkWord {n : ℕ} (Y : CoverData n) {x z : Fin n} (p : Y.G.Walk x z) :
    List BaseV := p.support.tail.map Y.typ

theorem walkWord_cons {n : ℕ} (Y : CoverData n) {x z w : Fin n}
    (h : Y.G.Adj x z) (p : Y.G.Walk z w) :
    walkWord Y (SimpleGraph.Walk.cons h p)=Y.typ z::walkWord Y p := by
  cases p <;> simp [walkWord,SimpleGraph.Walk.support_cons]

theorem walkWord_length {n : ℕ} (Y : CoverData n) {x z : Fin n}
    (p : Y.G.Walk x z) : (walkWord Y p).length=p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => rw [walkWord_cons,List.length_cons,ih,SimpleGraph.Walk.length_cons]

theorem liftEnd_walkWord {n : ℕ} (Y : CoverData n) {x z : Fin n}
    (p : Y.G.Walk x z) : liftEnd Y x (walkWord Y p)=z := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [walkWord_cons,liftEnd,liftStep_unique Y h]
    exact ih

theorem liftEnd_take_walkWord {n : ℕ} (Y : CoverData n) {x z : Fin n}
    (p : Y.G.Walk x z) (k : ℕ) :
    liftEnd Y x ((walkWord Y p).take k)=p.getVert k := by
  induction p generalizing k with
  | nil => simp [walkWord,liftEnd]
  | cons h p ih =>
    cases k with
    | zero => simp [liftEnd,SimpleGraph.Walk.getVert_zero]
    | succ k =>
      rw [walkWord_cons,List.take_succ_cons,liftEnd,liftStep_unique Y h,
        SimpleGraph.Walk.getVert_cons_succ]
      exact ih k

theorem typed_neighbors_distinct {n : ℕ} (Y : CoverData n) {x u v : Fin n}
    (hu : Y.G.Adj x u) (hv : Y.G.Adj x v) (hne:u≠v) :
    Y.typ u≠Y.typ v := by
  intro he
  have hu' := liftStep_unique Y hu
  have hv' := liftStep_unique Y hv
  rw [he,hv'] at hu'
  exact hne hu'.symm

theorem walkProjection_valid_nil (a : Arc) : validPath a [] := by
  constructor
  · intro k u v hu hv
    cases k with
    | zero =>
      simp at hu hv
      subst u
      subst v
      exact a.property.symm
    | succ k =>
      cases k <;> simp at hv
  · intro k u v hu hv
    cases k <;> simp at hv

theorem walkProjection_valid_cons {a : Arc} {z : BaseV} {p : List BaseV}
    (hz : base.Adj a.val.1 z) (hne : z≠a.val.2)
    (ht : validPath (⟨(z,a.val.1),hz.symm⟩:Arc) p) :
    validPath a (z::p) := by
  constructor
  · intro k u v hu hv
    cases k with
    | zero =>
      simp at hu hv
      subst u
      subst v
      exact a.property.symm
    | succ k =>
      exact ht.1 k u v (by simpa [Nat.succ_eq_add_one] using hu)
        (by simpa [Nat.succ_eq_add_one,Nat.add_assoc] using hv)
  · intro k u v hu hv
    cases k with
    | zero =>
      simp at hu hv
      subst u
      subst v
      exact hne.symm
    | succ k =>
      exact ht.2 k u v (by simpa [Nat.succ_eq_add_one] using hu)
        (by simpa [Nat.succ_eq_add_one,Nat.add_assoc] using hv)

/-- Project a native simple path whose first step avoids the excluded
neighbor. Local bijectivity prevents typed backtracking. -/
theorem walkWord_valid {n : ℕ} (Y : CoverData n)
    {x y z : Fin n} (hxy : Y.G.Adj x y)
    (p : Y.G.Walk x z) (hp:p.IsPath)
    (hfirst:p.getVert 1≠y) :
    validPath (arcOf Y hxy) (walkWord Y p) := by
  induction p generalizing y with
  | nil => exact walkProjection_valid_nil _
  | @cons u v w huv p ih =>
    have hvy:v≠y:=by
      simpa [SimpleGraph.Walk.getVert_cons_succ,SimpleGraph.Walk.getVert_zero] using hfirst
    have ht: Y.typ v≠Y.typ y:=typed_neighbors_distinct Y huv hxy hvy
    obtain ⟨hp',hnot⟩:=(SimpleGraph.Walk.cons_isPath_iff huv p).mp hp
    have hfirst' : p.getVert 1≠u := by
      intro he
      apply hnot
      rw [←he]
      exact p.getVert_mem_support 1
    rw [walkWord_cons]
    exact walkProjection_valid_cons (Y.map_adj huv) ht (ih huv.symm hp' hfirst')

#print axioms walkWord_cons
#print axioms walkWord_length
#print axioms liftEnd_walkWord
#print axioms liftEnd_take_walkWord
#print axioms typed_neighbors_distinct
#print axioms walkProjection_valid_nil
#print axioms walkProjection_valid_cons
#print axioms walkWord_valid
end Q810.Counterexample
