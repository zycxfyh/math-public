import Q810CrossBase
import Q810Restriction

/-! A disjoint-union shore is invariant under native graph walks. -/
namespace Q810
open SimpleGraph
variable {V : Type*} [LinearOrder V] [Fintype V]

def NoCross (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u v : V, u ∈ A → v ∉ A → ¬ G.Adj u v

theorem noCross_opposite (G : SimpleGraph V) (A : Finset V) (h : NoCross G A) :
    NoCross G (opposite A) := by
  intro u v hu hv ha
  have hu' : u ∉ A := (mem_opposite A u).mp hu
  have hv' : v ∈ A := by
    by_contra hn
    exact hv ((mem_opposite A v).mpr hn)
  exact h v u hv' hu' ha.symm

theorem adj_noCross_same (G : SimpleGraph V) (A : Finset V) (h : NoCross G A)
    {u v : V} (ha : G.Adj u v) : u ∈ A ↔ v ∈ A := by
  constructor
  · intro hu
    by_contra hv
    exact h u v hu hv ha
  · intro hv
    by_contra hu
    exact h v u hv hu ha.symm

theorem reachable_noCross_same (G : SimpleGraph V) (A : Finset V) (h : NoCross G A)
    {u v : V} (hr : G.Reachable u v) : u ∈ A ↔ v ∈ A := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons ha p ih => exact (adj_noCross_same G A h ha).trans ih

def retainIn (A : Finset V) (q : Query V) (hl : q.left ∈ A) (hr : q.right ∈ A) :
    Query V :=
  ⟨(q.left,q.right,q.kept ∩ A),q.ordered,
    Finset.mem_inter.mpr ⟨q.left_mem,hl⟩,Finset.mem_inter.mpr ⟨q.right_mem,hr⟩⟩

theorem connected_noCross_retain (G : SimpleGraph V) (A : Finset V) (hG : NoCross G A)
    (q : Query V) (hl : q.left ∈ A) (hr : q.right ∈ A) :
    connected G q ↔ connected G (retainIn A q hl hr) := by
  let I := G.induce (q.kept : Set V)
  let l : (q.kept : Set V) := ⟨q.left,q.left_mem⟩
  let r : (q.kept : Set V) := ⟨q.right,q.right_mem⟩
  let Z : Set (q.kept : Set V) := {z | z.val ∈ A}
  constructor
  · intro hc
    have hreach : I.Reachable l r := hc
    obtain ⟨p⟩ := hreach
    let out : I →g G := { toFun := Subtype.val, map_rel' := fun e => e }
    have hall : ∀ x ∈ p.support, x ∈ Z := by
      intro x hx
      have he : I.Reachable l x :=
        SimpleGraph.Walk.reachable_of_mem_support (w := p) p.start_mem_support hx
      have hh : G.Reachable q.left x.val := SimpleGraph.Reachable.map out he
      exact (reachable_noCross_same G A hG hh).mp hl
    let f : (I.induce Z) →g G.induce ((q.kept ∩ A : Finset V) : Set V) :=
      { toFun := fun z => ⟨z.val.val,Finset.mem_inter.mpr ⟨z.val.property,z.property⟩⟩
        map_rel' := fun e => e }
    exact ⟨(p.induce Z hall).map f⟩
  · intro hc
    let f : G.induce ((q.kept ∩ A : Finset V) : Set V) →g I :=
      { toFun := fun z => ⟨z.val,(Finset.mem_inter.mp z.property).1⟩
        map_rel' := fun e => e }
    exact SimpleGraph.Reachable.map f hc

theorem mismatch_noCross_same (G H : SimpleGraph V) (A : Finset V)
    (hg : NoCross G A) (hh : NoCross H A) {q : Query V}
    (hq : q ∈ mismatches G H) : q.left ∈ A ↔ q.right ∈ A := by
  have hG : connected G q → (q.left ∈ A ↔ q.right ∈ A) :=
    fun h => reachable_noCross_same G A hg (connected_lift G q h)
  have hH : connected H q → (q.left ∈ A ↔ q.right ∈ A) :=
    fun h => reachable_noCross_same H A hh (connected_lift H q h)
  constructor
  · intro hl
    by_contra hn
    exact (mem_mismatches G H q).mp hq
      ⟨fun hc => False.elim (hn ((hG hc).mp hl)),
        fun hc => False.elim (hn ((hH hc).mp hl))⟩
  · intro hr
    by_contra hn
    exact (mem_mismatches G H q).mp hq
      ⟨fun hc => False.elim (hn ((hG hc).mpr hr)),
        fun hc => False.elim (hn ((hH hc).mpr hr))⟩

end Q810
