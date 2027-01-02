import Q810CounterexampleBase
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

namespace Q810.Counterexample
open SimpleGraph

/-- The native walk has no two-step immediate reversal. -/
def NoBacktrack {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) : Prop :=
  ∀ i : ℕ, i+2≤p.length → p.getVert i ≠ p.getVert (i+2)

/-- Two different short paths would give a short actual cycle. -/
theorem short_paths_unique {n : ℕ} (Y : CoverData n)
    {x y : Fin n} {p q : Y.G.Walk x y}
    (hp : p.IsPath) (hq : q.IsPath) (h : p.length+q.length≤girthBound) :
    p=q := by
  by_contra hne
  obtain ⟨w,_,_,c,hc,hlen⟩:=hp.exists_isCycle_length_le_add_of_ne hq hne
  exact (not_lt_of_ge (hlen.trans h)) (Y.highGirth w c hc)

/-- A nonbacktracking walk of length at most the girth bound is a path. -/
theorem short_nonbacktrack_isPath {n : ℕ} (Y : CoverData n)
    {x y : Fin n} (p : Y.G.Walk x y)
    (hlen : p.length≤girthBound) (hn : NoBacktrack p) : p.IsPath := by
  induction p with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | @cons u v w huv p ih =>
    have hpLen : p.length≤girthBound := by
      have hh:=(show (SimpleGraph.Walk.cons huv p).length≤girthBound from hlen)
      rw [SimpleGraph.Walk.length_cons] at hh
      omega
    have hpNB : NoBacktrack p := by
      intro i hi
      have h:=hn (i+1) (by rw [SimpleGraph.Walk.length_cons];omega)
      simpa [SimpleGraph.Walk.getVert_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    have hp:=ih hpLen hpNB
    by_cases hu:u∈p.support
    · let q:=p.takeUntil u hu
      have hql:q.length≤p.length:=SimpleGraph.Walk.length_takeUntil_le_length p hu
      have hqu:p.getVert q.length=u:=SimpleGraph.Walk.getVert_length_takeUntil hu
      have hqpath:q.IsPath:=hp.takeUntil hu
      have hq2:2≤q.length:=by
        by_contra! hsmall
        have hc:q.length=0∨q.length=1:=by omega
        rcases hc with hzero|hone
        · rw [hzero,SimpleGraph.Walk.getVert_zero] at hqu
          exact huv.ne hqu.symm
        · have hbad:=hn 0 (by rw [SimpleGraph.Walk.length_cons];omega)
          have hh:p.getVert 1=u:=by rwa [hone] at hqu
          apply hbad
          simp [SimpleGraph.Walk.getVert_cons_succ,SimpleGraph.Walk.getVert_zero,hh]
      let c:=SimpleGraph.Walk.cons huv q
      have hcpath:c.tail.IsPath:=by simpa [c,SimpleGraph.Walk.tail_cons] using hqpath
      have hc3:3≤c.length:=by simp [c,SimpleGraph.Walk.length_cons];omega
      have hc:c.IsCycle:=SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hcpath,hc3⟩
      have hcl:c.length≤girthBound:=by
        have hh:=hlen
        rw [SimpleGraph.Walk.length_cons] at hh
        simp [c,SimpleGraph.Walk.length_cons]
        omega
      exact False.elim ((not_lt_of_ge hcl) (Y.highGirth u c hc))
    · exact hp.cons hu

/-- Concatenating two paths meeting only at their common endpoint gives a
path.  Stated in membership form for the off-geodesic cavity arguments. -/
theorem append_path_of_only_common {V : Type*} {G : SimpleGraph V}
    {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ v, v∈p.support → v∈q.support → v=y) :
    (p.append q).IsPath := by
  have htail:q.tail.IsPath:=hq.tail
  apply (SimpleGraph.Walk.isPath_append p q).mpr
  refine ⟨hp,htail,?_⟩
  intro v hvp hvq
  have hvq' : v∈q.support := List.mem_of_mem_tail hvq
  have he:=h v hvp hvq'
  subst v
  have hnodup := (SimpleGraph.Walk.isPath_def q).mp hq
  cases q with
  | nil => simp at hvq
  | cons h q' =>
    rw [SimpleGraph.Walk.support_cons] at hnodup
    exact (List.nodup_cons.mp hnodup).1 (by simpa using hvq)

#print axioms short_paths_unique
#print axioms short_nonbacktrack_isPath
#print axioms append_path_of_only_common
end Q810.Counterexample
