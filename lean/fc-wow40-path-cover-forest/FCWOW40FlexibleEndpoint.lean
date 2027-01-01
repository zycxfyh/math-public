/- On an actual simple path with adjacent distinct endpoints, any
   supported vertex can be chosen as a path endpoint without changing
   the underlying vertex set. This is the next independent obligation
   for the connected path-cover bound; no full apex theorem here. -/
import FCWOW40CyclePaths

namespace FCWOW40FlexibleEndpoint
open SimpleGraph Finset FCWOW40CyclePaths
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem path_start_flexible_of_adjacent {u v z : V} (p : G.Walk u v)
    (hp : p.IsPath) (hadj : G.Adj u v) (hz : z∈p.support) :
    ∃ w : V, ∃ q : G.Walk z w, q.IsPath ∧ q.support.toFinset=p.support.toFinset := by
  by_cases hzu : z=u
  · subst z
    exact ⟨v,p,hp,rfl⟩
  by_cases hzv : z=v
  · subst z
    exact ⟨u,p.reverse,hp.reverse,by ext x; simp⟩
  by_cases he : s(u,v)∈p.edges
  · have heq := hp.eq_adj_toWalk_of_mem_edges he
    rw [heq] at hz
    have hcases : z=u ∨ z=v := by simpa using hz
    exact (hcases.elim hzu hzv).elim
  · have he' : s(v,u)∉p.edges := by
      intro h
      have hswap : s(v,u)=s(u,v) := Sym2.eq_swap
      exact he (hswap ▸ h)
    let c := Walk.cons hadj.symm p
    have hc : c.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨hp,he'⟩
    have hzc : z∈c.support := by
      simp only [c,Walk.support_cons,List.mem_cons]
      exact Or.inr hz
    let r := c.rotate z hzc
    have hr : r.IsCycle := (Walk.isCycle_rotate hzc).mpr hc
    let q := r.tail.reverse
    have hq : q.IsPath := hr.isPath_tail.reverse
    have hrc : r.support.toFinset=c.support.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      exact Walk.mem_support_rotate_iff c z hzc
    have hcp : c.support.toFinset=p.support.toFinset := by
      ext x
      simp only [c,Walk.support_cons,List.mem_toFinset,List.mem_cons]
      constructor
      · rintro (rfl|hx)
        · exact p.end_mem_support
        · exact hx
      · exact Or.inr
    have hqt : q.support.toFinset=r.tail.support.toFinset := by
      change r.tail.reverse.support.toFinset=r.tail.support.toFinset
      rw [Walk.support_reverse]
      ext x
      simp only [List.mem_toFinset,List.mem_reverse]
    exact ⟨r.snd,q,hq,hqt.trans ((cycle_root_support r hr).symm.trans (hrc.trans hcp))⟩

end FCWOW40FlexibleEndpoint
