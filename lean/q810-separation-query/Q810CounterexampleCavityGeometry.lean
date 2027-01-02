import Q810CounterexampleLiftPaths
import Q810CounterexampleCavityPaths

namespace Q810.Counterexample
open SimpleGraph

theorem validPath_head_ne_parent {a : Arc} {z : BaseV} {p : List BaseV}
    (h : validPath a (z::p)) : z≠a.val.2 := by
  exact (h.2 0 a.val.2 z (by simp) (by simp)).symm

theorem liftWalk_first_ne_parent {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) {p : List BaseV}
    (hp : validPath (arcOf Y hxy) p) (hne:p≠[]) :
    (liftWalk Y x p (validPath_adjWord hp)).getVert 1≠y := by
  cases p with
  | nil => contradiction
  | cons z p =>
    have hs:=liftStep_spec Y x z (adjWord_cons.mp (validPath_adjWord hp)).1
    intro he
    have ha : AdjWord (Y.typ x) (z::p) := validPath_adjWord hp
    have ht : AdjWord (Y.typ (liftStep Y x z)) p := by
      rw [hs.2]
      exact (adjWord_cons.mp ha).2
    have he':liftStep Y x z=y:=by
      change (liftWalk Y (liftStep Y x z) p ht).getVert 0=y at he
      exact (SimpleGraph.Walk.getVert_zero (liftWalk Y (liftStep Y x z) p ht)).symm.trans he
    have hh:z=Y.typ y:=hs.2.symm.trans (congrArg Y.typ he')
    exact validPath_head_ne_parent hp hh

theorem liftWalk_getVert_take {n : ℕ} (Y : CoverData n) (x : Fin n) (p : List BaseV)
    (h : AdjWord (Y.typ x) p) (k : ℕ) (hk:k≤p.length) :
    (liftWalk Y x p h).getVert k=liftEnd Y x (p.take k) := by
  induction p generalizing x k with
  | nil =>
    have hk0:k=0:=by simpa using hk
    subst k
    rfl
  | cons z p ih =>
    cases k with
    | zero =>
      change (liftWalk Y x (z::p) h).getVert 0=x
      exact SimpleGraph.Walk.getVert_zero _
    | succ k =>
      have hk':k≤p.length:=by simpa using hk
      have hs:=liftStep_spec Y x z (adjWord_cons.mp h).1
      have ht : AdjWord (Y.typ (liftStep Y x z)) p := by
        rw [hs.2]
        exact (adjWord_cons.mp h).2
      change (liftWalk Y (liftStep Y x z) p ht).getVert k=
        liftEnd Y (liftStep Y x z) (p.take k)
      exact ih _ _ _ hk'

/-- A short cavity meets a given short path starting through the excluded
edge only at its own root. -/
theorem liftEnd_on_short_path {n : ℕ} (Y : CoverData n)
    {x y w : Fin n} (hxy : Y.G.Adj x y)
    (P : Y.G.Walk x w) (hP : P.IsPath)
    (hPpos:0<P.length) (hPshort:P.length≤2*R+1)
    (hfirst:P.getVert 1=y) {p : List BaseV}
    (hp : validPath (arcOf Y hxy) p) (hpl:p.length≤R)
    (hm:liftEnd Y x p∈P.support) : p=[] := by
  by_contra hn
  let wp:=liftWalk Y x p (validPath_adjWord hp)
  let q:=P.takeUntil (liftEnd Y x p) hm
  have hpb:p.length≤girthBound:=by unfold R girthBound at *;omega
  have hwp:wp.IsPath:=liftWalk_isPath Y hxy hp hpb
  have hq:q.IsPath:=hP.takeUntil hm
  have hql:q.length≤P.length:=SimpleGraph.Walk.length_takeUntil_le_length P hm
  have hwpl:wp.length=p.length:=liftWalk_length Y x p _
  have hlen:wp.length+q.length≤girthBound:=by unfold R girthBound at *;omega
  have he:=short_paths_unique Y hwp hq hlen
  have hpos:0<p.length:=by cases p <;> simp_all
  have hqlpos:1≤q.length:=by rw [←he,hwpl];omega
  have hqfirst:q.getVert 1=P.getVert 1:=by
    apply SimpleGraph.Walk.getVert_takeUntil hm
    exact hqlpos
  have hh:wp.getVert 1=y:=by rw [he,hqfirst,hfirst]
  exact liftWalk_first_ne_parent Y hxy hp hn hh

theorem liftEnd_ne_parent_short {n : ℕ} (Y : CoverData n)
    {x y : Fin n} (hxy : Y.G.Adj x y) {p : List BaseV}
    (hp : validPath (arcOf Y hxy) p) (hpl:p.length≤R) :
    liftEnd Y x p≠y := by
  intro he
  let P:Y.G.Walk x y:=SimpleGraph.Walk.cons hxy .nil
  have hP:P.IsPath:=by simp [P,hxy.ne]
  have hmem:liftEnd Y x p∈P.support:=by rw [he];exact P.end_mem_support
  have hh:=liftEnd_on_short_path Y hxy P hP (by simp [P]) (by simp [P,R])
    (by simp [P]) hp hpl hmem
  rw [hh] at he
  exact hxy.ne he

/-- Any two cavities started at opposite ends of a short native path,
and excluding its first and last edge, have disjoint vertex images. -/
theorem opposite_cavity_end_ne_short {n : ℕ} (Y : CoverData n)
    {x y xnext ynext : Fin n} (hxy:x≠y)
    (hxnext : Y.G.Adj x xnext) (hynext:Y.G.Adj y ynext)
    (P : Y.G.Walk x y) (hP:P.IsPath) (hPpos:0<P.length)
    (hPshort:P.length≤2*R+1)
    (hfirst:P.getVert 1=xnext) (hlast:P.reverse.getVert 1=ynext)
    {p q : List BaseV}
    (hp : validPath (arcOf Y hxnext) p) (hq : validPath (arcOf Y hynext) q)
    (hpl:p.length≤R) (hql:q.length≤R) :
    liftEnd Y x p≠liftEnd Y y q := by
  intro he
  let wx:=liftWalk Y x p (validPath_adjWord hp)
  let wy:=liftWalk Y y q (validPath_adjWord hq)
  have hpb:p.length≤girthBound:=by unfold R girthBound at *;omega
  have hqb:q.length≤girthBound:=by unfold R girthBound at *;omega
  have hxP:wx.IsPath:=liftWalk_isPath Y hxnext hp hpb
  have hyP:wy.IsPath:=liftWalk_isPath Y hynext hq hqb
  have hpne:p≠[]:=by
    intro hp0
    have hm:liftEnd Y y q∈P.reverse.support:=by
      rw [←he,hp0]
      exact P.reverse.end_mem_support
    have hq0:=liftEnd_on_short_path Y hynext P.reverse hP.reverse
      (by simpa using hPpos) (by simpa using hPshort) hlast hq hql hm
    rw [hp0,hq0] at he
    exact hxy he
  have hqne:q≠[]:=by
    intro hq0
    have hm:liftEnd Y x p∈P.support:=by rw [he,hq0];exact P.end_mem_support
    exact hpne (liftEnd_on_short_path Y hxnext P hP hPpos hPshort hfirst hp hpl hm)
  have hmeet:∀ v, v∈P.support → v∈wy.support → v=y:=by
    intro v hvP hvw
    obtain ⟨k,hk,hkv⟩:=List.mem_iff_getElem.mp hvw
    have hklw:k≤wy.length:=by
      rw [SimpleGraph.Walk.length_support] at hk
      omega
    have hkl:k≤q.length:=by
      have hlw:wy.length=q.length:=liftWalk_length Y y q (validPath_adjWord hq)
      omega
    have hkv0:wy.getVert k=v:=(SimpleGraph.Walk.getVert_eq_support_getElem wy hklw).trans hkv
    have htakevalid:validPath (arcOf Y hynext) (q.take k):=
      validPath_take _ _ hq k
    have hkv':liftEnd Y y (q.take k)=v:=by
      rw [←liftWalk_getVert_take Y y q (validPath_adjWord hq) k hkl]
      exact hkv0
    have hm:liftEnd Y y (q.take k)∈P.reverse.support:=by
      rw [hkv']
      simpa using hvP
    have hz:=liftEnd_on_short_path Y hynext P.reverse hP.reverse
      (by simpa using hPpos) (by simpa using hPshort) hlast htakevalid
      (by rw [List.length_take]; omega) hm
    rw [hz] at hkv'
    exact hkv'.symm
  let Q:=P.append wy
  have hQP:Q.IsPath:=append_path_of_only_common hP hyP hmeet
  let Q':Y.G.Walk x (liftEnd Y x p):=Q.copy rfl he.symm
  have hQ'P:Q'.IsPath:=by simpa [Q'] using hQP
  have hxl:wx.length=p.length:=liftWalk_length Y x p (validPath_adjWord hp)
  have hyl:wy.length=q.length:=liftWalk_length Y y q (validPath_adjWord hq)
  have hQl:Q'.length=P.length+wy.length:=by
    change (Q.copy rfl he.symm).length=P.length+wy.length
    rw [SimpleGraph.Walk.length_copy]
    exact SimpleGraph.Walk.length_append P wy
  have hsum:wx.length+Q'.length≤girthBound:=by
    rw [hxl,hQl,hyl]
    unfold R girthBound at *
    omega
  have hh:=short_paths_unique Y hxP hQ'P hsum
  have hQfirst:Q'.getVert 1=xnext:=by
    rw [show Q'.getVert 1=Q.getVert 1 by simp [Q',SimpleGraph.Walk.getVert_copy]]
    change (P.append wy).getVert 1=xnext
    rw [SimpleGraph.Walk.getVert_append']
    rw [if_pos (by omega)]
    exact hfirst
  have heq:wx.getVert 1=xnext:=
    (congrArg (fun a : Y.G.Walk x (liftEnd Y x p)=>a.getVert 1) hh).trans hQfirst
  exact liftWalk_first_ne_parent Y hxnext hp hpne heq

/-- Far case, including different components: two length-R cavity words
cannot meet if there is no native walk of length at most 2R between roots. -/
theorem opposite_cavity_end_ne_far {n : ℕ} (Y : CoverData n)
    {x y xnext ynext : Fin n}
    (hxnext : Y.G.Adj x xnext) (hynext:Y.G.Adj y ynext)
    (hfar : ∀ P : Y.G.Walk x y, 2*R < P.length)
    {p q : List BaseV}
    (hp : validPath (arcOf Y hxnext) p) (hq : validPath (arcOf Y hynext) q)
    (hpl:p.length≤R) (hql:q.length≤R) :
    liftEnd Y x p≠liftEnd Y y q := by
  intro he
  let wx:=liftWalk Y x p (validPath_adjWord hp)
  let wy:=liftWalk Y y q (validPath_adjWord hq)
  let P := wx.append (wy.reverse.copy he.symm rfl)
  have hh:=hfar P
  have hxl:wx.length=p.length:=liftWalk_length Y x p (validPath_adjWord hp)
  have hyl:wy.length=q.length:=liftWalk_length Y y q (validPath_adjWord hq)
  have hlen:P.length=p.length+q.length:=by
    change (wx.append (wy.reverse.copy he.symm rfl)).length=p.length+q.length
    rw [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.length_reverse,hxl,hyl]
  omega

#print axioms liftWalk_getVert_take
#print axioms liftWalk_first_ne_parent
#print axioms liftEnd_on_short_path
#print axioms liftEnd_ne_parent_short
#print axioms opposite_cavity_end_ne_short
#print axioms opposite_cavity_end_ne_far
end Q810.Counterexample
