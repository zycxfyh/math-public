import Q810CounterexampleCavityImage
import Q810CounterexampleProjectPaths
import Q810FullCounterexampleStatement

namespace Q810.Counterexample
open SimpleGraph Finset
open scoped BigOperators

/-- A graph may keep all cover edges or delete its one excluded parent edge.
All edges between vertices other than that parent are preserved. -/
def KeepsAway {n : ℕ} (Y : CoverData n) (K : SimpleGraph (Fin n)) (y : Fin n) : Prop :=
  K≤Y.G ∧ ∀ u v, u≠y → v≠y → Y.G.Adj u v → K.Adj u v

theorem keepsAway_self {n : ℕ} (Y : CoverData n) (y : Fin n) :
    KeepsAway Y Y.G y := ⟨le_rfl,fun _ _ _ _ h=>h⟩

theorem keepsAway_delete {n : ℕ} (Y : CoverData n) (x y : Fin n) :
    KeepsAway Y (Y.G \ SimpleGraph.edge x y) y := by
  refine ⟨sdiff_le,?_⟩
  intro u v hu hv hadj
  apply (SimpleGraph.sdiff_adj _ _ _ _).mpr
  refine ⟨hadj,?_⟩
  intro he
  rcases (SimpleGraph.edge_adj _ _ _ _).mp he with ⟨⟨_,h⟩|⟨h,_⟩,_⟩
  · exact hv h
  · exact hu h

/-- Membership in a word cluster implies actual induced native reachability
from its retained root, in any graph keeping the off-parent edges. -/
theorem wordCluster_reaches {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) (K : SimpleGraph (Fin n)) (hkeep:KeepsAway Y K y)
    (S : Finset (Fin n)) (hx:x∈S) {p : List BaseV}
    (hp:p∈cluster R (arcOf Y hxy) (wordRetained Y hxy S)) :
    sameComp K S x (liftEnd Y x p) := by
  classical
  have hp':p∈nodes R (arcOf Y hxy) ∧ openPath (wordRetained Y hxy S) p :=
    Finset.mem_filter.mp hp
  obtain ⟨hpl,hpv⟩:=(nodes_valid_iff R (arcOf Y hxy) p).mp hp'.1
  let w:=liftWalk Y x p (validPath_adjWord hpv)
  have hwlen:w.length=p.length:=liftWalk_length Y x p (validPath_adjWord hpv)
  have htake (j : ℕ) (hj:j≤p.length) :
      w.getVert j=liftEnd Y x (p.take j):=
    liftWalk_getVert_take Y x p (validPath_adjWord hpv) j hj
  have hret (j : ℕ) (hj:j≤p.length) : w.getVert j∈S:=by
    by_cases hzero:j=0
    · subst j
      simpa [SimpleGraph.Walk.getVert_zero] using hx
    · have hjp:0<j:=by omega
      have hh:=hp'.2 j (by simpa [Finset.mem_range] using Nat.lt_succ_of_le hj) hjp
      have hmem:liftEnd Y x (p.take j)∈S:=(Finset.mem_filter.mp hh).2
      rwa [htake j hj] 
  have hnot (j : ℕ) (hj:j≤p.length) : w.getVert j≠y:=by
    rw [htake j hj]
    apply liftEnd_ne_parent_short Y hxy (validPath_take _ _ hpv j)
    rw [List.length_take]
    omega
  have hreach : ∀ j≤p.length, sameComp K S x (w.getVert j):=by
    intro j
    induction j with
    | zero =>
      intro _
      rw [SimpleGraph.Walk.getVert_zero]
      exact ⟨hx,hx,SimpleGraph.Reachable.refl _⟩
    | succ j ih =>
      intro hj
      have hj0:j≤p.length:=by omega
      have hadj:Y.G.Adj (w.getVert j) (w.getVert (j+1)):=
        w.adj_getVert_succ (by rw [hwlen];omega)
      have hk:=hkeep.2 _ _ (hnot j hj0) (hnot (j+1) hj) hadj
      obtain ⟨hx',hz,hr⟩:=ih hj0
      have hnext:=hret (j+1) hj
      refine ⟨hx',hnext,?_⟩
      exact hr.trans (SimpleGraph.Adj.reachable (G:=K.induce (S:Set (Fin n))) hk)
  have hfinal:=hreach p.length le_rfl
  have hend:w.getVert p.length=liftEnd Y x p:=by
    rw [htake p.length le_rfl,List.take_length]
  rwa [hend] at hfinal

/-- All retained open words give distinct actual component vertices. -/
theorem wordGoodCount_le_compSize {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) (K : SimpleGraph (Fin n)) (hkeep:KeepsAway Y K y)
    (S : Finset (Fin n)) (hx:x∈S) :
    wordGoodCount Y hxy S≤compSize K S x := by
  classical
  unfold wordGoodCount
  split
  · let P:=cluster R (arcOf Y hxy) (wordRetained Y hxy S)
    have hinj:Set.InjOn (liftEnd Y x) (P:Set (List BaseV)):=by
      intro p hp q hq he
      have hp':p∈nodes R (arcOf Y hxy):=(Finset.mem_filter.mp hp).1
      have hq':q∈nodes R (arcOf Y hxy):=(Finset.mem_filter.mp hq).1
      obtain ⟨hpl,hpv⟩:=(nodes_valid_iff R (arcOf Y hxy) p).mp hp'
      obtain ⟨hql,hqv⟩:=(nodes_valid_iff R (arcOf Y hxy) q).mp hq'
      exact liftEnd_injective_short Y hxy hpv hqv hpl hql he
    have hsub:P.image (liftEnd Y x)⊆S.filter (fun z=>sameComp K S x z):=by
      intro z hz
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
      have hr:=wordCluster_reaches Y hxy K hkeep S hx hp
      have hmem : liftEnd Y x p∈S := hr.choose_spec.choose
      exact Finset.mem_filter.mpr ⟨hmem,hr⟩
    change P.card≤(S.filter (fun z=>sameComp K S x z)).card
    rw [←Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  · exact Nat.zero_le _

/-- A prefix of any retained simple native path avoiding the parent first
edge appears as an open word in the actual retained cavity. -/
theorem projected_prefix_open {n : ℕ} (Y : CoverData n) {x y z : Fin n}
    (hxy : Y.G.Adj x y) (S : Finset (Fin n)) (P : Y.G.Walk x z)
    (hP:P.IsPath) (hfirst:P.getVert 1≠y)
    (hret : ∀ i≤P.length, P.getVert i∈S)
    (k : ℕ) (hk:k≤P.length) (hkr:k≤R) :
    (walkWord Y P).take k∈cluster R (arcOf Y hxy) (wordRetained Y hxy S) := by
  classical
  have hv:=walkWord_valid Y hxy P hP hfirst
  have hlen:=walkWord_length Y P
  have hvk:=validPath_take _ _ hv k
  have hlk:((walkWord Y P).take k).length=k:=by
    rw [List.length_take,hlen,min_eq_left hk]
  apply Finset.mem_filter.mpr
  refine ⟨(nodes_valid_iff R (arcOf Y hxy) _).mpr ⟨by omega,hvk⟩,?_⟩
  intro j hj hjpos
  have hjk:j≤k:=by
    have hh:=Finset.mem_range.mp hj
    rw [hlk] at hh
    omega
  have htake:((walkWord Y P).take k).take j=(walkWord Y P).take j:=by
    rw [List.take_take,min_eq_left hjk]
  rw [htake]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_erase.mpr ⟨?_,?_⟩,?_⟩
  · have hjl:((walkWord Y P).take j).length=j:=by
      rw [List.length_take,hlen,min_eq_left (hjk.trans hk)]
    intro he
    rw [he] at hjl
    simp at hjl
    omega
  · exact (nodes_valid_iff R (arcOf Y hxy) _).mpr
      ⟨by rw [List.length_take];omega,validPath_take _ _ hv j⟩
  · rw [liftEnd_take_walkWord]
    exact hret j (hjk.trans hk)

/-- On the no-frontier event, the actual retained component cannot escape
the cavity image if its excluded first edge is unavailable. -/
theorem component_confined_on_clean {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) (K : SimpleGraph (Fin n)) (hle:K≤Y.G)
    (S : Finset (Fin n)) (hblock:¬K.Adj x y ∨ y∉S)
    (hclean:avoidsFrontier R (arcOf Y hxy) (wordRetained Y hxy S))
    {z : Fin n} (hr:sameComp K S x z) :
    z=x ∨ z∈wordImage Y hxy := by
  classical
  by_cases he:z=x
  · exact Or.inl he
  right
  obtain ⟨hx,hz,hr⟩:=hr
  obtain ⟨p,hp⟩:=hr.exists_isPath
  let f : K.induce (S:Set (Fin n)) →g Y.G :=
    { toFun:=Subtype.val
      map_rel':=fun h=>hle h }
  let P := p.map f
  have hP:P.IsPath:=hp.map Subtype.val_injective
  have hppos:0<p.length:=by
    by_contra! h
    have heq:=SimpleGraph.Walk.eq_of_length_eq_zero (p:=p) (by omega)
    exact he (congrArg Subtype.val heq).symm
  have hfirst:P.getVert 1≠y:=by
    intro h
    have hh:(p.getVert 1).val=y:=by
      rw [SimpleGraph.Walk.getVert_map] at h
      exact h
    rcases hblock with hn|hn
    · apply hn
      have ha:=p.adj_getVert_succ (i:=0) hppos
      have hh':K.Adj x (p.getVert 1).val:=by
        simpa [SimpleGraph.Walk.getVert_zero] using ha
      rwa [hh] at hh'
    · exact hn (hh ▸ (p.getVert 1).property)
  have hret:∀ i≤P.length,P.getVert i∈S:=by
    intro i _
    rw [SimpleGraph.Walk.getVert_map]
    exact (p.getVert i).property
  have hlen:P.length<R:=by
    by_contra! hn
    have hm:=projected_prefix_open Y hxy S P hP hfirst hret R hn le_rfl
    have hh:=hclean _ hm
    rw [List.length_take,walkWord_length,min_eq_left hn] at hh
    omega
  have hmem:=projected_prefix_open Y hxy S P hP hfirst hret P.length le_rfl (by omega)
  rw [show (walkWord Y P).take P.length=walkWord Y P by
    rw [←walkWord_length Y P,List.take_length]] at hmem
  have hnodes:(walkWord Y P)∈nodes R (arcOf Y hxy):=(Finset.mem_filter.mp hmem).1
  have hnon:(walkWord Y P)≠[]:=by
    intro hh
    have h:=walkWord_length Y P
    rw [hh] at h
    simp at h
    have hl:=SimpleGraph.Walk.length_map f p
    change P.length=p.length at hl
    omega
  exact Finset.mem_image.mpr ⟨walkWord Y P,Finset.mem_erase.mpr ⟨hnon,hnodes⟩,
    liftEnd_walkWord Y P⟩

#print axioms keepsAway_self
#print axioms keepsAway_delete
#print axioms wordCluster_reaches
#print axioms wordGoodCount_le_compSize
#print axioms projected_prefix_open
#print axioms component_confined_on_clean
end Q810.Counterexample
