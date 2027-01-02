import Q810CounterexampleShortPaths

namespace Q810.Counterexample
open SimpleGraph

/-- Arc type of a native oriented edge, with next vertex x and parent y. -/
def arcOf {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (h : Y.G.Adj x y) : Arc :=
  ⟨(Y.typ x,Y.typ y),Y.map_adj h⟩

/-- Total lift with a harmless fallback outside the typed domain. All uses
in valid words proved below meet the actual incident-neighbor guard. -/
noncomputable def liftStep {n : ℕ} (Y : CoverData n) (x : Fin n) (z : BaseV) : Fin n := by
  classical
  exact if h : base.Adj (Y.typ x) z
    then Classical.choose (Y.lift_neigh x z h).exists else x

theorem liftStep_spec {n : ℕ} (Y : CoverData n) (x : Fin n) (z : BaseV)
    (h : base.Adj (Y.typ x) z) :
    Y.G.Adj x (liftStep Y x z) ∧ Y.typ (liftStep Y x z)=z := by
  classical
  unfold liftStep
  rw [dif_pos h]
  exact Classical.choose_spec (Y.lift_neigh x z h).exists

theorem liftStep_unique {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (h : Y.G.Adj x y) : liftStep Y x (Y.typ y)=y := by
  have ht:=Y.map_adj h
  have hs:=liftStep_spec Y x (Y.typ y) ht
  obtain ⟨z,hz,hu⟩:=Y.lift_neigh x (Y.typ y) ht
  exact (hu _ hs).trans (hu _ ⟨h,rfl⟩).symm

def AdjWord (x : BaseV) (p : List BaseV) : Prop :=
  ∀ k u v, (x::p)[k]?=some u → (x::p)[k+1]?=some v → base.Adj u v

theorem adjWord_cons {x z : BaseV} {p : List BaseV} :
    AdjWord x (z::p) ↔ base.Adj x z ∧ AdjWord z p := by
  constructor
  · intro h
    refine ⟨h 0 x z (by simp) (by simp),?_⟩
    intro k u v hu hv
    exact h (k+1) u v (by simpa using hu) (by simpa [Nat.add_assoc] using hv)
  · rintro ⟨hz,h⟩ k u v hu hv
    cases k with
    | zero =>
      simp at hu hv
      subst u
      subst v
      exact hz
    | succ k =>
      exact h k u v (by simpa [Nat.succ_eq_add_one] using hu)
        (by simpa [Nat.succ_eq_add_one,Nat.add_assoc] using hv)

theorem validPath_adjWord {a : Arc} {p : List BaseV} (h : validPath a p) :
    AdjWord a.val.1 p := by
  intro k u v hu hv
  exact h.1 (k+1) u v (by simpa using hu) (by simpa [Nat.add_assoc] using hv)

noncomputable def liftEnd {n : ℕ} (Y : CoverData n) : Fin n → List BaseV → Fin n
  | x,[] => x
  | x,z::p => liftEnd Y (liftStep Y x z) p

noncomputable def liftWalk {n : ℕ} (Y : CoverData n) :
    (x : Fin n) → (p : List BaseV) → AdjWord (Y.typ x) p →
      Y.G.Walk x (liftEnd Y x p)
  | x,[],_ => .nil
  | x,z::p,h =>
      let hz := (adjWord_cons.mp h).1
      let hs := liftStep_spec Y x z hz
      .cons hs.1 (liftWalk Y (liftStep Y x z) p (by
        rw [hs.2]
        exact (adjWord_cons.mp h).2))

theorem liftWalk_length {n : ℕ} (Y : CoverData n) (x : Fin n) (p : List BaseV)
    (h : AdjWord (Y.typ x) p) : (liftWalk Y x p h).length=p.length := by
  induction p generalizing x with
  | nil => rfl
  | cons z p ih =>
    have hs:=liftStep_spec Y x z (adjWord_cons.mp h).1
    have ht : AdjWord (Y.typ (liftStep Y x z)) p := by
      rw [hs.2]
      exact (adjWord_cons.mp h).2
    change (liftWalk Y (liftStep Y x z) p ht).length+1=p.length+1
    exact congrArg (fun j : ℕ=>j+1) (ih (liftStep Y x z) ht)

theorem liftWalk_support_types {n : ℕ} (Y : CoverData n) (x : Fin n) (p : List BaseV)
    (h : AdjWord (Y.typ x) p) :
    (liftWalk Y x p h).support.map Y.typ=Y.typ x::p := by
  induction p generalizing x with
  | nil => rfl
  | cons z p ih =>
    have hs:=liftStep_spec Y x z (adjWord_cons.mp h).1
    have ht : AdjWord (Y.typ (liftStep Y x z)) p := by
      rw [hs.2]
      exact (adjWord_cons.mp h).2
    change (x :: (liftWalk Y (liftStep Y x z) p ht).support).map Y.typ=Y.typ x::z::p
    have hrec:=ih (liftStep Y x z) ht
    rw [List.map_cons,hrec,hs.2]

theorem liftWalk_noBacktrack {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) {p : List BaseV}
    (h : validPath (arcOf Y hxy) p) :
    NoBacktrack (liftWalk Y x p (validPath_adjWord h)) := by
  let w:=liftWalk Y x p (validPath_adjWord h)
  have htypes:w.support.map Y.typ=Y.typ x::p:=liftWalk_support_types Y x p _
  intro i hi
  change i+2≤w.length at hi
  change w.getVert i ≠ w.getVert (i+2)
  intro he
  have hi0:i≤w.length:=by omega
  have hi2:i+2≤w.length:=hi
  have hm0:(w.support.map Y.typ)[i]?=some (Y.typ (w.getVert i)):=by
    simp only [List.getElem?_map,←SimpleGraph.Walk.getVert_eq_support_getElem? w hi0,Option.map_some]
  have hm2:(w.support.map Y.typ)[i+2]?=some (Y.typ (w.getVert (i+2))):=by
    simp only [List.getElem?_map,←SimpleGraph.Walk.getVert_eq_support_getElem? w hi2,Option.map_some]
  rw [htypes] at hm0 hm2
  have h0:(Y.typ y::Y.typ x::p)[i+1]?=some (Y.typ (w.getVert i)):=by
    simpa using hm0
  have h2:(Y.typ y::Y.typ x::p)[(i+1)+2]?=some (Y.typ (w.getVert (i+2))):=by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hm2
  exact (h.2 (i+1) _ _ h0 h2) (congrArg Y.typ he)

theorem liftWalk_isPath {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) {p : List BaseV}
    (h : validPath (arcOf Y hxy) p) (hb:p.length≤girthBound) :
    (liftWalk Y x p (validPath_adjWord h)).IsPath := by
  have ha : AdjWord (Y.typ x) p := validPath_adjWord h
  have hl := liftWalk_length Y x p ha
  apply short_nonbacktrack_isPath Y
  · exact hl.trans_le hb
  · exact liftWalk_noBacktrack Y hxy h

/-- Distinct valid cavity words of length at most R have distinct lifted
endpoints: any collision yields two different short native paths. -/
theorem liftEnd_injective_short {n : ℕ} (Y : CoverData n) {x y : Fin n}
    (hxy : Y.G.Adj x y) {p q : List BaseV}
    (hp : validPath (arcOf Y hxy) p) (hq : validPath (arcOf Y hxy) q)
    (hpl:p.length≤R) (hql:q.length≤R)
    (he : liftEnd Y x p=liftEnd Y x q) : p=q := by
  let wp:=liftWalk Y x p (validPath_adjWord hp)
  let wq: Y.G.Walk x (liftEnd Y x p):=
    (liftWalk Y x q (validPath_adjWord hq)).copy rfl he.symm
  have hpr:p.length≤girthBound := by unfold R girthBound at *;omega
  have hqr:q.length≤girthBound:=by unfold R girthBound at *;omega
  have hpp:wp.IsPath:=liftWalk_isPath Y hxy hp hpr
  have hqq:wq.IsPath:=by
    simpa [wq] using liftWalk_isPath Y hxy hq hqr
  have hwpLen : wp.length=p.length := liftWalk_length Y x p (validPath_adjWord hp)
  have hwqLen : wq.length=q.length:=by
    change ((liftWalk Y x q (validPath_adjWord hq)).copy rfl he.symm).length=q.length
    rw [SimpleGraph.Walk.length_copy]
    exact liftWalk_length Y x q (validPath_adjWord hq)
  have hh:wp.length+wq.length≤girthBound:=by
    rw [hwpLen,hwqLen]
    unfold R girthBound at *
    omega
  have hw:=short_paths_unique Y hpp hqq hh
  have hsp:wp.support.map Y.typ=Y.typ x::p:=liftWalk_support_types Y x p _
  have hsq:wq.support.map Y.typ=Y.typ x::q:=by
    simpa [wq] using liftWalk_support_types Y x q (validPath_adjWord hq)
  rw [hw,hsq] at hsp
  exact (List.cons.inj hsp).2.symm

#print axioms liftStep_spec
#print axioms liftStep_unique
#print axioms validPath_adjWord
#print axioms liftWalk_length
#print axioms liftWalk_support_types
#print axioms liftWalk_noBacktrack
#print axioms liftWalk_isPath
#print axioms liftEnd_injective_short
end Q810.Counterexample
