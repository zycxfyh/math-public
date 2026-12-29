import SmallFactorTerminal
open Finset
namespace AbelianCayleyBound
variable {W T:Type*}

def relQuiver (R:W→W→Prop) : Quiver W where
  Hom x y:=PLift (R x y)
abbrev RelPath (R:W→W→Prop) (x y:W):= @Quiver.Path W (relQuiver R) x y
abbrev relLength (R:W→W→Prop) {x y:W} (p:RelPath R x y) : Nat :=
  @Quiver.Path.length W (relQuiver R) x y p

-- Small finite witness verification via native finite sets. The soundness bridge produces
-- an actual native Quiver.Path, not a Boolean claim about reachability.
def witnessReach [Fintype W] [DecidableEq W] (R:W→W→Prop) [DecidableRel R] (x:W) : Nat→Finset W
  | 0 => {x}
  | n+1 => let S:=witnessReach R x n
    S∪univ.filter (fun z=>∃y∈S,R y z)

theorem witness_reach_sound [Fintype W] [DecidableEq W] (R:W→W→Prop) [DecidableRel R]
    (x z:W) (n:Nat) (h:z∈witnessReach R x n) :
    ∃p:RelPath R x z,relLength R p≤n := by
  letI:=relQuiver R
  induction n generalizing z with
  | zero =>
    have E:z=x:=mem_singleton.mp h
    subst z
    exact ⟨Quiver.Path.nil,by simp [relLength]⟩
  | succ n ih =>
    rw [witnessReach] at h
    rcases mem_union.mp h with h|h
    · obtain ⟨p,hp⟩:=ih z h
      exact ⟨p,hp.trans (Nat.le_succ _)⟩
    · obtain ⟨y,hy,hr⟩:=(mem_filter.mp h).2
      obtain ⟨p,hp⟩:=ih y hy
      refine ⟨p.cons ⟨hr⟩,?_⟩
      change relLength R p+1≤n+1
      omega

def tinyId {m:Nat} (x:Fin 3×Fin m) : Nat := 3*x.2.val+x.1.val
abbrev prismArrow (x y:Fin 3×Fin 2) : Prop :=
  (tinyId x,tinyId y)∈([(0,3),(1,0),(1,2),(2,0),(3,4),(4,5),(4,1),(5,3),(5,2)]:List (Nat×Nat))
abbrev stripArrow (x y:Fin 3×Fin 3) : Prop :=
  (tinyId x,tinyId y)∈([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(6,7),(7,8),(8,6),
    (0,3),(4,1),(5,2),(3,6),(7,4),(8,5)]:List (Nat×Nat))

theorem prism_orientation : IsOrientation ((⊤:SimpleGraph (Fin 3)) □ (⊤:SimpleGraph (Fin 2))) prismArrow := by
  unfold IsOrientation
  simp only [SimpleGraph.boxProd_adj,SimpleGraph.top_adj,SimpleGraph.pathGraph_adj]
  decide
theorem strip_orientation : IsOrientation ((⊤:SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3) stripArrow := by
  unfold IsOrientation
  simp only [SimpleGraph.boxProd_adj,SimpleGraph.top_adj,SimpleGraph.pathGraph_adj]
  decide

theorem prism_reach : ∀x z:Fin 3×Fin 2,z∈witnessReach prismArrow x 4 := by decide
theorem strip_reach : ∀x z:Fin 3×Fin 3,z∈witnessReach stripArrow x 6 := by decide

theorem prism_paths (x y:Fin 3×Fin 2) : ∃p:RelPath prismArrow x y,relLength prismArrow p≤4 :=
  witness_reach_sound prismArrow x y 4 (prism_reach x y)
theorem strip_paths (x y:Fin 3×Fin 3) : ∃p:RelPath stripArrow x y,relLength stripArrow p≤6 :=
  witness_reach_sound stripArrow x y 6 (strip_reach x y)

-- Transport an exact native path through an equivalence without re-solving reachability.
theorem pull_rel_path (e:W≃T) (R:T→T→Prop) {a b:T} (p:RelPath R a b) :
    ∃q:RelPath (fun x y=>R (e x) (e y)) (e.symm a) (e.symm b),
      relLength (fun x y=>R (e x) (e y)) q=relLength R p := by
  letI:=relQuiver R
  letI:=relQuiver (fun x y=>R (e x) (e y))
  induction p with
  | nil => exact ⟨Quiver.Path.nil,rfl⟩
  | cons p arc ih =>
    obtain ⟨q,hq⟩:=ih
    refine ⟨q.cons ⟨by simpa using arc.down⟩,?_⟩
    exact congrArg (fun n:Nat=>n+1) hq

def relCast (R:W→W→Prop) {a b c d:W} (p:RelPath R a b) (ha:a=c) (hb:b=d) : RelPath R c d :=
  ha ▸ hb ▸ p

theorem rel_cast_length (R:W→W→Prop) {a b c d:W}
    (p:RelPath R a b) (ha:a=c) (hb:b=d) :
    relLength R (relCast R p ha hb)=relLength R p := by
  subst c;subst d;rfl

theorem transport_paths (e:W≃T) (R:T→T→Prop) (L:Nat)
    (h:∀a b:T,∃p:RelPath R a b,relLength R p≤L) (x y:W):
    ∃p:RelPath (fun a b=>R (e a) (e b)) x y,relLength (fun a b=>R (e a) (e b)) p≤L := by
  obtain ⟨p,hp⟩:=h (e x) (e y)
  obtain ⟨q,hq⟩:=pull_rel_path e R p
  letI:=relQuiver (fun a b=>R (e a) (e b))
  let q' := relCast (fun a b=>R (e a) (e b)) q (e.symm_apply_apply x) (e.symm_apply_apply y)
  refine ⟨q',?_⟩
  have E:=rel_cast_length (fun a b=>R (e a) (e b)) q (e.symm_apply_apply x) (e.symm_apply_apply y)
  exact E.le.trans (hq.le.trans hp)

theorem transport_orientation (e:W≃T) (X:SimpleGraph W) (Y:SimpleGraph T)
    (he:∀x y,X.Adj x y↔Y.Adj (e x) (e y))
    (R:T→T→Prop) (hR:IsOrientation Y R) :
    IsOrientation X (fun x y=>R (e x) (e y)) := by
  intro x y
  exact ⟨(he x y).trans (hR _ _).1,(hR _ _).2⟩

#print axioms witness_reach_sound
#print axioms prism_orientation
#print axioms strip_orientation
#print axioms prism_reach
#print axioms strip_reach
#print axioms prism_paths
#print axioms strip_paths
#print axioms pull_rel_path
#print axioms transport_paths
#print axioms transport_orientation
end AbelianCayleyBound