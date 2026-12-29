import ProductPaths
namespace AbelianCayleyBound
-- Recursive actual native product of k copies of K2; the zero-dimensional cube is one vertex.
abbrev Cube : Nat→Type
  | 0 => Unit
  | k+1 => Cube k × Bool
instance cubeFintype (k:Nat) : Fintype (Cube k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih => letI := ih; exact inferInstanceAs (Fintype (Cube k × Bool))
instance cubeDecidableEq (k:Nat) : DecidableEq (Cube k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ k ih => letI := ih; exact inferInstanceAs (DecidableEq (Cube k × Bool))

abbrev cubeGraph : (k:Nat)→SimpleGraph (Cube k)
  | 0 => ⊥
  | k+1 => cubeGraph k □ (⊤:SimpleGraph Bool)

theorem cube_card (k:Nat) : Fintype.card (Cube k)=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Fintype.card (Cube k×Bool)=2^(k+1)
    rw [Fintype.card_prod,Fintype.card_bool,ih,pow_succ]

theorem cube_short_walk (k:Nat) : ∀v w:Cube k,∃p:(cubeGraph k).Walk v w,p.length≤k := by
  induction k with
  | zero =>
    intro v w
    have h:v=w:=Subsingleton.elim _ _
    subst w
    exact ⟨SimpleGraph.Walk.nil,by simp⟩
  | succ k ih =>
    rintro ⟨v,b⟩ ⟨w,c⟩
    obtain ⟨p,hp⟩:=ih v w
    let q:=p.boxProdLeft (⊤:SimpleGraph Bool) b
    have hq:q.length=p.length:=SimpleGraph.Walk.length_map _ _
    by_cases h:b=c
    · subst c;exact ⟨q,(hq.le.trans hp).trans (Nat.le_succ _)⟩
    · have H:(cubeGraph (k+1)).Adj (w,b) (w,c):=by
        change (cubeGraph k □ (⊤:SimpleGraph Bool)).Adj (w,b) (w,c)
        rw [SimpleGraph.boxProd_adj_right]
        exact h
      refine ⟨q.concat H,?_⟩
      rw [SimpleGraph.Walk.length_concat,hq]
      omega

theorem bool_degree (b:Bool) (i:Fintype ((⊤:SimpleGraph Bool).neighborSet b)) :
    @SimpleGraph.degree Bool ⊤ b i=1 := by
  letI := i
  have hN:@SimpleGraph.neighborFinset Bool ⊤ b i={(!b)}:=by
    ext c
    rw [SimpleGraph.mem_neighborFinset,Finset.mem_singleton]
    change b≠c↔c= !b
    cases b <;> cases c <;> decide
  unfold SimpleGraph.degree
  rw [hN,Finset.card_singleton]

open Classical in
theorem cube_degree (k:Nat) : ∀x:Cube k,∀i:Fintype ((cubeGraph k).neighborSet x),
    @SimpleGraph.degree (Cube k) (cubeGraph k) x i=k := by
  induction k with
  | zero =>
    intro x i
    exact @SimpleGraph.degree_eq_zero_of_subsingleton (Cube 0) (cubeGraph 0) x i (inferInstanceAs (Subsingleton Unit))
  | succ k ih =>
    rintro ⟨x,b⟩ i
    let il : Fintype ((cubeGraph k).neighborSet x) := inferInstance
    let ir : Fintype ((⊤:SimpleGraph Bool).neighborSet b) := inferInstance
    have H := @SimpleGraph.degree_boxProd (Cube k) Bool (cubeGraph k) ⊤ (x,b) il ir i
    exact H.trans (congrArg₂ (·+·) (ih x il) (bool_degree b ir))
#print axioms cube_card
#print axioms cube_short_walk
#print axioms cube_degree
end AbelianCayleyBound