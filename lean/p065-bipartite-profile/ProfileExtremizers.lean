import ProfileStrictGraph

open scoped BigOperators
open SimpleGraph
namespace SparsePartition

def threeShores (m : ℕ) : List ℕ :=
  (List.range (3*m+1)).filter (fun a => minimumValue 3 m a == some (threeClosed m))

def evenShores (u : ℕ) : List ℕ :=
  if u<3 then [u,3*u,5*u] else [3*u]
def oddShores (u : ℕ) : List ℕ :=
  if u=0 then [0,1,2,3]
  else if u=1 then [1,2,4,5,7,8]
  else if u≤10 then [u+1,5*u+2]
  else [3*u+1,3*u+2]

lemma threeShores_iff {m a : ℕ} :
    a∈threeShores m ↔ a≤3*m ∧ minimumValue 3 m a=some (threeClosed m) := by
  simp [threeShores,Nat.lt_succ_iff]

lemma threeClosed_even (u : ℕ) : threeClosed (2*u)=(u:ℤ)^4 := by
  have hd : (2*u)/2=u := by omega
  have hm : (2*u)%2=0 := by omega
  simp [threeClosed,hd,hm]
lemma threeClosed_odd (u : ℕ) : threeClosed (2*u+1)=
    (if u≤10 then f (2*u+1) u else oddTarget u) := by
  have hd : (2*u+1)/2=u := by omega
  have hm : (2*u+1)%2=1 := by omega
  simp [threeClosed,hd,hm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
lemma small_even_shores {u : ℕ} (hu:0<u) (h:u<3) :
    threeShores (2*u)=evenShores u := by
  have hh : u=1∨u=2 := by omega
  rcases hh with rfl|rfl <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
lemma small_odd_shores {u : ℕ} (hu:u≤10) :
    threeShores (2*u+1)=oddShores u := by
  have hh : u=0∨u=1∨u=2∨u=3∨u=4∨u=5∨u=6∨u=7∨u=8∨u=9∨u=10 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem all_even_shores {u a : ℕ} (hu:u>0) :
    a∈threeShores (2*u) ↔ a∈evenShores u := by
  by_cases hsmall : u<3
  · rw [small_even_shores hu hsmall]
  · rw [evenShores,if_neg hsmall,List.mem_singleton,threeShores_iff,threeClosed_even]
    constructor
    · rintro ⟨ha,hc⟩
      exact (even_three_shore_iff (by omega) ha).mp hc
    · intro ha
      subst a
      exact ⟨by omega,midpoint_three_even hu⟩

theorem all_odd_shores {u a : ℕ} :
    a∈threeShores (2*u+1) ↔ a∈oddShores u := by
  by_cases hsmall : u≤10
  · rw [small_odd_shores hsmall]
  · have hu : 11≤u := by omega
    rw [oddShores,if_neg (by omega : u≠0),if_neg (by omega : u≠1),if_neg hsmall,threeShores_iff,threeClosed_odd,if_neg hsmall]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨ha,hc⟩
      exact (odd_three_shore_iff hu ha).mp hc
    · intro ha
      have hcap : a≤3*(2*u+1) := by rcases ha with h|h <;> omega
      exact ⟨hcap,(odd_three_shore_iff hu hcap).mpr ha⟩

lemma threeClosed_positive {m : ℕ} (hm:2≤m) : 0<threeClosed m := by
  let u:=m/2
  have hu : 0<u := by dsimp [u]; omega
  have hrem:=Nat.mod_lt m (by decide : 2>0)
  by_cases he : m%2=0
  · have heq : m=2*u := by
      have hh:=Nat.mod_add_div m 2
      dsimp [u]; omega
    rw [heq,threeClosed_even]
    positivity
  · have heq : m=2*u+1 := by
      have hh:=Nat.mod_add_div m 2
      dsimp [u]; omega
    rw [heq,threeClosed_odd]
    by_cases hsmall : u≤10
    · rw [if_pos hsmall]
      unfold f q
      have hp : 0<(2*(u:ℤ)+1)-u := by omega
      positivity
    · rw [if_neg hsmall]
      have hh : oddTarget u=(u:ℤ)^4+2*(u:ℤ)^3+((u:ℤ)-2)^2 := by unfold oddTarget f q; ring
      rw [hh]
      positivity

/-- For every m>=2, all maximizing bipartite graphs are complete, and
    their shores are exactly the listed sizes. This statement uses
    actual native induced unordered edge cardinalities. -/
theorem tripartition_extremizer_iff {m a : ℕ} (hm:2≤m) (ha:a≤3*m)
    {G : SimpleGraph (Fin a ⊕ Fin (3*m-a))}
    (hle : G≤completeBipartiteGraph (Fin a) (Fin (3*m-a))) :
    (∀ p : Fin a ⊕ Fin (3*m-a)→Fin 3, balanced m p→threeClosed m≤graphCost G p) ↔
      G=completeBipartiteGraph (Fin a) (Fin (3*m-a)) ∧ a∈threeShores m := by
  constructor
  · intro h
    obtain ⟨hG,hval⟩ := extremizer_complete (by decide) (by omega) ha hle
      (three_closed_value (by omega)) (threeClosed_positive hm) h
    exact ⟨hG,threeShores_iff.mpr ⟨ha,hval⟩⟩
  · rintro ⟨hG,hs⟩
    obtain ⟨_,hc⟩ := threeShores_iff.mp hs
    obtain ⟨d,hd,_,hall⟩ := native_minimum (k:=3) (by decide) (by omega) ha
    have heq : d=threeClosed m := Option.some.inj (hd.symm.trans hc)
    rw [hG,←heq]
    exact hall

/-- The exact closed maximum, expressed directly by native graphs. -/
theorem tripartition_closed_maximum {m : ℕ} (hm:m>0) :
      (∀ a≤3*m, ∀ G : SimpleGraph (Fin a ⊕ Fin (3*m-a)),
        G≤completeBipartiteGraph (Fin a) (Fin (3*m-a)) →
        ∃ p : Fin a ⊕ Fin (3*m-a)→Fin 3, balanced m p ∧ graphCost G p≤threeClosed m) ∧
      (∃ a≤3*m,
        (∃ p : Fin a ⊕ Fin (3*m-a)→Fin 3, balanced m p ∧
          graphCost (completeBipartiteGraph (Fin a) (Fin (3*m-a))) p=threeClosed m) ∧
        ∀ p : Fin a ⊕ Fin (3*m-a)→Fin 3, balanced m p →
          threeClosed m≤graphCost (completeBipartiteGraph (Fin a) (Fin (3*m-a))) p) := by
  obtain ⟨c,hc,hupper,hlower⟩ := original_bipartite_maximum (k:=3) (m:=m) (by decide) hm
  have heq : c=threeClosed m := Option.some.inj (hc.symm.trans (three_closed_value hm))
  simpa [heq] using And.intro hupper hlower

end SparsePartition
