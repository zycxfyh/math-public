import MatchCore
namespace MatchingCount
theorem pair_count_transport {m : Nat} (p : Order m) (k : Key m)
    (s : Key m → Key m) (hi : Function.Injective s) (hp : PairPreserving s) :
    pairCount (p ∘ s) k = pairCount p k := by
  classical
  let f := fun i : Fin m => pairOf (s (left i))
  have hfi : Function.Injective f := pair_perm_inj hi hp
  let e := Equiv.ofBijective f ⟨hfi,Finite.surjective_of_injective hfi⟩
  have heq (i : Fin m) :
      ((p ∘ s) (left i) ≤ k ∧ (p ∘ s) (right i) ≤ k) ↔
      p (left (e i)) ≤ k ∧ p (right (e i)) ≤ k := by
    obtain h|h := pair_images hi hp i
    · change p (s (left i)) ≤ k ∧ p (s (right i)) ≤ k ↔
        p (left (f i)) ≤ k ∧ p (right (f i)) ≤ k
      rw [h.1,h.2]
    · change p (s (left i)) ≤ k ∧ p (s (right i)) ≤ k ↔
        p (left (f i)) ≤ k ∧ p (right (f i)) ≤ k
      rw [h.1,h.2]
      tauto
  let A := Finset.univ.filter fun i : Fin m => (p ∘ s) (left i) ≤ k ∧ (p ∘ s) (right i) ≤ k
  let B := Finset.univ.filter fun i : Fin m => p (left i) ≤ k ∧ p (right i) ≤ k
  have hm : A.map e.toEmbedding = B := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,hij⟩ := Finset.mem_map.mp hj
      change e i = j at hij
      have hgood := (heq i).mp (Finset.mem_filter.mp hi).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simpa [hij] using hgood⟩
    · intro hj
      obtain ⟨i,rfl⟩ := e.surjective j
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(heq i).mpr (Finset.mem_filter.mp hj).2⟩,rfl⟩
  have hc := congrArg Finset.card hm
  simpa [pairCount,A,B] using hc

theorem legal_transport {m : Nat} {k : Key m} {ann : Option Nat} {p : Order m}
    {s : Key m → Key m} (hi : Function.Injective s)
    (hp : ann = none ∨ PairPreserving s) (h : Legal k ann p) :
    Legal k ann (p ∘ s) := by
  refine ⟨h.1.comp hi,?_⟩
  cases ann with
  | none => trivial
  | some r =>
    obtain hbad|hpair := hp
    · contradiction
    exact (pair_count_transport p k s hi hpair).trans h.2

theorem lower_transport {m : Nat} {k : Key m} {ann : Option Nat}
    {cs child : State m} {d : Nat} (s : Key m → Key m) (hi : Function.Injective s)
    (hp : ann = none ∨ PairPreserving s)
    (hm : ∀ c ∈ cs, (s c.1,s c.2) ∈ child)
    (h : Lower k ann child d) : Lower k ann cs d := by
  intro t ht hc
  apply h (rename s t) (by simpa [height_rename] using ht)
  intro q hq hchild
  have hlegal := legal_transport hi hp hq
  have hcs : Respects (q ∘ s) cs := by
    intro c hc
    exact hchild (s c.1,s c.2) (hm c hc)
  have he := hc (q ∘ s) hlegal hcs
  simpa [eval_rename,Function.comp_def] using he

end MatchingCount


