import Q810Query
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Counting a retained subset with one marked element or an external sentinel. -/
namespace Q810
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

def choiceSet (N : Finset V) (v : V) : Finset (Finset V × V) :=
  Finset.univ.filter (fun p => p.1 ⊆ N ∧ p.2 ∈ insert v p.1)

@[simp] theorem mem_choiceSet (N : Finset V) (v : V) (p : Finset V × V) :
    p ∈ choiceSet N v ↔ p.1 ⊆ N ∧ p.2 ∈ insert v p.1 := by simp [choiceSet]

def sentinelSet (N : Finset V) (v : V) : Finset (Finset V × V) :=
  N.powerset.image (fun R => (R,v))

def markedDomain (N : Finset V) : Finset (Σ _ : V, Finset V) :=
  N.sigma (fun w => (N.erase w).powerset)

def markPoint (p : Σ _ : V, Finset V) : Finset V × V :=
  (insert p.1 p.2,p.1)

def markedSet (N : Finset V) : Finset (Finset V × V) :=
  (markedDomain N).image markPoint

theorem markPoint_injOn (N : Finset V) :
    Set.InjOn markPoint (markedDomain N : Set (Σ _ : V, Finset V)) := by
  intro x hx y hy he
  rcases x with ⟨w,R⟩
  rcases y with ⟨z,S⟩
  have hwz : w = z := congrArg Prod.snd he
  subst z
  have hR : R ⊆ N.erase w := Finset.mem_powerset.mp (Finset.mem_sigma.mp hx).2
  have hS : S ⊆ N.erase w := Finset.mem_powerset.mp (Finset.mem_sigma.mp hy).2
  have hRw : w ∉ R := fun h => (Finset.mem_erase.mp (hR h)).1 rfl
  have hSw : w ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
  have he' : R = S := (Finset.insert_right_inj hRw hSw).mp (congrArg Prod.fst he)
  subst S
  rfl

theorem choiceSet_union (N : Finset V) (v : V) :
    choiceSet N v = sentinelSet N v ∪ markedSet N := by
  ext p
  rcases p with ⟨R,w⟩
  constructor
  · intro hp
    obtain ⟨hRN,hw⟩ := (mem_choiceSet N v (R,w)).mp hp
    rcases Finset.mem_insert.mp hw with he | hw
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr
        ⟨R,Finset.mem_powerset.mpr hRN,Prod.ext rfl he.symm⟩
    · apply Finset.mem_union.mpr
      right
      have hS : R.erase w ⊆ N.erase w := by
        intro x hx
        obtain ⟨hn,hxR⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨hn,hRN hxR⟩
      exact Finset.mem_image.mpr
        ⟨⟨w,R.erase w⟩,Finset.mem_sigma.mpr
          ⟨hRN hw,Finset.mem_powerset.mpr hS⟩,Prod.ext (Finset.insert_erase hw) rfl⟩
  · intro hp
    rcases Finset.mem_union.mp hp with hs | hm
    · obtain ⟨S,hSN,he⟩ := Finset.mem_image.mp hs
      have hSR : S = R := congrArg Prod.fst he
      have hvw : v = w := congrArg Prod.snd he
      subst R
      subst w
      exact (mem_choiceSet N v (S,v)).mpr
        ⟨Finset.mem_powerset.mp hSN,Finset.mem_insert_self _ _⟩
    · obtain ⟨⟨z,S⟩,hst,he⟩ := Finset.mem_image.mp hm
      have hz : z ∈ N := (Finset.mem_sigma.mp hst).1
      have hS : S ⊆ N.erase z := Finset.mem_powerset.mp (Finset.mem_sigma.mp hst).2
      have hR : insert z S = R := congrArg Prod.fst he
      have hw : z = w := congrArg Prod.snd he
      subst R
      subst w
      refine (mem_choiceSet N v _).mpr ⟨?_,Finset.mem_insert.mpr
        (Or.inr (Finset.mem_insert_self _ _))⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with ee | hxS
      · exact ee.symm ▸ hz
      · exact (Finset.mem_erase.mp (hS hxS)).2

theorem sentinel_marked_disjoint (N : Finset V) (v : V) (hv : v ∉ N) :
    Disjoint (sentinelSet N v) (markedSet N) := by
  apply Finset.disjoint_left.mpr
  intro p hs hm
  obtain ⟨R,_,he⟩ := Finset.mem_image.mp hs
  obtain ⟨⟨w,S⟩,h,he'⟩ := Finset.mem_image.mp hm
  have hev : v = w := (congrArg Prod.snd he).trans (congrArg Prod.snd he').symm
  exact hv (hev.symm ▸ (Finset.mem_sigma.mp h).1)

theorem sentinel_card (N : Finset V) (v : V) :
    (sentinelSet N v).card = 2 ^ N.card := by
  unfold sentinelSet
  calc
    _ = N.powerset.card := Finset.card_image_of_injective _
      (fun _ _ h => congrArg Prod.fst h)
    _ = _ := Finset.card_powerset N

theorem marked_card (N : Finset V) :
    (markedSet N).card = N.card * 2 ^ (N.card-1) := by
  unfold markedSet
  rw [Finset.card_image_of_injOn (markPoint_injOn N)]
  unfold markedDomain
  rw [Finset.card_sigma]
  calc
    _ = ∑ w ∈ N, (2 ^ (N.card-1) : Nat) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.card_powerset,Finset.card_erase_of_mem hw]
    _ = _ := by simp

def choiceCount (k : Nat) : Nat := 2^k + k*2^(k-1)

theorem choiceSet_card (N : Finset V) (v : V) (hv : v ∉ N) :
    (choiceSet N v).card = choiceCount N.card := by
  rw [choiceSet_union,Finset.card_union_of_disjoint (sentinel_marked_disjoint N v hv),
    sentinel_card,marked_card] <;> rfl

/-- The external-sentinel guard is necessary: choosing the sentinel inside a singleton is not a new choice. -/
theorem choiceSet_singleton_inside (v : V) :
    (choiceSet ({v} : Finset V) v).card = 2 := by
  have hs : markedSet ({v} : Finset V) ⊆ sentinelSet ({v} : Finset V) v := by
    intro p hp
    obtain ⟨⟨w,S⟩,hm,he⟩ := Finset.mem_image.mp hp
    have hw : w = v := Finset.mem_singleton.mp (Finset.mem_sigma.mp hm).1
    subst w
    have hS : S ⊆ ({v} : Finset V).erase v := Finset.mem_powerset.mp (Finset.mem_sigma.mp hm).2
    have hS0 : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hm := hS hx
      simpa using hm
    subst S
    exact Finset.mem_image.mpr ⟨{v},Finset.mem_powerset.mpr (by simp),
      by simpa [markPoint] using he⟩
  have he : sentinelSet ({v} : Finset V) v ∪ markedSet ({v} : Finset V) =
      sentinelSet ({v} : Finset V) v := by
    ext p
    exact ⟨fun h => (Finset.mem_union.mp h).elim id (fun h => hs h),
      fun h => Finset.mem_union.mpr (Or.inl h)⟩
  rw [choiceSet_union,he,sentinel_card,Finset.card_singleton] <;> rfl

end Q810
