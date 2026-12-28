import WildRamseySameColour
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find

namespace WildRamseyThreshold
open Classical WildRamseySameColour WildRamseyOrderedBlocks
noncomputable section

variable {Y X : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq X]

/-- Pigeonhole by native fiber-cardinality inequality. Avoid importing the
    unavailable large DoubleCounting/Pigeonhole closure. -/
theorem fiber_ge {A B : Type*} [DecidableEq B] {s : Finset A} {t : Finset B}
    {f : A→B} {b : ℕ} (hf : ∀ x∈s,f x∈t) (ht : t.Nonempty)
    (hb : t.card*b≤s.card) : ∃ y∈t,b≤(s.filter (fun x=>f x=y)).card := by
  by_contra hn
  push_neg at hn
  have hbpos : 0<b := by
    obtain ⟨y,hy⟩ := ht
    have := hn y hy
    omega
  have hlt (y : B) (hy : y∈t) : (s.filter (fun x=>f x=y)).card≤b-1 := by
    have := hn y hy
    omega
  have hs := Finset.card_le_mul_card_image_of_maps_to hf (b-1) hlt
  have htpos := Finset.card_pos.mpr ht
  have heq : t.card*b=(b-1)*t.card+t.card := by
    have h : b-1+1=b := by omega
    calc
      t.card*b = t.card*(b-1+1) := congrArg (t.card * ·) h.symm
      _ = (b-1)*t.card+t.card := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm t.card (b-1)]
  omega

/-- An elementary finite Ramsey bound: repeated pigeonhole steps.
    Diagonal colours are arbitrary and never treated as graph edges. -/
def pickBound (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => k * pickBound k t + 1

/-- We only need that every edge between equally tagged vertices
    has their shared tag. Keep the stronger endpoint-tag invariant. -/
theorem tagged_set (k : ℕ) (hk : 0<k) (c : X → X → Fin k)
    (hc : ∀ x y, c x y=c y x) (t : ℕ) :
    ∀ U : Finset X, pickBound k t ≤ U.card →
    ∃ B ⊆ U, B.card=t ∧ ∃ d : X→Fin k,
      ∀ x∈B, ∀ y∈B, x≠y → c x y=d x ∨ c x y=d y := by
  classical
  induction t with
  | zero =>
    intro U hU
    refine ⟨∅, Finset.empty_subset _, by simp, fun _ => ⟨0,hk⟩, ?_⟩
    simp
  | succ t ih =>
    intro U hU
    have hU' : k*pickBound k t+1≤U.card := by
      simpa [pickBound] using hU
    have hUpos : 0<U.card := by omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hUpos
    let T := U.erase v
    have hT : k*pickBound k t≤T.card := by
      dsimp [T]
      rw [Finset.card_erase_of_mem hv]
      omega
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0,hk⟩,Finset.mem_univ _⟩
    have hmul : (Finset.univ : Finset (Fin k)).card * pickBound k t ≤ T.card := by
      simpa using hT
    obtain ⟨i,hiu,hi⟩ := fiber_ge
      (s:=T) (t:=Finset.univ) (f:=c v) (fun _ _ => Finset.mem_univ _) hne hmul
    obtain ⟨B,hB,hBc,d,hd⟩ := ih (T.filter fun x=>c v x=i) hi
    have hBT : B ⊆ T := fun x hx => (Finset.mem_filter.mp (hB hx)).1
    have hBv : v∉B := fun h => (Finset.mem_erase.mp (hBT h)).1 rfl
    have hBU : B ⊆ U := fun x hx => (Finset.mem_erase.mp (hBT hx)).2
    refine ⟨insert v B, ?_, ?_, fun x=>if x=v then i else d x, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact hv
      · exact hBU h
    · rw [Finset.card_insert_of_notMem hBv,hBc]
    · intro x hx y hy hxy
      by_cases hxv : x=v
      · subst x
        have hyv : y≠v := Ne.symm hxy
        have hyB : y∈B := (Finset.mem_insert.mp hy).resolve_left hyv
        exact Or.inl (by simpa using (Finset.mem_filter.mp (hB hyB)).2)
      · by_cases hyv : y=v
        · subst y
          have hxB : x∈B := (Finset.mem_insert.mp hx).resolve_left hxv
          exact Or.inr (by simpa using (hc x v).trans (Finset.mem_filter.mp (hB hxB)).2)
        · have hxB : x∈B := (Finset.mem_insert.mp hx).resolve_left hxv
          have hyB : y∈B := (Finset.mem_insert.mp hy).resolve_left hyv
          simpa [hxv,hyv] using hd x hxB y hyB hxy

/-- The finite non-induced Ramsey property for each positive palette. -/
theorem ramsey_at_bound (H : SimpleGraph Y) (k : ℕ) (hk : 0<k) :
    RamseyAt H k (pickBound k (k*Fintype.card Y)) := by
  classical
  let m := Fintype.card Y
  let n := pickBound k (k*m)
  change RamseyAt H k n
  intro c hc
  have hs : pickBound k (k*m) ≤ (Finset.univ : Finset (Fin n)).card := by
    simp [n]
  obtain ⟨B,hB,hBc,d,hd⟩ := tagged_set k hk c hc (k*m) Finset.univ hs
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have hmul : (Finset.univ : Finset (Fin k)).card * m ≤ B.card := by simp [hBc]
  obtain ⟨i,hiu,hi⟩ := fiber_ge
    (s:=B) (t:=Finset.univ) (f:=d) (fun _ _=>Finset.mem_univ _) hne hmul
  obtain ⟨A,hAB,hAc⟩ : ∃ A⊆B.filter (fun x=>d x=i),A.card=m :=
    Finset.exists_subset_card_eq hi
  have heq : Fintype.card Y=Fintype.card {x : Fin n // x∈A} := by
    simp [hAc,m]
  let e := Fintype.equivOfCardEq heq
  let f (x:Y) : Fin n := (e x).val
  have hfi : Function.Injective f := fun x y h=>e.injective (Subtype.ext h)
  refine ⟨i,f,hfi,?_⟩
  intro x y hxy
  have hfx : f x∈B ∧ d (f x)=i := Finset.mem_filter.mp (hAB (e x).property)
  have hfy : f y∈B ∧ d (f y)=i := Finset.mem_filter.mp (hAB (e y).property)
  have hneq : f x≠f y := fun h=>hxy.ne (hfi h)
  exact ⟨hneq,(hd (f x) hfx.1 (f y) hfy.1 hneq).elim
    (fun h=>h.trans hfx.2) (fun h=>h.trans hfy.2)⟩

theorem ramsey_exists (H : SimpleGraph Y) (k : ℕ) (hk : 0<k) :
    ∃ n, RamseyAt H k n := ⟨_,ramsey_at_bound H k hk⟩

theorem pickBound_le_pow (k t : ℕ) : pickBound k t≤(k+1)^t := by
  induction t with
  | zero => simp [pickBound]
  | succ t ih =>
    have hk : 0<k+1 := by omega
    have hp : 1≤(k+1)^t := Nat.one_le_pow t (k+1) hk
    calc
      pickBound k (t+1) = k*pickBound k t+1 := rfl
      _ ≤ k*(k+1)^t+(k+1)^t := Nat.add_le_add (Nat.mul_le_mul_left k ih) hp
      _ = (k+1)^(t+1) := by rw [pow_succ,Nat.mul_comm ((k+1)^t),Nat.add_mul,Nat.one_mul]

theorem ramsey_mono (H : SimpleGraph Y) {k n N : ℕ} (h : n≤N)
    (hr : RamseyAt H k n) : RamseyAt H k N := by
  intro c hc
  let e (x:Fin n) : Fin N := ⟨x.val, Nat.lt_of_lt_of_le x.isLt h⟩
  have hei : Function.Injective e := fun x y hxy=>Fin.ext (congrArg (fun z : Fin N=>z.val) hxy)
  obtain ⟨i,f,hfi,hfa⟩ := hr (fun x y=>c (e x) (e y)) (fun x y=>hc (e x) (e y))
  refine ⟨i,e∘f,hei.comp hfi,?_⟩
  intro x y hxy
  exact ⟨fun h'=> (hfa x y hxy).1 (hei h'), (hfa x y hxy).2⟩

theorem ramsey_isLeast (H : SimpleGraph Y) (k : ℕ) (hk : 0<k) :
    ∃ r, IsLeast {n : ℕ | RamseyAt H k n} r := by
  classical
  let he := ramsey_exists H k hk
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  intro n hn
  exact Nat.find_min' he hn

theorem ramsey_positive (H : SimpleGraph Y) [Nonempty Y] (k r : ℕ) (hk : 0<k)
    (hr : RamseyAt H k r) : 0<r := by
  by_contra hn
  have hz : r=0 := by omega
  subst r
  obtain ⟨i,f,hfi,hfa⟩ := hr (fun _ _=>⟨0,hk⟩) (fun _ _=>rfl)
  let y : Y := Classical.choice inferInstance
  exact Fin.elim0 (f y)

#print axioms fiber_ge
#print axioms tagged_set
#print axioms ramsey_at_bound
#print axioms pickBound_le_pow
#print axioms ramsey_exists
#print axioms ramsey_mono
#print axioms ramsey_isLeast
#print axioms ramsey_positive
end
end WildRamseyThreshold
