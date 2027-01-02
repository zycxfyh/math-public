import Q810CounterexampleCoreGraphs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Q810.Counterexample
open SimpleGraph Finset
open scoped BigOperators

noncomputable def portSet {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    (i : Fin 4) : Finset (Label n) := by
  classical
  exact Finset.univ.filter (fun x => sameComp (attachments Y) S x (rootLabel Y i))

@[simp] theorem mem_portSet {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    (i : Fin 4) (x : Label n) :
    x∈portSet Y S i ↔ sameComp (attachments Y) S x (rootLabel Y i) := by
  classical
  simp [portSet]

theorem portSet_block {n : ℕ} (Y : CoverData n) (S : Finset (Label n))
    {i : Fin 4} {x : Label n} (h : x∈portSet Y S i) : blockOf x=i := by
  have hh := attachments_sameComp_block Y ((mem_portSet Y S i x).mp h)
  simpa using hh

noncomputable def coreBadPairs (Q L : SimpleGraph (Fin 4)) (T : Finset (Fin 4)) :
    Finset (Fin 4 × Fin 4) := by
  classical
  exact Finset.univ.filter (fun p=>p.1<p.2 ∧ ¬(sameComp Q T p.1 p.2 ↔ sameComp L T p.1 p.2))

@[simp] theorem mem_coreBadPairs (Q L : SimpleGraph (Fin 4)) (T : Finset (Fin 4))
    (p : Fin 4 × Fin 4) :
    p∈coreBadPairs Q L T ↔ p.1<p.2 ∧ ¬(sameComp Q T p.1 p.2 ↔ sameComp L T p.1 p.2) := by
  classical
  simp [coreBadPairs]

noncomputable def crossBadPairs {n : ℕ} (Y : CoverData n)
    (Q L : SimpleGraph (Fin 4)) (S : Finset (Label n)) : Finset (Label n × Label n) := by
  classical
  exact Finset.univ.filter (fun p=>blockOf p.1<blockOf p.2 ∧
    ¬(sameComp (liftedCore Y Q) S p.1 p.2 ↔ sameComp (liftedCore Y L) S p.1 p.2))

@[simp] theorem mem_crossBadPairs {n : ℕ} (Y : CoverData n)
    (Q L : SimpleGraph (Fin 4)) (S : Finset (Label n)) (p : Label n × Label n) :
    p∈crossBadPairs Y Q L S ↔ blockOf p.1<blockOf p.2 ∧
      ¬(sameComp (liftedCore Y Q) S p.1 p.2 ↔ sameComp (liftedCore Y L) S p.1 p.2) := by
  classical
  simp [crossBadPairs]

theorem diff_cross_iff {n : ℕ} (Y : CoverData n) (Q L : SimpleGraph (Fin 4))
    (S : Finset (Label n)) {x y : Label n} (hne : blockOf x≠blockOf y) :
    ¬(sameComp (liftedCore Y Q) S x y ↔ sameComp (liftedCore Y L) S x y) ↔
      x∈portSet Y S (blockOf x) ∧ y∈portSet Y S (blockOf y) ∧
      ¬(sameComp Q (coreKeep Y S) (blockOf x) (blockOf y) ↔
        sameComp L (coreKeep Y S) (blockOf x) (blockOf y)) := by
  classical
  rw [lifted_cross_block Y Q S hne,lifted_cross_block Y L S hne]
  simp only [portReach,mem_portSet]
  tauto

theorem crossBadPairs_card {n : ℕ} (Y : CoverData n)
    (Q L : SimpleGraph (Fin 4)) (S : Finset (Label n)) :
    (crossBadPairs Y Q L S).card =
      ∑ p ∈ coreBadPairs Q L (coreKeep Y S),
        (portSet Y S p.1).card * (portSet Y S p.2).card := by
  classical
  let A := coreBadPairs Q L (coreKeep Y S)
  let B := fun p : Fin 4 × Fin 4 => (portSet Y S p.1) ×ˢ (portSet Y S p.2)
  calc
    _ = (A.sigma B).card := by
      refine Finset.card_bij' (fun p _=>⟨(blockOf p.1,blockOf p.2),p⟩)
        (fun q _=>q.2) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hlt,hd⟩ := (mem_crossBadPairs Y Q L S p).mp hp
        obtain ⟨hx,hy,hc⟩ := (diff_cross_iff Y Q L S hlt.ne).mp hd
        exact Finset.mem_sigma.mpr ⟨(mem_coreBadPairs Q L _ _).mpr ⟨hlt,hc⟩,
          Finset.mem_product.mpr ⟨hx,hy⟩⟩
      · intro q hq
        obtain ⟨hqa,hqb⟩ := Finset.mem_sigma.mp hq
        obtain ⟨hlt,hd⟩ := (mem_coreBadPairs Q L _ _).mp hqa
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hqb
        have hix := portSet_block Y S hx
        have hiy := portSet_block Y S hy
        have hlt' : blockOf q.2.1 < blockOf q.2.2 := by simpa [hix,hiy] using hlt
        refine (mem_crossBadPairs Y Q L S _).mpr ⟨hlt',?_⟩
        apply (diff_cross_iff Y Q L S hlt'.ne).mpr
        simpa [hix,hiy] using And.intro hx (And.intro hy hd)
      · intro p hp
        rfl
      · intro q hq
        obtain ⟨_,hqb⟩ := Finset.mem_sigma.mp hq
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hqb
        cases q with
        | mk a b =>
          have h : (blockOf b.1,blockOf b.2)=a :=
            Prod.ext (portSet_block Y S hx) (portSet_block Y S hy)
          cases h
          rfl
    _ = _ := by simp [B,A,Finset.card_sigma,Finset.card_product]

theorem query_sameComp_core {V : Type*} [LinearOrder V] (K : SimpleGraph V)
    (q : Q810.Query V) : Q810.connected K q ↔ sameComp K q.kept q.left q.right := by
  constructor
  · intro h
    exact ⟨q.left_mem,q.right_mem,h⟩
  · rintro ⟨_,_,h⟩
    exact h

theorem mismatch_distinct_blocks {n : ℕ} (Y : CoverData n)
    (Q L : SimpleGraph (Fin 4)) {S : Finset (Label n)} {x y : Label n}
    (h : ¬(sameComp (liftedCore Y Q) S x y ↔ sameComp (liftedCore Y L) S x y)) :
    blockOf x≠blockOf y := by
  intro he
  apply h
  rw [lifted_same_block Y Q S he,lifted_same_block Y L S he]

theorem sameComp_flip {V : Type*} (Q : SimpleGraph V) (S : Finset V) (x y : V) :
    sameComp Q S x y ↔ sameComp Q S y x := ⟨attachRel_symm,attachRel_symm⟩

theorem mismatch_retained {V : Type*} (Q L : SimpleGraph V) (S : Finset V) (x y : V)
    (h : ¬(sameComp Q S x y ↔ sameComp L S x y)) : x∈S ∧ y∈S := by
  classical
  by_cases hq : sameComp Q S x y
  · exact ⟨hq.1,hq.2.1⟩
  · have hl : sameComp L S x y := by tauto
    exact ⟨hl.1,hl.2.1⟩

noncomputable def coreQueryMap {n : ℕ}
    (q : Q810.Query (Label n)) : Finset (Label n) × (Label n × Label n) :=
  (q.kept,if blockOf q.left<blockOf q.right then (q.left,q.right) else (q.right,q.left))

noncomputable def crossQuery {n : ℕ} (S : Finset (Label n)) (p : Label n × Label n)
    (hne : p.1≠p.2) (hx : p.1∈S) (hy : p.2∈S) : Q810.Query (Label n) :=
  if h : p.1<p.2 then ⟨(p.1,p.2,S),h,hx,hy⟩
  else ⟨(p.2,p.1,S),lt_of_le_of_ne (le_of_not_gt h) hne.symm,hy,hx⟩

theorem distance_crossBadPairs {n : ℕ} (Y : CoverData n)
    (Q L : SimpleGraph (Fin 4)) :
    Q810.distance (liftedCore Y Q) (liftedCore Y L) =
      ∑ S ∈ (Finset.univ : Finset (Label n)).powerset, (crossBadPairs Y Q L S).card := by
  classical
  let A := Q810.mismatches (liftedCore Y Q) (liftedCore Y L)
  let T := (Finset.univ : Finset (Label n)).powerset
  let B := fun S=>crossBadPairs Y Q L S
  have hb (q : Q810.Query (Label n)) (hq : q∈A) :
      ¬(sameComp (liftedCore Y Q) q.kept q.left q.right ↔
        sameComp (liftedCore Y L) q.kept q.left q.right) := by
    have h := (Q810.mem_mismatches _ _ q).mp hq
    simpa only [query_sameComp_core] using h
  have hmem (p : Sigma (fun _ : Finset (Label n) => Label n × Label n))
      (hp : p∈T.sigma B) :
      blockOf p.2.1<blockOf p.2.2 ∧
        ¬(sameComp (liftedCore Y Q) p.1 p.2.1 p.2.2 ↔
          sameComp (liftedCore Y L) p.1 p.2.1 p.2.2) :=
    (mem_crossBadPairs Y Q L _ _).mp (Finset.mem_sigma.mp hp).2
  let f (q : Q810.Query (Label n)) : Sigma (fun _ : Finset (Label n) => Label n × Label n) :=
    ⟨q.kept,if blockOf q.left<blockOf q.right then (q.left,q.right) else (q.right,q.left)⟩
  let g (p : Sigma (fun _ : Finset (Label n) => Label n × Label n)) (hp : p∈T.sigma B) :=
    crossQuery p.1 p.2 (fun he=> (hmem p hp).1.ne (congrArg blockOf he))
      (mismatch_retained _ _ _ _ _ (hmem p hp).2).1
      (mismatch_retained _ _ _ _ _ (hmem p hp).2).2
  unfold Q810.distance
  change A.card = _
  calc
    _ = (T.sigma B).card := by
      refine Finset.card_bij' (fun q _=>f q) g ?_ ?_ ?_ ?_
      · intro q hq
        have hd := hb q hq
        have hne := mismatch_distinct_blocks Y Q L hd
        by_cases hlt : blockOf q.left < blockOf q.right
        · refine Finset.mem_sigma.mpr ⟨by simp [T],?_⟩
          change (if blockOf q.left<blockOf q.right then (q.left,q.right) else (q.right,q.left)) ∈
            crossBadPairs Y Q L q.kept
          rw [if_pos hlt]
          exact (mem_crossBadPairs Y Q L q.kept (q.left,q.right)).mpr ⟨hlt,hd⟩
        · have hgt : blockOf q.right < blockOf q.left := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
          have hd' : ¬(sameComp (liftedCore Y Q) q.kept q.right q.left ↔
              sameComp (liftedCore Y L) q.kept q.right q.left) := by
            rwa [←sameComp_flip _ _ q.left q.right,←sameComp_flip _ _ q.left q.right]
          refine Finset.mem_sigma.mpr ⟨by simp [T],?_⟩
          change (if blockOf q.left<blockOf q.right then (q.left,q.right) else (q.right,q.left)) ∈
            crossBadPairs Y Q L q.kept
          rw [if_neg hlt]
          exact (mem_crossBadPairs Y Q L q.kept (q.right,q.left)).mpr ⟨hgt,hd'⟩
      · intro p hp
        have hd := (hmem p hp).2
        have hlt := (hmem p hp).1
        apply (Q810.mem_mismatches _ _ _).mpr
        rw [query_sameComp_core,query_sameComp_core]
        by_cases h : p.2.1<p.2.2
        · simpa [g,crossQuery,h,Q810.Query.kept,Q810.Query.left,Q810.Query.right] using hd
        · simp only [g,crossQuery,h, dite_false,Q810.Query.kept,Q810.Query.left,Q810.Query.right]
          rwa [←sameComp_flip _ _ p.2.1 p.2.2,←sameComp_flip _ _ p.2.1 p.2.2]
      · intro q hq
        apply Subtype.ext
        have ho := q.ordered
        have hn := not_lt_of_gt ho
        by_cases h : blockOf q.left<blockOf q.right
        · simp only [g,f,if_pos h,crossQuery,Prod.fst,Prod.snd,dif_pos ho] <;> rfl
        · simp only [g,f,if_neg h,crossQuery,Prod.fst,Prod.snd,dif_neg hn] <;> rfl
      · intro p hp
        have hlt := (hmem p hp).1
        have hn := not_lt_of_gt hlt
        cases p with
        | mk S p =>
          cases p with
          | mk x y =>
            by_cases h : x<y <;>
              simp [f,g,crossQuery,h,hlt,hn,Q810.Query.kept,Q810.Query.left,Q810.Query.right]
    _ = _ := by simp [T,B,Finset.card_sigma]

theorem distance_core_weighted {n : ℕ} (Y : CoverData n)
    (Q L : SimpleGraph (Fin 4)) :
    Q810.distance (liftedCore Y Q) (liftedCore Y L) =
      ∑ S ∈ (Finset.univ : Finset (Label n)).powerset,
        ∑ p ∈ coreBadPairs Q L (coreKeep Y S),
          (portSet Y S p.1).card * (portSet Y S p.2).card := by
  rw [distance_crossBadPairs]
  simp_rw [crossBadPairs_card]

#print axioms crossBadPairs_card
#print axioms distance_crossBadPairs
#print axioms distance_core_weighted
end Q810.Counterexample
