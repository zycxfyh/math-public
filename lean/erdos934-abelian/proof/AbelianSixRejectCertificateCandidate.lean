/-
Erdos #934, arity-independent finite rejection certificate checker.
UNCOMPILED candidate; no proof-kernel qualification yet.
Only mathematical finite sums, typed witness rows and native Finsets.
Supports the exact old p=2 and p=3 critical catalogs.
-/
import AbelianSixGeneratorPartitionCandidate

namespace Erdos934.AbelianSix

section PointSemantics
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {p : ℕ}

def SignedK (g : Fin p → G) : Set G := {s | ∃ i, s=g i ∨ s=-(g i)}
def signedFinK (g : Fin p → G) : Finset G :=
  Finset.univ.biUnion (fun i => {g i, -(g i)})

theorem signedFinK_coe (g : Fin p → G) :
    (signedFinK g : Set G) = SignedK g := by
  ext x
  simp [signedFinK,SignedK,eq_comm]

def PointK (g : Fin p → G) (i j : Fin p) (x : G) : Prop :=
  let B := ballFin (signedFinK g)
  x ∈ B ∨ x+g j ∈ B ∨ x-g i ∈ B ∨ x+g j-g i ∈ B

instance pointKDecidable (g : Fin p → G) (i j : Fin p) (x : G) :
    Decidable (PointK g i j x) := by unfold PointK; infer_instance

theorem pointK_four (g : Fin p → G) (i j : Fin p) (x : G) :
    PointK g i j x ↔ Four (SignedK g) (g i) (g j) x := by
  simp [PointK,Four,mem_ballFin,signedFinK_coe]

def checkRejectK (g : Fin p → G) (i j : Fin p) (x : G) : Bool :=
  !(decide (PointK g i j x))

theorem checkRejectK_iff (g : Fin p → G) (i j : Fin p) (x : G) :
    checkRejectK g i j x = true ↔ ¬ PointK g i j x := by
  simp [checkRejectK]

theorem checkRejectK_sound (g : Fin p → G) (i j : Fin p) (x : G)
    (hw : checkRejectK g i j x = true) : ¬ Covers (SignedK g) := by
  intro hc
  have h := hc (g i) ⟨i,Or.inl rfl⟩ (g j) ⟨j,Or.inl rfl⟩ x
  exact (checkRejectK_iff g i j x).mp hw ((pointK_four _ _ _ _).mpr h)

/-- Full positive-domain check if every ordered pair and target passes. -/
theorem pointK_all_iff_covers (g : Fin p → G) :
    (∀ (i j : Fin p) x, PointK g i j x) ↔ Covers (SignedK g) := by
  constructor
  · intro h s hs t ht x
    obtain ⟨i,rfl|rfl⟩ := hs
    all_goals obtain ⟨j,rfl|rfl⟩ := ht
    · exact (pointK_four _ _ _ _).mp (h i j x)
    · exact (four_neg_right _ _ _ _).mpr ((pointK_four _ _ _ _).mp (h i j (x-g j)))
    · exact (four_neg_left _ _ _ _).mpr ((pointK_four _ _ _ _).mp (h i j (x+g i)))
    · exact (four_neg_left _ _ _ _).mpr ((four_neg_right _ _ _ _).mpr
        ((pointK_four _ _ _ _).mp (h i j ((x+g i)-g j))))
  · intro h i j x
    exact (pointK_four _ _ _ _).mpr (h (g i) ⟨i,Or.inl rfl⟩ (g j) ⟨j,Or.inl rfl⟩ x)

end PointSemantics

section Codebooks
/-- The finite codebook is an ordinary decode function and its actual
    inverse arithmetic key.  Runtime check never evaluates classical choice. -/
def cyclicDecode (n : ℕ) (x : Fin n) : ZMod n := (x.val : ZMod n)
def cyclicKey {n : ℕ} (x : ZMod n) : ℕ := x.val

theorem cyclic_left [NeZero n] (x : Fin n) :
    cyclicKey (cyclicDecode n x) = x.val := ZMod.val_cast_of_lt x.isLt

theorem cyclic_surj [NeZero n] : Function.Surjective (cyclicDecode n) :=
  fun a => ⟨⟨a.val,a.val_lt⟩,ZMod.natCast_zmod_val a⟩

/-- Mixed radix representation retained from the existing noncyclic
    abelian6 experiment; never identify group addition with integer modulo n. -/
def prodDecode (u v w : ℕ) (x : Fin (u*v*w)) : ThreeCyclic u v w :=
  ((x.val % u : ZMod u), ((x.val/u) % v : ZMod v), (x.val/(u*v) : ZMod w))

def prodKey {u v w : ℕ} (x : ThreeCyclic u v w) : ℕ :=
  x.1.val + u*(x.2.1.val + v*x.2.2.val)

theorem prod_surj {u v w : ℕ} [NeZero u] [NeZero v] [NeZero w]
    (h : ∀ x, prodKey (prodDecode u v w x) = x.val) :
    Function.Surjective (prodDecode u v w) := by
  have hinj : Function.Injective (prodDecode u v w) := by
    intro x y he
    exact Fin.ext (by rw [← h x, ← h y, he])
  have hc : Fintype.card (Fin (u*v*w)) = Fintype.card (ThreeCyclic u v w) := by
    simp [ThreeCyclic,mul_assoc]
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hc⟩).2

end Codebooks

section Normalization
variable {G : Type*} [AddCommGroup G] {n p : ℕ}
variable (d : Fin n → G) (key : G → ℕ)

def IsRep (a : Fin n) : Prop := a.val < key (-(d a))
instance isRepDecidable (a : Fin n) : Decidable (IsRep d key a) := by unfold IsRep; infer_instance

def tuple2 (a b : Fin n) : Fin 2 → Fin n := fun i => if i=0 then a else b
def tuple3 (a b c : Fin n) : Fin 3 → Fin n :=
  fun i => if i=0 then a else if i=1 then b else c

def Norm2 (a b : Fin n) : Prop := IsRep d key a ∧ IsRep d key b ∧ a<b
def Norm3 (a b c : Fin n) : Prop :=
  IsRep d key a ∧ IsRep d key b ∧ IsRep d key c ∧ a<b ∧ b<c

instance norm2Decidable (a b : Fin n) : Decidable (Norm2 d key a b) := by unfold Norm2; infer_instance
instance norm3Decidable (a b c : Fin n) : Decidable (Norm3 d key a b c) := by unfold Norm3; infer_instance

def DistinctPairs (g : Fin p → G) : Prop :=
  (∀ i, g i ≠ -(g i)) ∧ ∀ i j, i ≠ j → g i ≠ g j ∧ g i ≠ -(g j)

theorem key_injective (hcode : ∀ a, key (d a)=a.val)
    (hsurj : Function.Surjective d) : Function.Injective key := by
  intro x y he
  obtain ⟨a,rfl⟩ := hsurj x
  obtain ⟨b,rfl⟩ := hsurj y
  exact congrArg d (Fin.ext (by simpa only [hcode] using he))

/-- Choosing each sign preserves the actual symmetric connection set. -/
theorem signedK_orient (g : Fin p → G) :
    SignedK (fun i => orientBy key (g i)) = SignedK g := by
  ext x
  constructor
  · rintro ⟨i,hx|hx⟩
    · rcases orientBy_sign key (g i) with hi|hi
      · exact ⟨i,Or.inl (hx.trans hi)⟩
      · exact ⟨i,Or.inr (hx.trans hi)⟩
    · rcases orientBy_sign key (g i) with hi|hi
      · exact ⟨i,Or.inr (hx.trans (congrArg Neg.neg hi))⟩
      · exact ⟨i,Or.inl (by simpa [hi] using hx)⟩
  · rintro ⟨i,hx|hx⟩
    · rcases orientBy_sign key (g i) with hi|hi
      · exact ⟨i,Or.inl (hx.trans hi.symm)⟩
      · exact ⟨i,Or.inr (by simpa [hi] using hx)⟩
    · rcases orientBy_sign key (g i) with hi|hi
      · exact ⟨i,Or.inr (by simpa [hi] using hx)⟩
      · exact ⟨i,Or.inl (hx.trans hi.symm)⟩

/-- The original pair distinctness implies injectivity even after sign
    normalization.  No generator is required to be a unit. -/
theorem oriented_codes (g : Fin p → G) (hg : DistinctPairs g)
    (hcode : ∀ a, key (d a)=a.val) (hsurj : Function.Surjective d) :
    ∃ c : Fin p → Fin n, Function.Injective c ∧ (∀ i, IsRep d key (c i)) ∧
      SignedK (d ∘ c) = SignedK g := by
  classical
  choose c hc using fun i : Fin p => hsurj (orientBy key (g i))
  refine ⟨c,?_,?_,?_⟩
  · intro i j he
    have heq : orientBy key (g i) = orientBy key (g j) := by
      rw [← hc i, ← hc j, he]
    by_contra hne
    have hd := hg.2 i j hne
    rcases orientBy_sign key (g i) with hi|hi <;>
      rcases orientBy_sign key (g j) with hj|hj <;> rw [hi,hj] at heq
    · exact hd.1 heq
    · exact hd.2 heq
    · exact hd.2 (by simpa using congrArg Neg.neg heq)
    · exact hd.1 (by simpa using congrArg Neg.neg heq)
  · intro i
    unfold IsRep
    rw [← hcode (c i), hc i]
    exact orientBy_before key (key_injective d key hcode hsurj) _ (hg.1 i)
  · have he : d ∘ c = fun i => orientBy key (g i) := by funext i; exact hc i
    rw [he]
    exact signedK_orient key g

/-- Set-range equality suffices: repeated indices or edge reversals do
    not change a Cayley graph. -/
theorem signedK_range {g h : Fin p → G} (he : Set.range g = Set.range h) :
    SignedK g = SignedK h := by
  ext x
  constructor
  · rintro ⟨i,hi|hi⟩
    all_goals
      have hm : g i ∈ Set.range h := he ▸ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hm
    · exact ⟨j,Or.inl (hi.trans hj.symm)⟩
    · exact ⟨j,Or.inr (by rw [hj]; exact hi)⟩
  · rintro ⟨i,hi|hi⟩
    all_goals
      have hm : h i ∈ Set.range g := he.symm ▸ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hm
    · exact ⟨j,Or.inl (hi.trans hj.symm)⟩
    · exact ⟨j,Or.inr (by rw [hj]; exact hi)⟩

private theorem range_fin2 {X : Type*} (f : Fin 2 → X) :
    Set.range f = {f 0,f 1} := by
  ext x
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

private theorem range_fin3 {X : Type*} (f : Fin 3 → X) :
    Set.range f = {f 0,f 1,f 2} := by
  ext x
  simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩; fin_cases i <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

private theorem sort2 (a b : Fin n) (h : a≠b) :
    ∃ x y, x<y ∧ ({x,y} : Set (Fin n)) = {a,b} := by
  by_cases hab : a<b
  · exact ⟨a,b,hab,rfl⟩
  · exact ⟨b,a,by omega,by ext z; simp; tauto⟩

private theorem sort3 (a b c : Fin n) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∃ x y z, x<y ∧ y<z ∧ ({x,y,z} : Set (Fin n)) = {a,b,c} := by
  by_cases h₁ : a<b
  · by_cases h₂ : b<c
    · exact ⟨a,b,c,h₁,h₂,rfl⟩
    · by_cases h₃ : a<c
      · exact ⟨a,c,b,h₃,by omega,by ext q; simp; tauto⟩
      · exact ⟨c,a,b,by omega,h₁,by ext q; simp; tauto⟩
  · by_cases h₂ : a<c
    · exact ⟨b,a,c,by omega,h₂,by ext q; simp; tauto⟩
    · by_cases h₃ : b<c
      · exact ⟨b,c,a,h₃,by omega,by ext q; simp; tauto⟩
      · exact ⟨c,b,a,by omega,by omega,by ext q; simp; tauto⟩

theorem normalize2 (g : Fin 2 → G) (hg : DistinctPairs g)
    (hcode : ∀ a, key (d a)=a.val) (hsurj : Function.Surjective d) :
    ∃ a b, Norm2 d key a b ∧ SignedK (d ∘ tuple2 a b)=SignedK g := by
  obtain ⟨c,hc,hr,hs⟩ := oriented_codes d key g hg hcode hsurj
  obtain ⟨a,b,hab,hset⟩ := sort2 (c 0) (c 1) (fun h => by have := hc h; omega)
  have hmem (x : Fin n) (hx : x ∈ ({a,b}:Set (Fin n))) : IsRep d key x := by
    rw [hset,← range_fin2 c] at hx
    obtain ⟨i,rfl⟩ := hx; exact hr i
  have he : Set.range (tuple2 a b) = Set.range c := by
    rw [range_fin2,range_fin2]; simpa [tuple2] using hset
  refine ⟨a,b,⟨hmem a (by simp),hmem b (by simp),hab⟩,?_⟩
  rw [← hs]
  apply signedK_range
  simpa only [Set.range_comp,he]

theorem normalize3 (g : Fin 3 → G) (hg : DistinctPairs g)
    (hcode : ∀ a, key (d a)=a.val) (hsurj : Function.Surjective d) :
    ∃ a b c, Norm3 d key a b c ∧ SignedK (d ∘ tuple3 a b c)=SignedK g := by
  obtain ⟨f,hf,hr,hs⟩ := oriented_codes d key g hg hcode hsurj
  obtain ⟨a,b,c,hab,hbc,hset⟩ := sort3 (f 0) (f 1) (f 2)
    (fun h => by have := hf h; omega)
    (fun h => by have := hf h; omega)
    (fun h => by have := hf h; omega)
  have hmem (x : Fin n) (hx : x ∈ ({a,b,c}:Set (Fin n))) : IsRep d key x := by
    rw [hset,← range_fin3 f] at hx
    obtain ⟨i,rfl⟩ := hx; exact hr i
  have he : Set.range (tuple3 a b c) = Set.range f := by
    rw [range_fin3,range_fin3]; simpa [tuple3] using hset
  refine ⟨a,b,c,⟨hmem a (by simp),hmem b (by simp),hmem c (by simp),hab,hbc⟩,?_⟩
  rw [← hs]
  apply signedK_range
  simpa only [Set.range_comp,he]

end Normalization

section CertificateTable
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}
variable (d : Fin n → G) (key : G → ℕ)

structure RejectRow3 (n : ℕ) where
  b : Fin n
  c : Fin n
  i : Fin 3
  j : Fin 3
  x : Fin n
  deriving DecidableEq

structure RejectRow2 (n : ℕ) where
  b : Fin n
  i : Fin 2
  j : Fin 2
  x : Fin n
  deriving DecidableEq

def checkRow3 (a : Fin n) (r : RejectRow3 n) : Bool :=
  checkRejectK (d ∘ tuple3 a r.b r.c) r.i r.j (d r.x)
def checkRow2 (a : Fin n) (r : RejectRow2 n) : Bool :=
  checkRejectK (d ∘ tuple2 a r.b) r.i r.j (d r.x)

def rowKeys3 (rows : List (RejectRow3 n)) : Finset (Fin n × Fin n) :=
  rows.toFinset.image (fun r => (r.b,r.c))
def rowKeys2 (rows : List (RejectRow2 n)) : Finset (Fin n) :=
  rows.toFinset.image (fun r => r.b)

/-- Independently generated native finite domain for one leading code.
    Every genuine normalized pair/triple is required, except the exact
    preserved positive winners.  Equality catches omitted/outside rows. -/
def expected3 (W : Finset (Fin n × Fin n × Fin n)) (a : Fin n) : Finset (Fin n × Fin n) :=
  let R := Finset.univ.filter (IsRep d key)
  (R.product R).filter (fun v => IsRep d key a ∧ a<v.1 ∧ v.1<v.2 ∧ (a,v.1,v.2) ∉ W)
def expected2 (W : Finset (Fin n × Fin n)) (a : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter (IsRep d key)).filter (fun b => IsRep d key a ∧ a<b ∧ (a,b) ∉ W)

theorem checkedShard3 (W : Finset (Fin n × Fin n × Fin n)) (a : Fin n)
    (rows : List (RejectRow3 n)) (hAll : rows.all (checkRow3 d a) = true)
    (hKeys : rowKeys3 rows = expected3 d key W a) :
    ∀ b c, Norm3 d key a b c → (a,b,c) ∉ W →
      ¬ Covers (SignedK (d ∘ tuple3 a b c)) := by
  intro b c hn hw
  have hm : (b,c) ∈ expected3 d key W a := by
    rcases hn with ⟨ha,hb,hc,hab,hbc⟩
    simp [expected3,ha,hb,hc,hab,hbc,hw]
  rw [← hKeys] at hm
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hm
  have hr' : r ∈ rows := List.mem_toFinset.mp hr
  have hc := List.all_eq_true.mp hAll r hr'
  have hpair : r.b=b ∧ r.c=c := Prod.mk.inj he
  have hrCheck := checkRejectK_sound _ r.i r.j (d r.x) hc
  simpa only [hpair.1,hpair.2] using hrCheck

theorem checkedShard2 (W : Finset (Fin n × Fin n)) (a : Fin n)
    (rows : List (RejectRow2 n)) (hAll : rows.all (checkRow2 d a) = true)
    (hKeys : rowKeys2 rows = expected2 d key W a) :
    ∀ b, Norm2 d key a b → (a,b) ∉ W →
      ¬ Covers (SignedK (d ∘ tuple2 a b)) := by
  intro b hn hw
  have hm : b ∈ expected2 d key W a := by
    rcases hn with ⟨ha,hb,hab⟩
    simp [expected2,ha,hb,hab,hw]
  rw [←hKeys] at hm
  obtain ⟨r,hr,he⟩ := Finset.mem_image.mp hm
  have hc := List.all_eq_true.mp hAll r (List.mem_toFinset.mp hr)
  have hrCheck := checkRejectK_sound _ r.i r.j (d r.x) hc
  simpa only [he] using hrCheck

end CertificateTable

#print axioms checkRejectK_iff
#print axioms checkRejectK_sound
#print axioms normalize2
#print axioms normalize3
#print axioms checkedShard2
#print axioms checkedShard3
end Erdos934.AbelianSix
