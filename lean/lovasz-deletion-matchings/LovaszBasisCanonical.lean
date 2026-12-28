/-
UNCOMPILED candidate: canonical 12 native graphs satisfy the reduced
basis conditions, and graph-isomorphic equality of permutation keys.
Only three-label finite predicates are decided; no graph census.
-/
import LovaszBasisCoreClosure

namespace LovaszMin.BasisCatalog

open Classical
noncomputable section

def ExactlyTwo {V : Type*} (G : SimpleGraph V) (x : V) : Prop :=
  ∃ a b, a≠b ∧ ∀ y, G.Adj x y ↔ y=a ∨ y=b

def AtLeastThree {V : Type*} (G : SimpleGraph V) (x : V) : Prop :=
  ∃ a b c, a≠b ∧ a≠c ∧ b≠c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c

def OutsideRoots {V : Type*} (r : I→V) (x : V) : Prop := ∀ i,x≠r i

theorem three_not_two {V : Type*} {G:SimpleGraph V} {x:V}
    (h:AtLeastThree G x) : ¬ExactlyTwo G x := by
  rintro ⟨u,v,huv,htwo⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  rcases (htwo a).mp ha with h1|h1 <;>
    rcases (htwo b).mp hb with h2|h2 <;>
    rcases (htwo c).mp hc with h3|h3 <;> aesop

theorem three_not_leaf {V : Type*} {G:SimpleGraph V} {x:V}
    (h:AtLeastThree G x) : ¬IsLeafG G x := by
  rintro ⟨u,hU⟩
  obtain ⟨a,b,c,hab,_,_,ha,hb,_⟩ := h
  exact hab (((hU a).mp ha).trans ((hU b).mp hb).symm)

theorem middle_not_leaf {C : Type*} (G : SimpleGraph C) (A : Finset I)
    (q : I→C) (i : ArmIdx A) :
    ¬IsLeafG (expand G A q) (.inr (i,true)) := by
  rintro ⟨v,hv⟩
  have e1 := (arm_middle_neighbors G A q i (.inl (q i.val))).mpr (Or.inl rfl)
  have e2 := (arm_middle_neighbors G A q i (.inr (i,false))).mpr (Or.inr rfl)
  have he := ((hv _).mp e1).trans ((hv _).mp e2).symm
  cases he

theorem expandedRoot_injective {C : Type*} {A : Finset I} {q : I→C}
    (h : ∀ i j, i∉A → j∉A → q i=q j → i=j) :
    Function.Injective (expandedRoot A q) := by
  intro i j he
  by_cases hi:i∈A <;> by_cases hj:j∈A
  · have hh : (Sum.inr (⟨i,hi⟩,false):ExpandedV C A)=Sum.inr (⟨j,hj⟩,false) := by
      simpa [expandedRoot,hi,hj] using he
    exact congrArg (fun z:ArmIdx A × Bool=>z.1.val) (Sum.inr.inj hh)
  · simp [expandedRoot,hi,hj] at he
  · simp [expandedRoot,hi,hj] at he
  · exact h i j hi hj (by simpa [expandedRoot,hi,hj] using he)

/-- Once all unmarked core vertices have three neighbors, the only
unmarked degree-two vertices can be arm middles. No unmarked leaf
or adjacent pair of such middles exists. -/
theorem expanded_reduced_geometry {C : Type*} (G : SimpleGraph C)
    (A : Finset I) (q : I→C)
    (hcore : ∀ x:C, OutsideRoots (expandedRoot A q) (.inl x) →
      AtLeastThree (expand G A q) (.inl x)) :
    (∀ x, OutsideRoots (expandedRoot A q) x → ¬IsLeafG (expand G A q) x) ∧
    (∀ x y, OutsideRoots (expandedRoot A q) x →
      OutsideRoots (expandedRoot A q) y →
      ExactlyTwo (expand G A q) x → ExactlyTwo (expand G A q) y →
      ¬(expand G A q).Adj x y) := by
  have hm : ∀ x, OutsideRoots (expandedRoot A q) x →
      ExactlyTwo (expand G A q) x → ∃ i:ArmIdx A,x=.inr (i,true) := by
    rintro (x|⟨i,b⟩) hx ht
    · exact False.elim (three_not_two (hcore x hx) ht)
    · cases b
      · exfalso
        apply hx i.val
        simp [expandedRoot,i.property]
      · exact ⟨i,rfl⟩
  refine ⟨?_,?_⟩
  · rintro (x|⟨i,b⟩) hx
    · exact three_not_leaf (hcore x hx)
    · cases b
      · exfalso
        apply hx i.val
        simp [expandedRoot,i.property]
      · exact middle_not_leaf G A q i
  · intro x y hx hy htx hty hadj
    obtain ⟨i,rfl⟩ := hm x hx htx
    obtain ⟨j,rfl⟩ := hm y hy hty
    exact hadj.2 rfl

theorem triangle_unmarked_core_three (A : Finset I) :
    ∀ x:I, OutsideRoots (TriangleRoot A) (.inl x) →
      AtLeastThree (TriangleGraph A) (.inl x) := by
  intro x hx
  have hxA : x∈A := by
    by_contra hn
    exact hx x (by simp [TriangleRoot,expandedRoot,hn])
  have hothers : ∀ x:I, ∃ y z:I,y≠x ∧ z≠x ∧ y≠z := by decide
  obtain ⟨y,z,hy,hz,hyz⟩ := hothers x
  refine ⟨.inl y,.inl z,.inr (⟨x,hxA⟩,true),?_ ,?_,?_,?_ ,?_,?_⟩
  · exact fun h=>hyz (Sum.inl.inj h)
  · intro h; cases h
  · intro h; cases h
  · exact hy.symm
  · exact hz.symm
  · exact ⟨rfl,rfl⟩

theorem singleton_unmarked_core_three (c : Option I) :
    ∀ x:Unit, OutsideRoots (SingletonRoot c) (.inl x) →
      AtLeastThree (SingletonGraph c) (.inl x) := by
  intro x hx
  cases x
  have hnone : c=none := by
    cases c with
    | none => rfl
    | some j =>
      exfalso
      apply hx j
      simp [SingletonRoot,starArms,expandedRoot]
  subst c
  let A := starArms none
  let a : ArmIdx A := ⟨0,by simp [A,starArms]⟩
  let b : ArmIdx A := ⟨1,by simp [A,starArms]⟩
  let c : ArmIdx A := ⟨2,by simp [A,starArms]⟩
  refine ⟨.inr (a,true),.inr (b,true),.inr (c,true),?_ ,?_,?_,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  all_goals
    intro he
    have hh := congrArg Subtype.val (congrArg Prod.fst (Sum.inr.inj he))
    norm_num [a,b,c] at hh

/-- A native finite rooted representative satisfying exactly the
reduced properties proved equivalent to no admissible last step. -/
structure NativeReduced {V:Type*} (G:SimpleGraph V) (r:I→V) : Prop where
  roots_inj : Function.Injective r
  admissible : NativeAdmissible G (fun i=>{r i})
  minimal : NativeMinimal G (fun i=>{r i})
  noLeaf : ∀ x,OutsideRoots r x→¬IsLeafG G x
  noAdjacentTwo : ∀ x y, OutsideRoots r x→OutsideRoots r y→
    ExactlyTwo G x→ExactlyTwo G y→¬G.Adj x y

theorem triangle_native_reduced (A : Finset I) :
    NativeReduced (TriangleGraph A) (TriangleRoot A) := by
  obtain ⟨hl,ht⟩ := expanded_reduced_geometry TriangleCore A id
    (triangle_unmarked_core_three A)
  exact ⟨expandedRoot_injective (by intro i j _ _ h; exact h),
    triangle_expanded_admissible A,triangle_expanded_minimal A,hl,ht⟩

theorem singleton_native_reduced (c : Option I) :
    NativeReduced (SingletonGraph c) (SingletonRoot c) := by
  obtain ⟨hl,ht⟩ := expanded_reduced_geometry SingletonCore (starArms c)
    (fun _=>()) (singleton_unmarked_core_three c)
  have hc : ∀ i j:I,i∉starArms c→j∉starArms c→i=j := by
    cases c with
    | none => simp [starArms]
    | some k => simp [starArms]
  exact ⟨expandedRoot_injective (fun i j hi hj _=>hc i j hi hj),
    singleton_expanded_admissible c,singleton_expanded_minimal c,hl,ht⟩

/-- Encoding a native reduced representative with an arbitrary genuine
finite bijection yields the existing exact basis (local predecessor)
predicate. Thus every signature now has a real graph, with all three
deletion obligations, minimality and both inverse obstructions. -/
theorem native_reduced_basis {V:Type*} {n:ℕ} (G:SimpleGraph V) (r:I→V)
    (e:V≃Fin n) (D:NativeReduced G r) :
    NoAdmissibleLastStep (encode e G) (e ∘ r) := by
  let g := encode e G
  let q := e ∘ r
  have hdel (i:I) (v:V) : v∈({r i}:Finset V) ↔
      marks q i=some (e v) := by simp [marks,q,eq_comm]
  have hp (i:I) : Perfect g (some (q i)) :=
    (pairing_transport e G {r i} (some (q i)) (hdel i)).mp (D.admissible i)
  have hmin : Minimal g (marks q) :=
    (minimal_transport e G (fun i=>{r i}) (marks q) hdel).mp D.minimal
  have hadj (x y:V) : G.Adj x y ↔ g.adj (e x) (e y)=true := by
    simp [g,encode]
  have transferOutside (x:Fin n) (hx:NonRoot q x) : OutsideRoots r (e.symm x) := by
    intro i hh
    exact hx i (by simpa [q] using congrArg e hh)
  have transferLeaf (x y:Fin n) (h:Leaf g x y) : IsLeafG G (e.symm x) := by
    refine ⟨e.symm y,?_⟩
    intro v
    rw [hadj]
    simpa using (h (e v)).trans
      (show e v=y ↔ v=e.symm y from e.apply_eq_iff_eq_symm_apply)
  have transferTwo (x:Fin n) (hx:U g q x) : ExactlyTwo G (e.symm x) := by
    obtain ⟨_,a,b,ha,hb⟩ := hx
    refine ⟨e.symm a,e.symm b,fun hh=>ha (e.symm.injective hh),?_⟩
    intro y
    rw [hadj]
    simp only [Equiv.apply_symm_apply]
    exact (hb (e y)).trans (or_congr e.apply_eq_iff_eq_symm_apply e.apply_eq_iff_eq_symm_apply)
  refine reducedInput_basis ⟨e.injective.comp D.roots_inj,hmin,
    fun i=>Classical.choose (hp i),fun i=>Classical.choose_spec (hp i),?_,?_⟩
  · intro x y hx hy hlx _
    exact D.noLeaf (e.symm x) (transferOutside x hx) (transferLeaf x y hlx)
  · intro x y hx hy hxy
    exact D.noAdjacentTwo (e.symm x) (e.symm y)
      (transferOutside x hx.1) (transferOutside y hy.1)
      (transferTwo x hx) (transferTwo y hy) ((hadj (e.symm x) (e.symm y)).mpr (by simpa [g] using hxy))

theorem all_triangle_signatures_are_basis (A : Finset I)
    (e : ExpandedV I A ≃ Fin (signatureOrder (.inl A))) :
    NoAdmissibleLastStep (encode e (TriangleGraph A)) (e ∘ TriangleRoot A) :=
  native_reduced_basis _ _ e (triangle_native_reduced A)

theorem all_singleton_signatures_are_basis (c : Option I)
    (e : ExpandedV Unit (starArms c) ≃ Fin (signatureOrder (.inr c))) :
    NoAdmissibleLastStep (encode e (SingletonGraph c)) (e ∘ SingletonRoot c) :=
  native_reduced_basis _ _ e (singleton_native_reduced c)

/-- Native relabelling isomorphisms for the permutation quotient. -/
theorem triangle_permute (A B : Finset I) (hc:A.card=B.card) :
    ∃ (p : I≃I) (e:TriangleGraph A≃g TriangleGraph B),
      ∀ i,e (TriangleRoot A i)=TriangleRoot B (p i) := by
  obtain ⟨p,hp⟩ := equal_arm_count_permutation A B hc
  let ec : TriangleCore ≃g TriangleCore := ⟨p,by
    intro x y
    exact ⟨fun h he=>h (congrArg p he),fun h he=>h (p.injective he)⟩⟩
  have hqr : ∀ i:I,ec (id i)=id (p i) := fun _=>rfl
  exact ⟨p,expandIso ec p hp hqr,fun i=>expandIso_root ec p hp hqr i⟩

theorem singleton_permute (a b : Option I)
    (hc:(starArms a).card=(starArms b).card) :
    ∃ (p : I≃I) (e:SingletonGraph a≃g SingletonGraph b),
      ∀ i,e (SingletonRoot a i)=SingletonRoot b (p i) := by
  obtain ⟨p,hp⟩ := equal_arm_count_permutation (starArms a) (starArms b) hc
  let ec : SingletonCore≃g SingletonCore := ⟨Equiv.refl Unit,by simp⟩
  exact ⟨p,expandIso ec p hp (fun _=>rfl),fun i=>expandIso_root ec p hp (fun _=>rfl) i⟩

#print axioms expanded_reduced_geometry
#print axioms triangle_native_reduced
#print axioms singleton_native_reduced
#print axioms native_reduced_basis
#print axioms all_triangle_signatures_are_basis
#print axioms all_singleton_signatures_are_basis
#print axioms triangle_permute
#print axioms singleton_permute

end
end LovaszMin.BasisCatalog
