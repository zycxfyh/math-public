import P022MinimaxScalar

namespace P022
open FirstOrder FirstOrder.Language
open scoped FirstOrder Filter commutatorElement IsMulCommutative

def centerF {n : ℕ} (a : Fin n) : F n :=
  (eqF (commT a.castSucc (Fin.last n)) oneT).all

@[simp] theorem centerF_realize {G : Type*} [Group G] {n : ℕ}
    (p : Empty → G) (xs : Fin n → G) (a : Fin n) :
    (centerF a).Realize p xs ↔ xs a ∈ Subgroup.center G := by
  simp only [centerF,BoundedFormula.realize_all,eqF_realize,commT_realize,
    oneT_realize,Fin.snoc_castSucc,Fin.snoc_last,Subgroup.mem_center_iff,
    gcom_eq_commutator,commutatorElement_eq_one_iff_mul_comm]
  exact ⟨fun h x => (h x).symm,fun h x => (h x).symm⟩

def productF {n : ℕ} (u v a b c : Fin n) : F n :=
  let u' := u.castSucc.castSucc
  let v' := v.castSucc.castSucc
  let a' := a.castSucc.castSucc
  let b' := b.castSucc.castSucc
  let c' := c.castSucc.castSucc
  let x := (Fin.last n).castSucc
  let y := Fin.last (n+1)
  (((eqF (commT x u') oneT ⊓ eqF (commT y v') oneT) ⊓
    eqF (commT x v') (tv a')) ⊓ eqF (commT u' y) (tv b') ⊓
    eqF (commT x y) (tv c')).ex.ex

@[simp] theorem productF_realize {G : Type*} [Group G] {n : ℕ}
    (p : Empty → G) (xs : Fin n → G) (u v a b c : Fin n) :
    (productF u v a b c).Realize p xs ↔ productRel (xs u) (xs v) (xs a) (xs b) (xs c) := by
  simp [productF,productRel,and_assoc]

/-- u,v,e are slots 0,1,2. Remaining slots in each conjunct are locally bound.
The finite formula is not a schema indexed by n or by primes. -/
def scalarF : F 3 :=
  centerF 2 ⊓ (eqF (tv 2) oneT).not ⊓
  ( ((centerF 3 ⊓ centerF 4).imp
        ((centerF 5 ⊓ productF 0 1 3 4 5 : F 6).ex) : F 5).all.all ) ⊓
  ( ((centerF 3 ⊓ centerF 4 ⊓ centerF 5 ⊓ centerF 6 ⊓
       productF 0 1 3 4 5 ⊓ productF 0 1 3 4 6).imp (eqF (tv 5) (tv 6)) : F 7).all.all.all.all ) ⊓
  ( ((centerF 3).imp (productF 0 1 2 3 3) : F 4).all ) ⊓
  ( ((centerF 3 ⊓ centerF 4 ⊓ centerF 5 ⊓ centerF 6 ⊓ centerF 7 ⊓ centerF 8 ⊓ centerF 9 ⊓
       eqF (tv 8) (mulT (tv 3) (tv 4)) ⊓
       eqF (tv 9) (mulT (tv 6) (tv 7)) ⊓
       productF 0 1 3 5 6 ⊓ productF 0 1 4 5 7).imp (productF 0 1 8 5 9) : F 10).all.all.all.all.all.all.all ) ⊓
  ( ((centerF 3 ⊓ centerF 4 ⊓ (eqF (tv 3) oneT).not).imp
       ((centerF 5 ⊓ productF 0 1 3 5 4 : F 6).ex) : F 5).all.all )

def scalarSentence : groupLanguage.Sentence := scalarF.ex.ex.ex

theorem scalarSentence_realize (G : Type*) [Group G] :
    G ⊨ scalarSentence ↔ ∃ u v e : G, ScalarAxioms u v e := by
  simp [Sentence.Realize,Formula.Realize,scalarSentence,scalarF,ScalarAxioms,
    and_imp,and_assoc,Fin.snoc,Fin.castLT]

namespace Heisenberg
variable {K : Type*} [Field K]

theorem central_mem_center (a : K) : central a ∈ Subgroup.center (Heisenberg K) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply (commutatorElement_eq_one_iff_mul_comm.mp ?_).symm
  change comm (central a) g=1
  exact (center_coordinates _).mpr (by simp [central]) g

theorem center_mem_central (z : Heisenberg K) (hz : z∈Subgroup.center (Heisenberg K)) :
    ∃ a : K,z=central a := by
  have h : ∀ y, comm z y=1 := by
    intro y
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    exact (Subgroup.mem_center_iff.mp hz y).symm
  obtain ⟨ha,hb⟩ := (center_coordinates z).mp h
  exact ⟨z.c,by ext <;> simp [central,ha,hb]⟩

theorem std_product (a b c : K) :
    productRel (e1:Heisenberg K) e2 (central a) (central b) (central c) ↔ a*b=c := by
  change ProductGraph e1 e2 (central a) (central b) (central c) ↔ _
  simpa [standard_det] using scaled_central_product
    (e1:Heisenberg K) e2 a b c (by rw [standard_det]; exact one_ne_zero)

theorem standard_scalar_axioms :
    ScalarAxioms (e1:Heisenberg K) e2 (central (1:K)) := by
  refine ⟨central_mem_center _,?_,?_,?_,?_,?_,?_⟩
  · rw [←central_zero]; exact central_injective.ne one_ne_zero
  · intro a b ha hb
    obtain ⟨a,rfl⟩ := center_mem_central a ha
    obtain ⟨b,rfl⟩ := center_mem_central b hb
    exact ⟨central (a*b),central_mem_center _,(std_product _ _ _).mpr rfl⟩
  · intro a b c d ha hb hc hd hp hq
    obtain ⟨a,rfl⟩ := center_mem_central a ha
    obtain ⟨b,rfl⟩ := center_mem_central b hb
    obtain ⟨c,rfl⟩ := center_mem_central c hc
    obtain ⟨d,rfl⟩ := center_mem_central d hd
    exact congrArg central (((std_product _ _ _).mp hp).symm.trans ((std_product _ _ _).mp hq))
  · intro b hb
    obtain ⟨b,rfl⟩ := center_mem_central b hb
    exact (std_product _ _ _).mpr (one_mul _)
  · intro a a' b x y c t ha ha' hb hx hy hc ht hcEq htEq hp hq
    obtain ⟨a,rfl⟩ := center_mem_central a ha
    obtain ⟨a',rfl⟩ := center_mem_central a' ha'
    obtain ⟨b,rfl⟩ := center_mem_central b hb
    obtain ⟨x,rfl⟩ := center_mem_central x hx
    obtain ⟨y,rfl⟩ := center_mem_central y hy
    obtain ⟨c,rfl⟩ := center_mem_central c hc
    obtain ⟨t,rfl⟩ := center_mem_central t ht
    rw [←central_add] at hcEq htEq
    have hc' := central_injective hcEq
    have ht' := central_injective htEq
    have hx' := (std_product _ _ _).mp hp
    have hy' := (std_product _ _ _).mp hq
    exact (std_product _ _ _).mpr (by rw [hc',ht',←hx',←hy',add_mul])
  · intro a c ha hc hne
    obtain ⟨a,rfl⟩ := center_mem_central a ha
    obtain ⟨c,rfl⟩ := center_mem_central c hc
    have ha0 : a≠0 := fun h => hne (by rw [h,central_zero])
    refine ⟨central (c/a),central_mem_center _,(std_product _ _ _).mpr ?_⟩
    exact mul_div_cancel₀ c ha0

end Heisenberg

theorem rational_scalarSentence : Heisenberg ℚ ⊨ scalarSentence :=
  (scalarSentence_realize _).mpr ⟨Heisenberg.e1,Heisenberg.e2,Heisenberg.central 1,
    Heisenberg.standard_scalar_axioms⟩

theorem not_ultraproduct_minimax_center {ι : Type*} (M : ι → Type*)
    [∀ i, Group (M i)]
    (hM : ∀ i, Nonempty (MinimaxAbelianPresentation (Subgroup.center (M i))))
    (U : Ultrafilter ι) :
    ¬ (Heisenberg ℚ ≅[groupLanguage] ((U : Filter ι).Product M)) := by
  intro he
  have heq := elementarilyEquivalent_iff.mp he
  have hs : ((U : Filter ι).Product M) ⊨ scalarSentence :=
    (heq scalarSentence).mp rational_scalarSentence
  have hc : ((U : Filter ι).Product M) ⊨ classTwoSentence :=
    (heq classTwoSentence).mp rational_classTwoSentence
  have hw : ((U : Filter ι).Product M) ⊨ witnessSentence :=
    (heq witnessSentence).mp rational_realizes
  have es := (Ultraproduct.sentence_realize (M:=M) (u:=U) scalarSentence).mp hs
  have ec := (Ultraproduct.sentence_realize (M:=M) (u:=U) classTwoSentence).mp hc
  have ew := (Ultraproduct.sentence_realize (M:=M) (u:=U) witnessSentence).mp hw
  have ef : ∀ᶠ i : ι in (U : Filter ι), False := ((es.and ec).and ew).mono (fun i h => by
    obtain ⟨D⟩ := hM i
    obtain ⟨u,v,e,hs⟩ := (scalarSentence_realize (M i)).mp h.1.1
    have hC := (classTwoSentence_realize (M i)).mp h.1.2
    obtain ⟨a,b,hw⟩ := (witnessSentence_realize (M i)).mp h.2
    exact minimax_scalar_no_witness D u v e a b hs hC hw)
  exact (Ultrafilter.neBot U).ne (Filter.eventually_false_iff_eq_bot.mp ef)

end P022
