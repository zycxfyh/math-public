/- General rank localization, faithfulness, non-FP and endomorphism deficit.
   NOT kernel checked. Reuses qualified original IsIMM definition and
   IsLocalization of the tail ring; never assumes localization commutes
   with End. The explicit native-localization map is the object checked. -/
import IMM28GeneralQuotient
import IMM28Final
set_option autoImplicit false
namespace IMM28.GeneralRank
noncomputable section
open scoped BigOperators Pointwise
variable (k : Type) [Field k] (d : Nat)

theorem quotient_imm (hd:0<d) : IMM28.IsIMM (R k) (Quot k d) := by
  intro f
  obtain ⟨r,hr⟩:=all_endomorphisms_scalar_general k d hd f
  refine ⟨Ideal.span {r},?_⟩
  rw [Submodule.ideal_span_singleton_smul]
  ext m
  rw [Submodule.mem_smul_pointwise_iff_exists,LinearMap.mem_range]
  constructor
  · rintro ⟨x,hx⟩; exact ⟨x,Submodule.mem_top,(hr x).symm.trans hx⟩
  · rintro ⟨x,_,hx⟩; exact ⟨x,(hr x).trans hx⟩

def tailLinear : Free k d→ₗ[R k] E k d where
  toFun := tailVec k d
  map_add' x y := by ext i; simp [tailVec]
  map_smul' r z := by
    ext i
    change tail k (r*z i)=tail k r*tail k (z i)
    exact tail_mul k r (z i)

theorem relations_le_tailKer : relations k d≤LinearMap.ker (tailLinear k d) :=
  fun z hz=>relation_tail_zero k d z hz

def tailQuotGeneral : Quot k d→ₗ[R k] E k d :=
  (relations k d).liftQ (tailLinear k d) (relations_le_tailKer k d)

@[simp] theorem tailQuotGeneral_q (z:Free k d) :
    tailQuotGeneral k d (quotientMap k d z)=tailVec k d z := rfl

theorem tailQuotGeneral_surj : Function.Surjective (tailQuotGeneral k d) := by
  intro x; refine ⟨quotientMap k d (fun i=>constant k (x i)),?_⟩
  rw [tailQuotGeneral_q]
  ext i; simp [tailVec]

theorem equal_tail_mask (z w : Free k d) (h:tailVec k d z=tailVec k d w) :
    ∃ s:denom k,s.val • z=s.val • w := by
  obtain ⟨N,hN⟩:=uniform_tail k d z
  obtain ⟨M,hM⟩:=uniform_tail k d w
  let B:=max N M
  refine ⟨maskDenom k B,?_⟩
  funext i
  apply R_ext k
  intro n
  by_cases hn:B≤n
  · have eq : atVec k d z n=atVec k d w n :=
      (hN n (le_trans (le_max_left _ _) hn)).trans (h.trans (hM n (le_trans (le_max_right _ _) hn)).symm)
    have he:=congrFun eq i
    change coord k (mask k B*z i) n=coord k (mask k B*w i) n
    simpa [hn,atVec] using he
  · change coord k (mask k B*z i) n=coord k (mask k B*w i) n
    simp [hn]

theorem tailQuotGeneral_localized : IsLocalizedModule (denom k) (tailQuotGeneral k d) where
  map_units := by
    intro s
    have h : algebraMap (R k) (Module.End (R k) (E k d)) s.val=1 := by
      apply LinearMap.ext
      intro x
      ext i
      change tail k s.val * x i=x i
      rw [s.property,one_mul]
    rw [h]; exact isUnit_one
  surj := by
    intro y
    obtain ⟨x,hx⟩:=tailQuotGeneral_surj k d y
    exact ⟨(x,1),by simpa using hx.symm⟩
  exists_of_eq := by
    intro a b hab
    obtain ⟨z,rfl⟩:=(relations k d).mkQ_surjective a
    obtain ⟨w,rfl⟩:=(relations k d).mkQ_surjective b
    have h:tailVec k d z=tailVec k d w:=hab
    obtain ⟨s,hs⟩:=equal_tail_mask k d z w h
    refine ⟨s,?_⟩
    change s.val • quotientMap k d z=s.val • quotientMap k d w
    rw [← map_smul,← map_smul,hs]

theorem faithful_general (hd:0<d) (r:R k) (h:∀ m:Quot k d,r • m=0) : r=0 := by
  apply R_ext k
  intro n
  let z:=spike k d n (periodicSection d hd n : E k d)
  have hz:r • z∈relations k d := by
    apply (Submodule.Quotient.mk_eq_zero (relations k d)).mp
    change quotientMap k d (r • z)=0
    rw [map_smul]; exact h _
  have he:=hz n
  rw [atVec_smul,show atVec k d z n=periodicSection d hd n by simp [z,at_spike],
    map_smul,periodicSection_unit,smul_eq_mul,mul_one] at he
  simpa using he

theorem quotient_faithful (hd:0<d) : FaithfulSMul (R k) (Quot k d) where
  eq_of_smul_eq_smul := by
    intro r s h
    apply sub_eq_zero.mp
    apply faithful_general k d hd
    intro m; rw [sub_smul,h m,sub_self]

def vanishAt (n : Nat) : Submodule (R k) (Free k d) where
  carrier := {z | atVec k d z n=0}
  zero_mem' := atVec_zero k d n
  add_mem' := by
    intro a b ha hb
    change atVec k d a n=0 at ha
    change atVec k d b n=0 at hb
    change atVec k d (a+b) n=0
    rw [atVec_add,ha,hb,add_zero]
  smul_mem' := by
    intro r a ha
    change atVec k d a n=0 at ha
    change atVec k d (r • a) n=0
    rw [atVec_smul,ha,smul_zero]

theorem finite_relations_cutoff (s : Finset (Free k d)) (hs : ∀ z∈s,z∈relations k d) :
    ∃ N,∀ z∈s,∀ n≥N,atVec k d z n=0 := by
  classical
  induction s using Finset.induction_on with
  | empty=>exact ⟨0,by simp⟩
  | @insert a s ha ih=>
    obtain ⟨N,hN⟩:=relation_eventual_zero k d a (hs a (Finset.mem_insert_self _ _))
    obtain ⟨M,hM⟩:=ih (fun z hz=>hs z (Finset.mem_insert_of_mem hz))
    refine ⟨max N M,?_⟩
    intro z hz n hn
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hN n (le_trans (le_max_left _ _) hn)
    · exact hM z hz n (le_trans (le_max_right _ _) hn)

theorem relations_not_fg (hd:2≤d) : ¬ (relations k d).FG := by
  classical
  rintro ⟨s,hs⟩
  obtain ⟨N,hN⟩:=finite_relations_cutoff k d s (fun z hz=>hs ▸ Submodule.subset_span hz)
  obtain ⟨n,hn,hmod⟩:=cofinal_residue d N 0 (by omega)
  let i:Fin d:=⟨1,by omega⟩
  let z:=spike k d n (axis (k:=k) i)
  have hz:z∈relations k d := by
    intro m
    rw [at_spike]
    by_cases he:m=n
    · subst m
      simp [periodicForm,hmod,show 0<d by omega,coordinate,axis_apply,i]
    · simp [he]
  have hspan:Submodule.span (R k) (↑s : Set (Free k d))≤vanishAt k d n := by
    apply Submodule.span_le.mpr
    intro z hz; exact hN z hz n hn
  have he:z∈vanishAt k d n := hspan (hs.symm ▸ hz)
  change atVec k d z n=0 at he
  simp [z,at_spike] at he
  simpa [axis_apply] using congrFun he i

theorem quotient_nonfp (hd:2≤d) : ¬ Module.FinitePresentation (R k) (Quot k d) := by
  intro h
  letI:=h
  have fg:=Module.FinitePresentation.fg_ker (quotientMap k d) (relations k d).mkQ_surjective
  rw [Submodule.ker_mkQ] at fg
  exact relations_not_fg k d hd fg

theorem localized_nonimm (hd:2≤d) : ¬ IMM28.IsIMM k (E k d) := by
  intro h
  let i:Fin d:=⟨0,by omega⟩
  let j:Fin d:=⟨1,by omega⟩
  let A:=rankOne i (axis (k:=k) i)
  obtain ⟨I,hI⟩:=h A
  rcases Ideal.eq_bot_or_top I with hb|ht
  · have hw:axis (k:=k) i∈LinearMap.range A :=
      ⟨axis (k:=k) i,by change (axis (k:=k) i i) • axis (k:=k) i=axis (k:=k) i; simp [axis_apply]⟩
    rw [hI,hb,Submodule.bot_smul] at hw
    have he:axis (k:=k) i=0:=by simpa using hw
    simpa [axis_apply] using congrFun he i
  · have hw:axis (k:=k) j∈I • (⊤ : Submodule k (E k d)):=by
      rw [ht,Submodule.top_smul]; trivial
    rw [← hI] at hw
    obtain ⟨x,hx⟩:=hw
    have hh:=congrFun hx j
    change (x i • axis (k:=k) i) j=axis j j at hh
    simp [axis_apply,Pi.smul_apply,i,j] at hh

/-- A localized k-endomorphism is induced by a genuine R-endomorphism
    exactly when it is scalar. No equality of End before and after is
    assumed; tailQuotGeneral is its verified localization interface. -/
theorem induced_iff_scalar (hd:0<d) (A:E k d→ₗ[k] E k d) :
    (∃ f:Quot k d→ₗ[R k] Quot k d,∀ m,
      A (tailQuotGeneral k d m)=tailQuotGeneral k d (f m)) ↔ IsScalar A := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨r,hr⟩:=all_endomorphisms_scalar_general k d hd f
    refine ⟨tail k r,?_⟩
    intro x
    obtain ⟨m,rfl⟩:=tailQuotGeneral_surj k d x
    rw [hf,hr,map_smul]
    rfl
  · rintro ⟨c,hc⟩
    refine ⟨constant k c • LinearMap.id,?_⟩
    intro m
    rw [hc]
    change c • tailQuotGeneral k d m=tailQuotGeneral k d (constant k c • m)
    rw [map_smul]
    ext i
    change c * tailQuotGeneral k d m i=tail k (constant k c) * tailQuotGeneral k d m i
    rw [tail_constant]

def scalarEmbedding : k→ₗ[k] (E k d→ₗ[k] E k d) where
  toFun c:=c • LinearMap.id
  map_add' a b := add_smul a b _
  map_smul' r c := by simp [smul_eq_mul,smul_smul]

theorem scalarEmbedding_injective (hd:0<d) : Function.Injective (scalarEmbedding k d) := by
  intro a b h
  let i:Fin d:=⟨0,hd⟩
  have he:=congrArg (fun f:E k d→ₗ[k] E k d=>f (axis (k:=k) i) i) h
  simpa [scalarEmbedding,axis_apply] using he

theorem scalar_image_finrank (hd:0<d) :
    Module.finrank k (scalarEmbedding k d).range=1 := by
  rw [LinearMap.finrank_range_of_inj (scalarEmbedding_injective k d hd)]
  simp

theorem induced_range_characterization (hd:0<d) (A:E k d→ₗ[k] E k d) :
    A∈(scalarEmbedding k d).range ↔
      ∃ f:Quot k d→ₗ[R k] Quot k d,∀ m,
        A (tailQuotGeneral k d m)=tailQuotGeneral k d (f m) := by
  rw [induced_iff_scalar k d hd A]
  constructor
  · rintro ⟨c,rfl⟩; exact ⟨c,fun _=>rfl⟩
  · rintro ⟨c,hc⟩; exact ⟨c,LinearMap.ext (fun x=>(hc x).symm)⟩

theorem scalar_image_codim (hd:0<d) :
    Module.finrank k ((E k d→ₗ[k] E k d) ⧸ (scalarEmbedding k d).range)=d*d-1 := by
  have h:=Submodule.finrank_quotient_add_finrank (scalarEmbedding k d).range
  rw [scalar_image_finrank k d hd] at h
  have he : Module.finrank k (E k d→ₗ[k] E k d)=d*d := by simp [E,Module.finrank_linearMap]
  rw [he] at h
  omega

/-- No fewer than d native free generators suffice. A surjection from R^m
    would give a surjection k^m→k^d by its tail values on coordinate basis. -/
theorem min_generators_lower (m:Nat) (f:Free k m→ₗ[R k] Quot k d)
    (hf:Function.Surjective f) : d≤m := by
  let X : Fin m→E k d:=fun i=>tailQuotGeneral k d (f (basis k m i))
  let B : E k m→ₗ[k] E k d:=∑ i:Fin m,(coordinate i).smulRight (X i)
  have hB:Function.Surjective B:=by
    intro y
    obtain ⟨z,hz⟩:=tailQuotGeneral_surj k d y
    obtain ⟨x,rfl⟩:=hf z
    refine ⟨tailVec k m x,?_⟩
    calc
      B (tailVec k m x)=∑ i:Fin m,tail k (x i) • tailQuotGeneral k d (f (basis k m i)):=by
        simp [B,X,coordinate,tailVec]
      _=tailQuotGeneral k d (f (∑ i:Fin m,x i • basis k m i)):=by
        rw [map_sum,map_sum]
        simp only [map_smul]
        rfl
      _=y:=by rw [expansion,hz]
  have h:=LinearMap.finrank_le_finrank_of_surjective hB
  simpa [E] using h

theorem exact_free_generator_rank (hd:0<d) :
    (∃ f:Free k d→ₗ[R k] Quot k d,Function.Surjective f) ∧
    ∀ m,((∃ f:Free k m→ₗ[R k] Quot k d,Function.Surjective f)→d≤m) :=
  ⟨⟨quotientMap k d,(relations k d).mkQ_surjective⟩,fun m ⟨f,hf⟩=>min_generators_lower k d m f hf⟩

theorem original_problem_9_2_arbitrary_rank (hd:2≤d) :
    Module.Finite (R k) (Quot k d) ∧
    ¬ Module.FinitePresentation (R k) (Quot k d) ∧
    FaithfulSMul (R k) (Quot k d) ∧
    IMM28.IsIMM (R k) (Quot k d) ∧
    IsLocalization (denom k) k ∧
    IsLocalizedModule (denom k) (tailQuotGeneral k d) ∧
    ¬ IMM28.IsIMM k (E k d) :=
  ⟨finite_quotient k d,quotient_nonfp k d hd,quotient_faithful k d (by omega),
    quotient_imm k d (by omega),localized_ring k,tailQuotGeneral_localized k d,localized_nonimm k d hd⟩

#print axioms original_problem_9_2_arbitrary_rank
#print axioms induced_iff_scalar
#print axioms scalar_image_codim
#print axioms exact_free_generator_rank
end
end IMM28.GeneralRank
