import LovaszDensePattern

namespace LovaszMin.DenseColour
open Classical BasisCatalog MateEdgeCount FourSmallGeneral FourGenericHierarchy FourGenericRootReduction FourGenericContractionGeometry
noncomputable section

/-- The already verified dense reduction can order its original four
distinct singleton roots so that the unique deletion test is zero. -/
theorem exists_coloured (g:Graph 13) (ds:I→Option V)
    (ha:AdmissibleT g ds) (hm:MinimalT g ds) (hh:6≤(High g).card) :
    ∃ q:I→V,Coloured g q (fun i=>canonical g (q i)) := by
  obtain ⟨q,hds,hqi,hhigh,hdeg,hE,hU,_⟩:=original_dense13_reduces g ds ha hm hh
  let U:=uniqueRoots g (RootSet q) (canonical g)
  obtain ⟨r,hr⟩:=Finset.card_eq_one.mp hU
  have hrU:r∈U:=by rw [show U={r} from hr]; simp
  obtain ⟨hrX,hrunique⟩:=Finset.mem_filter.mp hrU
  obtain ⟨a,_,haq⟩:=Finset.mem_image.mp hrX
  let e:=Equiv.swap (0:I) a
  let q':I→V:=q∘e
  have hzero:q' 0=r:=by simp [q',e,haq]
  have hvalid (i:I):Matching g (some (q' i)) (canonical g (q' i)):=by
    apply canonical_matching
    have h:=ha (e i)
    simpa [hds,marksQ,q'] using h
  refine ⟨q',⟨hqi.comp e.injective,hvalid,?_,?_,hE,?_,hdeg,?_⟩⟩
  · simpa [hzero] using hrunique
  · intro i hi hu
    have hm:r=q' i:=by
      have hx:q' i∈U:=Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e i,Finset.mem_univ _,rfl⟩,hu⟩
      rw [show U={r} from hr] at hx
      exact (Finset.mem_singleton.mp hx).symm
    exact hi ((hqi.comp e.injective) (hm.symm.trans hzero.symm))
  · intro a b he
    obtain ⟨j,hj⟩:=hm a b he
    refine ⟨e.symm j,?_⟩
    simpa [hds,marksQ,q'] using hj
  · intro v h
    apply hhigh
    intro j he
    exact h (e.symm j) (by simpa [q'] using he)

def ringColour (j:Fin 3):I:=j.succ
def ringLabel (j:Fin 3) (k:Fin 4):V:=⟨4*j.val+k.val,by omega⟩
def centralLabel:V:=12

theorem ringColour_ne (j:Fin 3):ringColour j≠0:=by
  intro h
  have h:=congrArg Fin.val h
  unfold ringColour at h
  simp only [Fin.val_succ] at h
  omega

theorem ringLabel_inj : ∀ j k j' k',ringLabel j k=ringLabel j' k'→j=j'∧k=k' := by
  intro j k j' k' h
  have h:=congrArg Fin.val h
  change 4*j.val+k.val=4*j'.val+k'.val at h
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem label_cover : ∀ v:V,(∃ j k,ringLabel j k=v)∨v=centralLabel := by
  decide

theorem ringLabel_not_centre : ∀ j k,ringLabel j k≠centralLabel:=by decide

structure RingData (g:Graph 13) (q:I→V) (M:I→V→V) where
  vertex : V≃V
  colour : Fin 3→Fin 4→I
  pattern : ∀ j,colour j=LovaszDenseCycleTypes.patternA (ringColour j)∨
    colour j=LovaszDenseCycleTypes.patternB (ringColour j)∨colour j=LovaszDenseCycleTypes.patternC (ringColour j)
  residuals : ∀ j,Finset.univ.image (fun k=>vertex (ringLabel j k))=residual g q M (ringColour j)
  actual : ∀ j k,s(vertex (ringLabel j k),vertex (ringLabel j (k+1)))∈F g q M (colour j k)
  centre : ∀ i,vertex centralLabel∉residual g q M i

/-- Independently canonicalize the three disjoint residual four-cycles.
The remaining original vertex is given the fixed label 12. -/
theorem ring_data {g:Graph 13} {q:I→V} {M:I→V→V} (H:Coloured g q M) :
    Nonempty (RingData g q M) := by
  choose v hv hr c hc he using fun j:Fin 3=>canonical_cycle H (ringColour j) (ringColour_ne j)
  let S:Finset V:=Finset.univ.biUnion (fun j:Fin 3=>residual g q M (ringColour j))
  have hd:(↑(Finset.univ:Finset (Fin 3)):Set (Fin 3)).PairwiseDisjoint
      (fun j=>residual g q M (ringColour j)):=by
    intro a _ b _ hab
    exact residual_disjoint H (fun h=>hab (Fin.succ_injective _ h))
  have hs:S.card=12:=by
    change (Finset.univ.biUnion (fun j:Fin 3=>residual g q M (ringColour j))).card=12
    rw [Finset.card_biUnion hd]
    simp only [residual_card H _ (ringColour_ne _),Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  have hzcard:(Sᶜ).card=1:=by rw [Finset.card_compl,hs]; decide
  obtain ⟨z,hz⟩:=Finset.card_eq_one.mp hzcard
  have hzn:z∉S:=Finset.mem_compl.mp (by rw [hz]; simp)
  let f (x:V):V:=if h:x.val<12 then v ⟨x.val/4,by omega⟩ ⟨x.val%4,by omega⟩ else z
  have hf (j:Fin 3)(k:Fin 4):f (ringLabel j k)=v j k := by
    unfold f
    have h:(ringLabel j k).val<12:=by change 4*j.val+k.val<12; omega
    rw [dif_pos h]
    congr 1 <;> apply Fin.ext <;> change _ = _ <;> simp only [ringLabel] <;> omega
  have hfz:f centralLabel=z:=by simp [f,centralLabel]
  have hmem (j:Fin 3) (k:Fin 4):v j k∈residual g q M (ringColour j):=by
    rw [←hr j]
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  have hvz (j:Fin 3)(k:Fin 4):v j k≠z:=fun h=>hzn
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h ▸ hmem j k⟩)
  have hfi:Function.Injective f:=by
    intro a b hab
    rcases label_cover a with ⟨j,k,rfl⟩|rfl <;> rcases label_cover b with ⟨j',k',rfl⟩|rfl
    · rw [hf,hf] at hab
      by_cases hh:j=j'
      · subst j'
        rw [hv j hab]
      · exact False.elim (Finset.disjoint_left.mp (residual_disjoint H
          (fun h=>hh (Fin.succ_injective _ h))) (hab ▸ hmem j k) (hmem j' k'))
    · exact False.elim (hvz j k (by simpa [hf,hfz] using hab))
    · exact False.elim (hvz j' k' (by simpa [hf,hfz] using hab.symm))
    · rfl
  let e:=Equiv.ofBijective f ⟨hfi,Finite.surjective_of_injective hfi⟩
  have hre(i:I):z∉residual g q M i :=by
    by_cases hi:i=0
    · subst i
      intro hh
      obtain ⟨hn,hp⟩:=residual_iff.mp hh
      have hn':z≠M 0 z:=fun he=>hn ((mate_fixed_iff (H.valid 0) _).mp he.symm)
      exact hp (present_iff.mpr ⟨M 0 z,by
        rw [force_all_zero H]
        exact (mateEdges_mem_iff (mate_involution (H.valid 0)) _ _ hn').mpr rfl⟩)
    · have honto : ∀ i:I,i≠0→∃ j:Fin 3,ringColour j=i := by decide
      obtain ⟨j,hj⟩:=honto i hi
      intro h
      exact hzn (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj.symm ▸ h⟩)
  refine ⟨⟨e,c,hc,?_,?_,?_⟩⟩
  · intro j
    have hh:(fun k:Fin 4=>e (ringLabel j k))=v j:=funext (hf j)
    rw [hh,hr]
  · intro j k
    change s(f (ringLabel j k),f (ringLabel j (k+1)))∈F g q M (c j k)
    rw [hf,hf]
    exact he j k
  · intro i
    change f centralLabel∉residual g q M i
    rw [hfz]
    exact hre i

#print axioms exists_coloured
#print axioms ring_data
end
end LovaszMin.DenseColour
