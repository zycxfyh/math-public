import LovaszExactFiveGrowth
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericPrune FourGenericContractionGeometry
  FourGenericContractionDegree FourGenericContractionMatching FourGenericLowReduction FourGenericHierarchy
noncomputable section
variable {n : Nat} {g : Graph n} {q : Fin 4 → Fin n} {u a b : Fin n}

def Resource (g : Graph n) (q : Fin 4→Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => degree g v=4 ∨ (degree g v=2 ∧ v∈RootSet q))

def NativeResource {V : Type*} [Fintype V] (K : SimpleGraph V) (z : Fin 4→V) : Finset V :=
  Finset.univ.filter (fun v => K.degree v=4 ∨ (K.degree v=2 ∧ ∃ i,z i=v))

theorem mem_native_resource {V : Type*} [Fintype V] (K : SimpleGraph V) (z : Fin 4→V) (v : V) :
    v ∈ NativeResource K z ↔ K.degree v=4 ∨ (K.degree v=2 ∧ ∃ i,z i=v) := by
  simp [NativeResource]

theorem projected_marked_external (P : CleanMid g q u a b) (w : CutV u b)
    (hne : w.val≠a) :
    (∃ i, projectedRoot P i=w) ↔ w.val∈RootSet q := by
  constructor
  · rintro ⟨i,hi⟩
    have e := congrArg Subtype.val hi
    change (project P.au P.ab (⟨q i,(P.hu i).symm⟩ : Away u)).val=w.val at e
    rw [project_val] at e
    by_cases hb:q i=b
    · simp [hb] at e
      exact False.elim (hne e.symm)
    · simp [hb] at e
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩
  · intro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    refine ⟨i,Subtype.ext ?_⟩
    change (project P.au P.ab (⟨q i,(P.hu i).symm⟩ : Away u)).val=w.val
    rw [project_val]
    simp [e,w.property.2]

theorem resource_at_rep (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (P : CleanMid g q u a b) (hl : (fusedHigh P).card < (High g).card) :
    fuseRep P.au P.ab ∈ NativeResource (fusedGraph g P.au P.ab) (projectedRoot P) := by
  have hd := representative_degree_exact P
  rcases loss_one_types ha hm P hl with (⟨ea,eb,hb⟩|⟨eb,ea,ha'⟩)|⟨ea,eb,_,_⟩
  · exact (mem_native_resource _ _ _).mpr (Or.inr ⟨by omega,
      (projected_marked_iff P).mpr (Or.inr hb)⟩)
  · exact (mem_native_resource _ _ _).mpr (Or.inr ⟨by omega,
      (projected_marked_iff P).mpr (Or.inl ha')⟩)
  · exact (mem_native_resource _ _ _).mpr (Or.inl (by omega))

theorem old_resource_exterior (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (P : CleanMid g q u a b) (hl : (fusedHigh P).card < (High g).card) :
    a∉Resource g q ∧ b∉Resource g q ∧ u∉Resource g q := by
  have hu : u∉RootSet q := by
    intro h
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
    exact P.hu i hi.symm
  have hd := mid_degree_generic P.mid
  have hn : u∉Resource g q := by
    intro h
    rcases (Finset.mem_filter.mp h).2 with e|⟨_,e⟩
    · omega
    · exact hu e
  rcases loss_one_types ha hm P hl with (⟨ea,eb,_⟩|⟨eb,ea,_⟩)|⟨ea,eb,_,_⟩ <;>
    exact ⟨by simp [Resource,ea],by simp [Resource,eb],hn⟩

theorem resource_map_exact (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (P : CleanMid g q u a b) (hl : (fusedHigh P).card < (High g).card) :
    (NativeResource (fusedGraph g P.au P.ab) (projectedRoot P)).map
      ⟨Subtype.val,Subtype.val_injective⟩ = insert a (Resource g q) := by
  obtain ⟨han,hbn,hun⟩ := old_resource_exterior ha hm P hl
  ext x
  constructor
  · intro hx
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hx
    change w.val=x at he
    by_cases h : x=a
    · simp [h]
    · apply Finset.mem_insert_of_mem
      have hn : w.val≠a := he ▸ h
      have hd := external_degree_exact P w hn
      rcases (mem_native_resource _ _ _).mp hw with e|⟨e,r⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (by rw [←he];exact hd.trans e)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr
          ⟨by rw [←he];exact hd.trans e,he ▸ (projected_marked_external P w hn).mp r⟩⟩
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_map.mpr ⟨fuseRep P.au P.ab,resource_at_rep ha hm P hl,rfl⟩
    · have hxU : x≠u := fun h=>hun (h ▸ hx)
      have hxB : x≠b := fun h=>hbn (h ▸ hx)
      have hxA : x≠a := fun h=>han (h ▸ hx)
      let w : CutV u b := ⟨x,hxU,hxB⟩
      refine Finset.mem_map.mpr ⟨w,(mem_native_resource _ _ _).mpr ?_,rfl⟩
      have hd := external_degree_exact P w hxA
      rcases (Finset.mem_filter.mp hx).2 with e|⟨e,r⟩
      · exact Or.inl (hd.symm.trans e)
      · exact Or.inr ⟨hd.symm.trans e,(projected_marked_external P w hxA).mpr r⟩

theorem resource_growth_exact (ha : AdmissibleT g (marksQ q)) (hm : MinimalT g (marksQ q))
    (P : CleanMid g q u a b) (hl : (fusedHigh P).card < (High g).card) :
    (NativeResource (fusedGraph g P.au P.ab) (projectedRoot P)).card =
      (Resource g q).card+1 := by
  have hc := congrArg Finset.card (resource_map_exact ha hm P hl)
  rw [Finset.card_map,Finset.card_insert_of_notMem (old_resource_exterior ha hm P hl).1] at hc
  exact hc

#print axioms projected_marked_external
#print axioms resource_at_rep
#print axioms old_resource_exterior
#print axioms resource_map_exact
#print axioms resource_growth_exact
end
end LovaszMin.ExactFiveGrowth
