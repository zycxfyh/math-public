import UlamClassProof12
namespace UlamFive
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def row (j : Fin 27) : List Vertex := catalogue[j.val]?.getD []
theorem row_card : ∀ j : Fin 27, (row j).toFinset.card = 18 := by decide
theorem aug_length : augCovers.length = 37 := by decide
theorem aug_cover_members : ∀ (i : Fin 37) (v : Vertex),
   some v ∈ augCovers[i.val]?.getD [] ↔ v ∈ coverSets[i.val]?.getD [] := by decide
theorem spread_cover : ∀ i : Fin 37,
    (∃ j : Fin 10, coverSets[i.val]?.getD [] = cylinders[j.val]?.getD []) ∨
    (∃ j : Fin 27, coverSets[i.val]?.getD [] = row j) := by decide

theorem root_classified : Goal augAdj augCovers [none,some 0] augRootP := cg0

def someEmb : Vertex ↪ Option Vertex := ⟨some,fun _ _ h => Option.some.inj h⟩

theorem indexed_classify (C : Finset Vertex)
    (hcard : C.card = 18) (hc : Clique adjacent C) (h0 : (0 : Vertex) ∈ C)
    (hn : ∀ i : Fin 10, ¬ ∀ v ∈ C, v ∈ cylinders[i.val]?.getD []) :
    ∃ j : Fin 27, C = (row j).toFinset := by
  let D := insert none (C.map someEmb)
  have hDnone : (none : Option Vertex) ∈ D := by simp [D]
  have hDsome (a : Vertex) : some a ∈ D ↔ a ∈ C := by
    simp only [D, Finset.mem_insert, Option.some_ne_none, false_or, Finset.mem_map]
    change (∃ a_1 ∈ C, some a_1 = some a) ↔ a ∈ C
    simp
  have hDcard : D.card = 19 := by
    have hn : (none : Option Vertex) ∉ C.map someEmb := by simp [someEmb]
    simp [D,Finset.card_insert_of_notMem hn,hcard]
  have hD : Clique augAdj D := by
    intro a ha b hb hab
    cases a with
    | none => cases b with
      | none => exact False.elim (hab rfl)
      | some b => rfl
    | some a => cases b with
      | none => rfl
      | some b =>
        exact hc a ((hDsome a).mp ha) b ((hDsome b).mp hb) (fun e => hab (congrArg some e))
  have hr : ∀ v ∈ ([none,some 0] : List (Option Vertex)), v ∈ D := by
    intro v hv
    simp at hv
    rcases hv with h|h
    · simpa [h] using hDnone
    · simpa [h,hDsome] using h0
  have hp : ∀ v ∈ D, v ∈ ([none,some 0] : List (Option Vertex)) ∨ v ∈ augRootP := by
    intro v hv
    cases v with
    | none => simp
    | some a =>
      by_cases ha0 : a = 0
      · left; simp [ha0]
      · right
        simp [augRootP]
        apply (rootP_exact a).mpr
        exact hc 0 h0 a ((hDsome a).mp hv) (Ne.symm ha0)
  rcases root_classified D hD hr hp with h|⟨i,hi⟩
  · omega
  have hidx : i < 37 := by
    by_contra h
    have hnone : augCovers[i]? = none := List.getElem?_eq_none (by simpa [aug_length] using Nat.le_of_not_gt h)
    have hh := hi none hDnone
    simp [hnone] at hh
  have hcover : ∀ v ∈ C, v ∈ coverSets[i]?.getD [] := by
    intro v hv
    exact (aug_cover_members ⟨i,hidx⟩ v).mp (hi (some v) ((hDsome v).mpr hv))
  rcases spread_cover ⟨i,hidx⟩ with ⟨j,hj⟩|⟨j,hj⟩
  · exact False.elim (hn j (by intro v hv; simpa [hj] using hcover v hv))
  · refine ⟨j,Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro v hv
      exact List.mem_toFinset.mpr (by simpa [hj] using hcover v hv)
    · rw [row_card,hcard]

noncomputable def nativeRow (j : Fin 27) : Finset (Equiv.Perm (Fin 5)) :=
  (row j).toFinset.map allPerms.toEmbedding

theorem original_catalogue_complete (F : Finset (Equiv.Perm (Fin 5)))
    (hcard : F.card = 18) (hF : Anticode F) (hn : ¬ InCylinder F) :
    ∃ (p : Equiv.Perm (Fin 5)) (j : Fin 27),
      F.map (Relabel p).toEmbedding = nativeRow j := by
  have he : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := he
  let E := (Relabel p).trans allPerms.symm
  let C := F.map E.toEmbedding
  have hCcard : C.card = 18 := by simpa [C] using hcard
  have hC0 : (0 : Vertex) ∈ C := by
    apply Finset.mem_map.mpr
    refine ⟨p,hp,?_⟩
    apply allPerms.injective
    change allPerms (allPerms.symm (Relabel p p)) = allPerms 0
    rw [allPerms.apply_symm_apply,zero_perm]
    ext x
    simp [Relabel]
  have hC : Clique adjacent C := by
    intro a ha b hb hab
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hb
    have hqr : q ≠ r := fun e => hab (congrArg E e)
    apply (adj_exact _ _).mpr
    refine ⟨hab,(near_indices _ _).mp ?_⟩
    simpa [E] using near_relabel p q r ((near2_lcs q r).mpr (hF q hq r hr hqr))
  have hCn : ∀ i : Fin 10, ¬ ∀ v ∈ C, v ∈ cylinders[i.val]?.getD [] := by
    intro i hi
    apply hn
    let t := cylinderTriples[i.val]?.getD (0,0,0)
    refine ⟨p.symm t.1,p.symm t.2.1,p.symm t.2.2,?_⟩
    intro q hq
    have hmem : E q ∈ C := Finset.mem_map.mpr ⟨q,hq,rfl⟩
    have ht : Before3 (allPerms (E q)) t.1 t.2.1 t.2.2 :=
      cyl_member_order i (E q) (hi (E q) hmem)
    simpa [E,Relabel,Before3] using ht
  obtain ⟨j,hj⟩ := indexed_classify C hCcard hC hC0 hCn
  refine ⟨p,j,?_⟩
  have hm := congrArg (fun S : Finset Vertex => S.map allPerms.toEmbedding) hj
  have hE : E.toEmbedding.trans allPerms.toEmbedding = (Relabel p).toEmbedding := by
    apply Function.Embedding.ext
    intro x
    change allPerms (allPerms.symm (Relabel p x)) = Relabel p x
    simp
  change (F.map E.toEmbedding).map allPerms.toEmbedding = nativeRow j at hm
  rw [Finset.map_map,hE] at hm
  exact hm
end UlamFive





