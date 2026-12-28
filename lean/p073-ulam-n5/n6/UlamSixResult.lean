import UlamSixProof43
import UlamSixCovers
namespace UlamSix
open UlamFive
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem root_verified : GoalBound 23 adjacent coverSets [0] rootP := sixg0

theorem original_catalogue_complete (F : Finset Perm6)
    (hsize : 24 ≤ F.card) (hF : Anticode F) (hnc : ¬ InCylinder F) (hnb : ¬ InRadiusOne F) :
    ∃ (p : Perm6) (j : Fin 16), F.map (Relabel p).toEmbedding = nativeRow j := by
  have he : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp⟩ := he
  let E := (Relabel p).trans allPerms.symm
  let C := F.map E.toEmbedding
  have hCsize : 24 ≤ C.card := by simpa [C] using hsize
  have hrefl : Relabel p p = allPerms 0 := by
    rw [zero_perm]
    apply Equiv.ext
    intro x
    simp [Relabel]
  have hC0 : (0 : Global) ∈ C := by
    apply Finset.mem_map.mpr
    refine ⟨p,hp,?_⟩
    change allPerms.symm (Relabel p p) = 0
    rw [hrefl,allPerms.symm_apply_apply]
  have hRoot : ∀ a ∈ C, a ∈ rootVertices := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ha
    apply (root_exact (E q)).mpr
    have hnear : Near4 p q := by
      by_cases h : p=q
      · rw [← h]; exact near4_reflexive p
      · exact (near4_lcs p q).mpr (hF p hp q hq h)
    have h := near4_relabel p p q hnear
    rw [hrefl] at h
    simpa [E] using h
  have hC : Clique adjacent C := by
    intro a ha b hb hab
    have hra := hRoot a ha
    have hrb := hRoot b hb
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_map.mp hb
    have hqr : q ≠ r := fun e => hab (congrArg E e)
    apply (adjacent_exact _ _ hra hrb).mpr
    refine ⟨hab,?_⟩
    simpa [E] using near4_relabel p q r ((near4_lcs q r).mpr (hF q hq r hr hqr))
  have hP : ∀ a ∈ C, a ∈ ([0] : List Global) ∨ a ∈ rootP := by
    intro a ha
    by_cases h : a=0
    · left; simp [h]
    · right; exact (rootP_exact a).mpr ⟨h,hRoot a ha⟩
  rcases root_verified C hC (by intro v hv; simp at hv; simpa [hv] using hC0) hP with h|⟨i,hi⟩
  · omega
  have hidx : i<57 := by
    by_contra hh
    have hn : coverSets[i]? = none := List.getElem?_eq_none (by simpa [cover_length] using Nat.le_of_not_gt hh)
    have hh := hi 0 hC0
    simp [hn] at hh
  rcases spread_cover ⟨i,hidx⟩ with ⟨j,hj⟩|⟨j,hj⟩|⟨j,hj⟩
  · apply False.elim
    apply hnc
    let t := quadAt j
    refine ⟨p.symm t.1,p.symm t.2.1,p.symm t.2.2.1,p.symm t.2.2.2,?_⟩
    intro q hq
    have hmem : E q ∈ C := Finset.mem_map.mpr ⟨q,hq,rfl⟩
    have ht : Before4 (allPerms (E q)) t.1 t.2.1 t.2.2.1 t.2.2.2 :=
       cylinder_member j (E q) (by simpa [hj] using hi (E q) hmem)
    simpa [E,Relabel,Before4] using ht
  · apply False.elim
    apply hnb
    let center := allPerms (centerAt j)
    refine ⟨Relabel p.symm center,?_⟩
    intro q hq
    have hmem : E q ∈ C := Finset.mem_map.mpr ⟨q,hq,rfl⟩
    have ht : Near5 (allPerms (E q)) center :=
      ball_member j (E q) (by simpa [hj] using hi (E q) hmem)
    have hn : Near5 (Relabel p q) center := by simpa [E] using ht
    have hn' := near5_relabel p.symm _ _ hn
    have hh : Relabel p.symm (Relabel p q) = q := by
      apply Equiv.ext
      intro x
      simp [Relabel]
    rw [hh] at hn'
    exact (near5_lcs _ _).mp hn'
  · have hsub : C ⊆ (catAt j).toFinset := by
      intro v hv
      exact List.mem_toFinset.mpr (by simpa [hj] using hi v hv)
    have hEq : C = (catAt j).toFinset := Finset.eq_of_subset_of_card_le hsub (by rw [cat_card]; exact hCsize)
    refine ⟨p,j,?_⟩
    have hm := congrArg (fun S : Finset Global => S.map allPerms.toEmbedding) hEq
    have hE : E.toEmbedding.trans allPerms.toEmbedding=(Relabel p).toEmbedding := by
      apply Function.Embedding.ext
      intro q
      change allPerms (allPerms.symm (Relabel p q))=Relabel p q
      simp
    change (F.map E.toEmbedding).map allPerms.toEmbedding=nativeRow j at hm
    rw [Finset.map_map,hE] at hm
    exact hm

theorem original_nonlifted_upper (F : Finset Perm6)
    (hF : Anticode F) (hnc : ¬ InCylinder F) (hnb : ¬ InRadiusOne F) : F.card ≤24 := by
  by_cases h : 24 ≤ F.card
  · obtain ⟨p,j,hj⟩ := original_catalogue_complete F h hF hnc hnb
    have hh := congrArg Finset.card hj
    simpa [nativeRow_card] using (le_of_eq hh)
  · omega
end UlamSix

