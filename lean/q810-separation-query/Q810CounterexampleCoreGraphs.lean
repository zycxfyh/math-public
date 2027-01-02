import Q810CounterexampleAttachmentModel
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Q810.Counterexample
open SimpleGraph Finset
open scoped BigOperators

def pathCoreG : SimpleGraph (Fin 4) :=
  SimpleGraph.edge 0 1 ⊔ SimpleGraph.edge 1 2 ⊔ SimpleGraph.edge 2 3

def pathCoreH : SimpleGraph (Fin 4) :=
  SimpleGraph.edge 0 2 ⊔ SimpleGraph.edge 2 1 ⊔ SimpleGraph.edge 1 3

instance : DecidableRel pathCoreG.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.edge (0:Fin 4) 1 ⊔
    SimpleGraph.edge 1 2 ⊔ SimpleGraph.edge 2 3).Adj)
instance : DecidableRel pathCoreH.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.edge (0:Fin 4) 2 ⊔
    SimpleGraph.edge 2 1 ⊔ SimpleGraph.edge 1 3).Adj)

def pathCoreToggle (i j : Fin 4) : SimpleGraph (Fin 4) :=
  (pathCoreG \ SimpleGraph.edge i j) ⊔ (SimpleGraph.edge i j \ pathCoreG)

instance (i j : Fin 4) : DecidableRel (pathCoreToggle i j).Adj :=
  inferInstanceAs (DecidableRel ((pathCoreG \ SimpleGraph.edge i j) ⊔
    (SimpleGraph.edge i j \ pathCoreG)).Adj)

theorem pathCoreToggle_eq (i j : Fin 4) :
    pathCoreToggle i j = Q810.edgeToggle pathCoreG i j := by
  classical
  ext a b
  have he : (SimpleGraph.edge i j).Adj a b → (pathCoreG.Adj a b ↔ pathCoreG.Adj i j) := by
    intro h
    rcases (SimpleGraph.edge_adj _ _ _ _).mp h with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
    · rfl
    · exact ⟨fun h=>h.symm,fun h=>h.symm⟩
  by_cases h : pathCoreG.Adj i j <;>
    simp only [pathCoreToggle,Q810.edgeToggle,h,if_true,if_false,
      SimpleGraph.sup_adj,SimpleGraph.sdiff_adj]
  · by_cases e : (SimpleGraph.edge i j).Adj a b
    · have hg := (he e).mpr h
      simp [e,hg]
    · simp [e]
  · by_cases e : (SimpleGraph.edge i j).Adj a b
    · have hg : ¬pathCoreG.Adj a b := fun hh=>h ((he e).mp hh)
      simp [e,hg]
    · simp [e]

theorem graphG_lifted {n : ℕ} (Y : CoverData n) :
    graphG Y = liftedCore Y pathCoreG := by
  classical
  ext x y
  simp only [graphG,liftedCore,pathCoreG,SimpleGraph.sup_adj]
  rw [SimpleGraph.map_adj']
  simp only [SimpleGraph.sup_adj,SimpleGraph.edge_adj]
  constructor
  · rintro (((h|h)|h)|h)
    · exact Or.inl h
    · apply Or.inr
      obtain ⟨h,hn⟩ := h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hn,0,1,Or.inl (Or.inl ⟨Or.inl ⟨rfl,rfl⟩,by decide⟩),by simp [rootLabel],by simp [rootLabel]⟩
      · exact ⟨hn,1,0,Or.inl (Or.inl ⟨Or.inr ⟨rfl,rfl⟩,by decide⟩),by simp [rootLabel],by simp [rootLabel]⟩
    · apply Or.inr
      obtain ⟨h,hn⟩ := h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hn,1,2,Or.inl (Or.inr ⟨Or.inl ⟨rfl,rfl⟩,by decide⟩),by simp [rootLabel],by simp [rootLabel]⟩
      · exact ⟨hn,2,1,Or.inl (Or.inr ⟨Or.inr ⟨rfl,rfl⟩,by decide⟩),by simp [rootLabel],by simp [rootLabel]⟩
    · apply Or.inr
      obtain ⟨h,hn⟩ := h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hn,2,3,Or.inr ⟨Or.inl ⟨rfl,rfl⟩,by decide⟩,by simp [rootLabel],by simp [rootLabel]⟩
      · exact ⟨hn,3,2,Or.inr ⟨Or.inr ⟨rfl,rfl⟩,by decide⟩,by simp [rootLabel],by simp [rootLabel]⟩
  · rintro (h|⟨hne,i,j,h,rfl,rfl⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases h with (⟨hi,_⟩|⟨hi,_⟩)|⟨hi,_⟩ <;>
        rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp_all [rootLabel]

theorem graphH_lifted {n : ℕ} (Y : CoverData n) :
    graphH Y = liftedCore Y pathCoreH := by
  classical
  ext x y
  simp only [graphH,liftedCore,pathCoreH,SimpleGraph.sup_adj]
  rw [SimpleGraph.map_adj']
  simp only [SimpleGraph.sup_adj,SimpleGraph.edge_adj]
  constructor
  · rintro (((h|h)|h)|h)
    · exact Or.inl h
    · apply Or.inr
      obtain ⟨h,hn⟩ := h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hn,0,2,Or.inl (Or.inl ⟨Or.inl ⟨rfl,rfl⟩,by decide⟩),by simp [rootLabel],by simp [rootLabel]⟩
      · exact ⟨hn,2,0,Or.inl (Or.inl ⟨Or.inr ⟨rfl,rfl⟩,by decide⟩),by simp [rootLabel],by simp [rootLabel]⟩
    · apply Or.inr
      obtain ⟨h,hn⟩ := h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hn,2,1,Or.inl (Or.inr ⟨Or.inl ⟨rfl,rfl⟩,by decide⟩),by simp [rootLabel],by simp [rootLabel]⟩
      · exact ⟨hn,1,2,Or.inl (Or.inr ⟨Or.inr ⟨rfl,rfl⟩,by decide⟩),by simp [rootLabel],by simp [rootLabel]⟩
    · apply Or.inr
      obtain ⟨h,hn⟩ := h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hn,1,3,Or.inr ⟨Or.inl ⟨rfl,rfl⟩,by decide⟩,by simp [rootLabel],by simp [rootLabel]⟩
      · exact ⟨hn,3,1,Or.inr ⟨Or.inr ⟨rfl,rfl⟩,by decide⟩,by simp [rootLabel],by simp [rootLabel]⟩
  · rintro (h|⟨hne,i,j,h,rfl,rfl⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases h with (⟨hi,_⟩|⟨hi,_⟩)|⟨hi,_⟩ <;>
        rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        simp_all [rootLabel]

theorem liftedCore_adj_root {n : ℕ} (Y : CoverData n) (Q : SimpleGraph (Fin 4))
    {i j : Fin 4} (hne : i ≠ j) :
    (liftedCore Y Q).Adj (rootLabel Y i) (rootLabel Y j) ↔ Q.Adj i j := by
  rw [liftedCore,SimpleGraph.sup_adj]
  constructor
  · rintro (ha|hq)
    · have h := attachments_adj_block Y ha
      simp only [block_root] at h
      exact (hne h).elim
    · obtain ⟨_,a,b,hab,ha,hb⟩ :=
        (SimpleGraph.map_adj' (rootLabel Y) Q _ _).mp hq
      simpa [rootLabel_inj Y ha,rootLabel_inj Y hb] using hab
  · intro h
    exact Or.inr ((SimpleGraph.map_adj' (rootLabel Y) Q _ _).mpr
      ⟨fun he=>hne (rootLabel_inj Y he),i,j,h,rfl,rfl⟩)

theorem liftedCore_edgeToggle {n : ℕ} (Y : CoverData n) (Q : SimpleGraph (Fin 4))
    {i j : Fin 4} (hne : i≠j) :
    Q810.edgeToggle (liftedCore Y Q) (rootLabel Y i) (rootLabel Y j) =
      liftedCore Y (Q810.edgeToggle Q i j) := by
  classical
  ext x y
  by_cases h : (x=rootLabel Y i ∧ y=rootLabel Y j) ∨
      (x=rootLabel Y j ∧ y=rootLabel Y i)
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [Q810.toggle_adj _ _ _ (fun e=>hne (rootLabel_inj Y e)),
        liftedCore_adj_root Y Q hne,liftedCore_adj_root Y _ hne,Q810.toggle_adj _ _ _ hne]
    · rw [SimpleGraph.adj_comm (G:=Q810.edgeToggle (liftedCore Y Q) _ _),
        SimpleGraph.adj_comm (G:=liftedCore Y (Q810.edgeToggle Q i j))]
      rw [Q810.toggle_adj _ _ _ (fun e=>hne (rootLabel_inj Y e)),
        liftedCore_adj_root Y Q hne,liftedCore_adj_root Y _ hne,Q810.toggle_adj _ _ _ hne]
  · rw [Q810.toggle_other _ _ _ _ _ h]
    simp only [liftedCore,SimpleGraph.sup_adj,SimpleGraph.map_adj']
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨hn,a,b,hab,ha,hb⟩
      refine ⟨hn,a,b,(Q810.toggle_other Q i j a b ?_).mpr hab,ha,hb⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact h (Or.inl ⟨ha.symm,hb.symm⟩)
      · exact h (Or.inr ⟨ha.symm,hb.symm⟩)
    · rintro ⟨hn,a,b,hab,ha,hb⟩
      refine ⟨hn,a,b,(Q810.toggle_other Q i j a b ?_).mp hab,ha,hb⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact h (Or.inl ⟨ha.symm,hb.symm⟩)
      · exact h (Or.inr ⟨ha.symm,hb.symm⟩)

theorem mem_core_iff {n : ℕ} (Y : CoverData n) (x : Label n) :
    x∈core Y ↔ ∃ i : Fin 4, x=rootLabel Y i := by
  classical
  simp only [core,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by simp [rootLabel]⟩
    · exact ⟨1,by simp [rootLabel]⟩
    · exact ⟨2,by simp [rootLabel]⟩
    · exact ⟨3,by simp [rootLabel]⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [rootLabel]

theorem graphG_ne_graphH {n : ℕ} (Y : CoverData n) : graphG Y ≠ graphH Y := by
  rw [graphG_lifted,graphH_lifted]
  intro h
  have hh := congrArg (fun Q : SimpleGraph (Label n) => Q.Adj (rootLabel Y 0) (rootLabel Y 1)) h
  rw [propext (liftedCore_adj_root Y pathCoreG (by decide : (0:Fin 4)≠1)),
    propext (liftedCore_adj_root Y pathCoreH (by decide : (0:Fin 4)≠1))] at hh
  have hg : pathCoreG.Adj 0 1 := by simp [pathCoreG,SimpleGraph.sup_adj,SimpleGraph.edge_adj]
  have hh' : ¬pathCoreH.Adj 0 1 := by simp [pathCoreH,SimpleGraph.sup_adj,SimpleGraph.edge_adj]
  exact hh' (hh ▸ hg)

#print axioms graphG_lifted
#print axioms graphH_lifted
#print axioms liftedCore_edgeToggle
#print axioms graphG_ne_graphH
end Q810.Counterexample
