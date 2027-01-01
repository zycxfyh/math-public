/- Merge two adjacent path endpoints in an actual literal path cover.
   This is the standard elementary undirected path-cover argument;
   independently authored proof, no borrowed prior proof code. -/
import FCWOW40PathFamily

namespace FCWOW40PathCoverMerge
open SimpleGraph Finset FCWOW40Ambient FCWOW40PathFamily
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem literal_path_cover_upper {P : Finset (Finset V)}
    (hP : IsPathCoverLiteral G P) : pathCoverNumber G≤P.card :=
  Nat.sInf_le ⟨P,rfl,hP⟩

theorem minimum_cover_exists (G : SimpleGraph V) :
    ∃ P : Finset (Finset V), IsPathCoverLiteral G P ∧ P.card=pathCoverNumber G := by
  let S : Fin 0 → Finset V := fun i => Fin.elim0 i
  obtain ⟨P,hP,_⟩ := complete_disjoint_paths G S
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  let C : Set Nat := {k | ∃ Q : Finset (Finset V), Q.card=k ∧ IsPathCoverLiteral G Q}
  have hC : C.Nonempty := ⟨P.card,P,rfl,hP⟩
  obtain ⟨Q,hq,hQC⟩ := Nat.sInf_mem hC
  exact ⟨Q,hQC,hq⟩

/-- One real edge and all remaining singletons give p+1≤n. -/
theorem path_cover_succ_le_order_of_edge {u v : V} (h : G.Adj u v) :
    pathCoverNumber G+1≤Fintype.card V := by
  let S : Fin 1 → Finset V := fun _ => h.toWalk.support.toFinset
  have hS : ∀ i, (S i).card=2 := by
    intro i
    simp [S,h.ne]
  obtain ⟨P,hP,hbound⟩ := complete_disjoint_paths G S
    (fun i j hn => (hn (Subsingleton.elim i j)).elim)
    (fun i => ⟨u,v,h.toWalk,Walk.IsPath.mk' (by simp [h.ne]),rfl⟩)
  have hs : (∑ i : Fin 1, (S i).card)=2 := by simp [hS]
  rw [hs,Fintype.card_fin] at hbound
  have hp := literal_path_cover_upper hP
  omega

/-- Replace two disjoint actual path blocks by their concatenation
    through an actual endpoint edge. The cover is strictly smaller. -/
theorem merge_cover_endpoints {P : Finset (Finset V)} (hP : IsPathCoverLiteral G P)
    {A B : Finset V} (hA : A∈P) (hB : B∈P) (hne : A≠B)
    {a b c d : V} (p : G.Walk a b) (q : G.Walk c d)
    (hp : p.IsPath) (hq : q.IsPath)
    (ha : A=p.support.toFinset) (hb : B=q.support.toFinset)
    (hjoin : G.Adj b c) :
    ∃ Q : Finset (Finset V), IsPathCoverLiteral G Q ∧ Q.card<P.card := by
  have hAB := hP.1 A hA B hB hne
  have hdis : p.support.Disjoint q.support := by
    rw [List.disjoint_left]
    intro z hz hz'
    exact (Finset.disjoint_left.mp hAB)
      (by rw [ha]; exact List.mem_toFinset.mpr hz)
      (by rw [hb]; exact List.mem_toFinset.mpr hz')
  have hn : b∉q.support := (List.disjoint_left.mp hdis) p.end_mem_support
  have hq' : (Walk.cons hjoin q).IsPath := (Walk.cons_isPath_iff hjoin q).mpr ⟨hq,hn⟩
  let w := p.append (Walk.cons hjoin q)
  have hw : w.IsPath := (Walk.isPath_append _ _).mpr
    ⟨hp,hq'.tail,by simpa only [Walk.support_cons,List.tail_cons] using hdis⟩
  have hws : A∪B=w.support.toFinset := by
    ext z
    simp only [w,ha,hb,mem_union,List.mem_toFinset,Walk.support_append,
      Walk.support_cons,List.tail_cons,List.mem_append]
  let R := (P.erase A).erase B
  let Q := insert (A∪B) R
  have hR : ∀ C∈R, C∈P ∧ C≠A ∧ C≠B := by
    intro C hC
    have h1 := mem_erase.mp hC
    have h2 := mem_erase.mp h1.2
    exact ⟨h2.2,h2.1,h1.1⟩
  have hUR : ∀ C∈R, Disjoint (A∪B) C := by
    intro C hC
    have hc := hR C hC
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases mem_union.mp hz with hzA|hzB
    · exact (Finset.disjoint_left.mp (hP.1 A hA C hc.1 hc.2.1.symm)) hzA hz'
    · exact (Finset.disjoint_left.mp (hP.1 B hB C hc.1 hc.2.2.symm)) hzB hz'
  have hQ : IsPathCoverLiteral G Q := by
    refine ⟨?_,?_,?_⟩
    · intro C hC D hD hnCD
      rcases mem_insert.mp hC with rfl|hC <;> rcases mem_insert.mp hD with rfl|hD
      · exact (hnCD rfl).elim
      · exact hUR D hD
      · exact (hUR C hC).symm
      · exact hP.1 C (hR C hC).1 D (hR D hD).1 hnCD
    · intro z hz
      obtain ⟨C,hC,hzC⟩ := mem_biUnion.mp (hP.2.1 hz)
      by_cases hCA : C=A
      · exact mem_biUnion.mpr ⟨A∪B,mem_insert_self _ _,mem_union.mpr (Or.inl (hCA ▸ hzC))⟩
      · by_cases hCB : C=B
        · exact mem_biUnion.mpr ⟨A∪B,mem_insert_self _ _,mem_union.mpr (Or.inr (hCB ▸ hzC))⟩
        · have hCR : C∈R := mem_erase.mpr ⟨hCB,mem_erase.mpr ⟨hCA,hC⟩⟩
          exact mem_biUnion.mpr ⟨C,mem_insert_of_mem hCR,hzC⟩
    · intro C hC
      rcases mem_insert.mp hC with rfl|hC
      · exact ⟨a,d,w,hw,hws⟩
      · exact hP.2.2 C (hR C hC).1
  have h1 := Finset.card_erase_add_one hA
  have hB' : B∈P.erase A := mem_erase.mpr ⟨hne.symm,hB⟩
  have h2 : R.card+1=(P.erase A).card := Finset.card_erase_add_one hB'
  have h3 : Q.card≤R.card+1 := Finset.card_insert_le _ _
  exact ⟨Q,hQ,by omega⟩

/-- Distinct blocks of a minimum cover cannot be joined at endpoints. -/
theorem minimum_cross_endpoint {P : Finset (Finset V)} (hP : IsPathCoverLiteral G P)
    (hcard : P.card=pathCoverNumber G)
    {A B : Finset V} (hA : A∈P) (hB : B∈P) (hne : A≠B)
    {a b c d : V} (p : G.Walk a b) (q : G.Walk c d)
    (hp : p.IsPath) (hq : q.IsPath)
    (ha : A=p.support.toFinset) (hb : B=q.support.toFinset) :
    ¬G.Adj b c := by
  intro h
  obtain ⟨Q,hQ,hlt⟩ := merge_cover_endpoints hP hA hB hne p q hp hq ha hb h
  have hh := literal_path_cover_upper hQ
  omega

end FCWOW40PathCoverMerge
