import MatchWeightPotential
namespace MatchingCount.WeightedLower
open DenseLeaf

def fixesState {m : Nat} (e : Equiv.Perm (Key m)) (cs : State m) : Prop :=
  ∀ c∈cs, c.1≠c.2 → e c.1=c.1 ∧ e c.2=c.2

theorem top_relabel {m : Nat} (p : Order m) (k : Key m) (e : Equiv.Perm (Key m)) :
    top (p ∘ e.symm) k=(top p k).map e.toEmbedding := by
  ext y
  simp only [top,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,Finset.mem_map]
  constructor
  · intro h
    exact ⟨e.symm y,h,e.apply_symm_apply y⟩
  · rintro ⟨x,h,he⟩
    change e x=y at he
    simpa [← he] using h

theorem map_mem_at {m : Nat} (B : Finset (Key m)) (e : Equiv.Perm (Key m)) (x : Key m) :
    e x∈B.map e.toEmbedding ↔ x∈B := by simp

theorem map_feasible {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m)) (cs : State m)
    (e : Equiv.Perm (Key m)) (hp : PairPreserving e.symm) (he:fixesState e cs)
    (hf:feasible k r B cs) : feasible k r (B.map e.toEmbedding) cs := by
  obtain ⟨p,hp',hs⟩:=hf
  have hlegal:=legal_transport e.symm.injective (Or.inr hp) hp'.1
  refine ⟨p ∘ e.symm,⟨hlegal,by rw [top_relabel,hp'.2]⟩,?_⟩
  intro c hc
  have hne:c.1≠c.2:=fun H=>(lt_irrefl _) (H ▸ hs c hc)
  have H:=he c hc hne
  have h1:e.symm c.1=c.1:=e.injective (by rw [e.apply_symm_apply,H.1])
  have h2:e.symm c.2=c.2:=e.injective (by rw [e.apply_symm_apply,H.2])
  simpa [Function.comp_def,h1,h2] using hs c hc

theorem fixes_symm {m : Nat} (e : Equiv.Perm (Key m)) (cs : State m)
    (he:fixesState e cs) : fixesState e.symm cs := by
  intro c hc hn
  have H:=he c hc hn
  exact ⟨e.injective (by rw [e.apply_symm_apply,H.1]),
    e.injective (by rw [e.apply_symm_apply,H.2])⟩

theorem map_feasible_iff {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m)) (cs : State m)
    (e : Equiv.Perm (Key m)) (hp : PairPreserving e) (hp' : PairPreserving e.symm)
    (he:fixesState e cs) : feasible k r (B.map e.toEmbedding) cs ↔ feasible k r B cs := by
  constructor
  · intro h
    have H:=map_feasible k r (B.map e.toEmbedding) cs e.symm hp (fixes_symm e cs he) h
    simpa [Finset.map_map] using H
  · exact map_feasible k r B cs e hp' he

theorem map_legalSets {m : Nat} (k : Key m) (r : Nat) (B : Finset (Key m))
    (e : Equiv.Perm (Key m)) (hp:PairPreserving e.symm)
    (hB:B∈legalSets k r) : B.map e.toEmbedding∈legalSets k r := by
  obtain ⟨hB,hr⟩:=Finset.mem_filter.mp hB
  have hcard: B.card=k.val+1:=(Finset.mem_powersetCard.mp hB).2
  obtain ⟨p,hp'⟩:=family_realize B k r hcard hr
  have hF:=map_feasible k r B [] e hp (by simp [fixesState]) ⟨p,hp',by simp [Respects]⟩
  obtain ⟨q,hq,_⟩:=hF
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simpa using hcard⟩,?_⟩
  rw [← hq.2,← pairCount_top]
  exact hq.1.2

theorem map_reps {m : Nat} (B : Finset (Key m)) (cs : State m) (e : Equiv.Perm (Key m))
    (he:fixesState e cs) (x : Key m) :
    reps (B.map e.toEmbedding) cs (e x)=e (reps B cs x) := by
  induction cs generalizing x with
  | nil => simp [reps]
  | cons c cs ih =>
    have he':fixesState e cs:=fun z hz hn=>he z (by simp [hz]) hn
    by_cases hn:c.1=c.2
    · have H1:reps B (c::cs)=reps B cs:=by
        funext z
        by_cases h:c.1∈B ∧ c.2∈B
        · simp [reps,h,merge_same _ _ _ (congrArg (reps B cs) hn)]
        · simp [reps,h]
      have H2:reps (B.map e.toEmbedding) (c::cs)=reps (B.map e.toEmbedding) cs:=by
        funext z
        by_cases h:c.1∈B.map e.toEmbedding ∧ c.2∈B.map e.toEmbedding
        · rw [reps,if_pos h,merge_same _ _ _ (congrArg (reps (B.map e.toEmbedding) cs) hn)]
        · rw [reps,if_neg h]
      rw [H1,H2]
      exact ih he' x
    · have H:=he c (by simp) hn
      have h1:c.1∈B.map e.toEmbedding ↔ c.1∈B:=by simpa only [H.1] using map_mem_at B e c.1
      have h2:c.2∈B.map e.toEmbedding ↔ c.2∈B:=by simpa only [H.2] using map_mem_at B e c.2
      have hx:=ih he' x
      have ha:=ih he' c.1
      have hb:=ih he' c.2
      rw [H.1] at ha
      rw [H.2] at hb
      by_cases h:c.1∈B ∧ c.2∈B
      · have h':c.1∈B.map e.toEmbedding ∧ c.2∈B.map e.toEmbedding:=⟨h1.mpr h.1,h2.mpr h.2⟩
        rw [reps,reps,if_pos h,if_pos h']
        simp only [mergeRep,hx,ha,hb,Equiv.apply_eq_iff_eq]
        split <;> rfl
      · have h':¬(c.1∈B.map e.toEmbedding ∧ c.2∈B.map e.toEmbedding):=fun h'=>h ⟨h1.mp h'.1,h2.mp h'.2⟩
        rw [reps,reps,if_neg h,if_neg h']
        exact hx

theorem map_components {m : Nat} (B : Finset (Key m)) (cs : State m)
    (e : Equiv.Perm (Key m)) (he:fixesState e cs) :
    components (B.map e.toEmbedding) cs=components B cs := by
  unfold components
  have H : (B.map e.toEmbedding).image (reps (B.map e.toEmbedding) cs) =
      (B.image (reps B cs)).map e.toEmbedding := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,hz⟩:=Finset.mem_image.mp hz
      obtain ⟨x,hx,hxy⟩:=Finset.mem_map.mp hy
      change e x=y at hxy
      subst y
      rw [map_reps B cs e he] at hz
      exact Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,hz⟩
    · intro hz
      obtain ⟨y,hy,hz⟩:=Finset.mem_map.mp hz
      obtain ⟨x,hx,hxy⟩:=Finset.mem_image.mp hy
      subst y
      refine Finset.mem_image.mpr ⟨e x,Finset.mem_map.mpr ⟨x,hx,rfl⟩,?_⟩
      rw [map_reps B cs e he]
      exact hz
  rw [H,Finset.card_map]

theorem map_value {m : Nat} (k : Key m) (r : Nat) (cs : State m) (B : Finset (Key m))
    (e : Equiv.Perm (Key m)) (hp : PairPreserving e) (hp' : PairPreserving e.symm)
    (he:fixesState e cs) : value k r (B.map e.toEmbedding) cs=value k r B cs := by
  classical
  have H:=map_feasible_iff k r B cs e hp hp' he
  have HW:weight (B.map e.toEmbedding) cs=weight B cs:=by simp [weight,map_components B cs e he]
  by_cases h:feasible k r B cs
  · simp [value,h,H.mpr h,HW]
  · have h':¬feasible k r (B.map e.toEmbedding) cs:=fun h'=>h (H.mp h')
    simp [value,h,h']

#print axioms map_feasible_iff
#print axioms map_components
#print axioms map_value
end MatchingCount.WeightedLower

