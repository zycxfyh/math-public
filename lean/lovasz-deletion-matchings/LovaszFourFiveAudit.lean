import LovaszFourFiveComplement
namespace LovaszMin.FourFiveAudit
open Classical FourSmall FourSmallGeneral FourFiveComplement
noncomputable section

/- Native original statement: arbitrary vertices, four deletion sets of card <=1,
and the actual Mathlib Subgraph.IsMatching relation. -/
theorem matching_order_five_at_most_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (Z : Fin 4 → Finset V)
    (hn : Fintype.card V = 5) (hZ : ∀ i, (Z i).card ≤ 1)
    (ha : ∀ i, ∃ M : G.Subgraph, M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b, G.Adj a b → ∃ i,
      ¬ ∃ M : (nativeRemove G a b).Subgraph,
        M.verts = (↑(Z i) : Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ 2 := by
  classical
  let e := (Fintype.equivFin V).trans (finCongr hn)
  let ds : Fin 4 → Option (Fin 5) := fun i =>
    Classical.choose (smallDeletion e (Z i) (hZ i))
  have hd : ∀ i v, v ∈ Z i ↔ ds i = some (e v) :=
    fun i => Classical.choose_spec (smallDeletion e (Z i) (hZ i))
  have hag : AdmissibleT (encode e G) ds := by
    intro i
    exact (pairing_transport e G (Z i) (ds i) (hd i)).mp
      ((nativePerfect_iff_subgraphMatching G (Z i)).mpr (ha i))
  have hmg : MinimalT (encode e G) ds := by
    intro u v he
    obtain ⟨i,hi⟩ := hm (e.symm u) (e.symm v) ((encode_adj e G u v).mp he)
    refine ⟨i,?_⟩
    intro hp
    apply hi
    apply (nativePerfect_iff_subgraphMatching _ _).mp
    apply (pairing_transport e (nativeRemove G (e.symm u) (e.symm v))
      (Z i) (ds i) (hd i)).mpr
    simpa [encode_remove] using hp
  have hs := five_high_at_most_two (encode e G) ds hag hmg
  change (Finset.univ.filter (fun v=>3≤degree (encode e G) v)).card ≤2 at hs
  let X : Finset V := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  let Y : Finset (Fin 5) :=
    Finset.univ.filter (fun w => 3 ≤ degree (encode e G) w)
  have hdegree (v : V) : degree (encode e G) (e v) = G.degree v := by
    simpa [nativeDegree_eq_mathlib] using degree_transport e G v
  have hmap : X.map e.toEmbedding = Y := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hw
      have hv' : 3 ≤ G.degree v := (Finset.mem_filter.mp hv).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have he' : e v = w := he
      change 3 ≤ degree (encode e G) w
      rw [← he',hdegree v]
      exact hv'
    · intro hw
      have hw' : 3 ≤ degree (encode e G) w := (Finset.mem_filter.mp hw).2
      have hv' : 3 ≤ G.degree (e.symm w) := by
        have hh := hdegree (e.symm w)
        rw [e.apply_symm_apply] at hh
        rw [← hh]
        exact hw'
      exact Finset.mem_map.mpr ⟨e.symm w,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩,e.apply_symm_apply w⟩
  have hc : X.card = Y.card := by
    have hh := congrArg Finset.card hmap
    simpa only [Finset.card_map] using hh
  change X.card ≤ 2
  rw [hc]
  exact hs

def pathAdj (u v : Fin 5) : Bool :=
  decide (u.val+1=v.val ∨ v.val+1=u.val)
def pathGraph : Graph 5 := ⟨pathAdj,by decide +kernel,by decide +kernel⟩
def pathTests (i : Fin 4) : Option (Fin 5) :=
  if i=0 then some 0 else if i=1 then some 4 else some 0
def pathMate (i : Fin 4) (v : Fin 5) : Fin 5 :=
  if i=1 then if v=0 then 1 else if v=1 then 0 else if v=2 then 3 else if v=3 then 2 else 4
  else if v=0 then 0 else if v=1 then 2 else if v=2 then 1 else if v=3 then 4 else 3
theorem path_admissible : AdmissibleT pathGraph pathTests := by
  intro i
  refine ⟨pathMate i,?_⟩
  constructor
  · revert i
    decide +kernel
  · revert i
    decide +kernel

theorem path_minimal : MinimalT pathGraph pathTests := by
  intro a b he
  have hx : ∃ i : Fin 4, ∃ v : Fin 5, pathTests i ≠ some v ∧
      ∀ w : Fin 5,pathTests i ≠ some w → (removeEdge pathGraph a b).adj v w=false := by
    revert a b
    decide +kernel
  obtain ⟨i,v,hv,hgone⟩ := hx
  refine ⟨i,?_⟩
  rintro ⟨m,hm⟩
  have h := (hm.2 v hv).2.2
  rw [hgone _ (hm.2 v hv).1] at h
  contradiction

theorem path_repeated_test_positive :
    AdmissibleT pathGraph pathTests ∧ MinimalT pathGraph pathTests ∧
      (High pathGraph).card≤2 :=
  ⟨path_admissible,path_minimal,five_high_at_most_two _ _ path_admissible path_minimal⟩

theorem five_high_negative :
    ¬MinimalT controlGraph (fun _ : Fin 4=>some 4) := by
  intro hm
  have h := five_high_at_most_two controlGraph _ control_repeated_admissible hm
  have hc : (High controlGraph).card=5 := by
    classical
    have he : High controlGraph=Finset.univ := by
      ext v
      simp [High]
      revert v
      decide +kernel
    simp [he]
  omega

#check matching_order_five_at_most_two
#print axioms matching_order_five_at_most_two
#print axioms path_repeated_test_positive
#print axioms five_high_negative
end
end LovaszMin.FourFiveAudit
