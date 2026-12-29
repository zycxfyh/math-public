/- UNCOMPILED candidate. Restore the full original named graph from
its four leaf roots with degree-two neighbors; no assumed arm disjointness
or hidden graph normalization. -/
import LovaszThirteenArms
import LovaszBipartiteBasisFinal

namespace LovaszMin.ThirteenArmNormalize
open Classical ThirteenArms ThirteenArmCore BipartiteBasis
noncomputable section

/-- Degree two together with a known neighbor identifies a unique second
neighbor in the actual native adjacency relation. -/
theorem second_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V)
    (huv : G.Adj u v) (hd : nativeDegree G u=2) : ∃ a,Mid G u v a := by
  let F := Finset.univ.filter (G.Adj u)
  have hv : v∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv⟩
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show (F.erase v).card=1 by
    rw [Finset.card_erase_of_mem hv]; change nativeDegree G u-1=1; omega)
  have hane : a≠v := (Finset.mem_erase.mp (by rw [ha]; exact Finset.mem_singleton_self a)).1
  refine ⟨a,hane.symm,?_⟩
  intro x
  rw [←show x∈F ↔ G.Adj u x from by simp [F]]
  constructor
  · intro hx
    by_cases he:x=v
    · exact Or.inl he
    · have hm : x∈F.erase v := Finset.mem_erase.mpr ⟨he,hx⟩
      rw [ha,Finset.mem_singleton] at hm
      exact Or.inr hm
  · rintro (he|he)
    · exact he.symm ▸ hv
    · have hmem : a∈F.erase v := by rw [ha]; exact Finset.mem_singleton_self a
      exact he.symm ▸ (Finset.mem_erase.mp hmem).2

/-- Distinct third deletion root exists among four tests. -/
theorem third_index (i j : Fin 4) : ∃ k : Fin 4,k≠i ∧ k≠j := by
  have hs : ({i,j} : Finset (Fin 4)).card≤2 := Finset.card_insert_le _ _ |>.trans (by simp)
  have h : ((Finset.univ : Finset (Fin 4)) \ {i,j}).Nonempty := Finset.card_pos.mp (by
    simp [Finset.card_sdiff]; omega)
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by simpa using (Finset.mem_sdiff.mp hk).2⟩

/-- Every nondeleted marked leaf must be paired to its actual neighbor. -/
theorem leaf_forced {V : Type*} {G : SimpleGraph V} {root mate : Fin 4→V}
    (hinj : Function.Injective root) (hl : ∀ i,Leaf G (root i) (mate i))
    {i j : Fin 4} (hne : j≠i) {P : V→V→Prop} (hP : NativePairing G {root i} P) :
    P (root j) (mate j) := by
  obtain ⟨v,hv,_⟩ := hP.2.2 (root j) (by simpa using fun he=>hne (hinj he))
  have he := (hl j v).mp (hP.2.1 _ _ hv).2.2
  rwa [he] at hv

/-- Genuine local constraints implied by the marked leaf hypothesis.
The four neighbors are distinct, no root is a midpoint, and every
second midpoint neighbor belongs to the remaining five vertices. -/
theorem arms_disjoint {V : Type*} [Fintype V] (G : SimpleGraph V) (root mate : Fin 4→V)
    (hinj : Function.Injective root) (hl : ∀ i,Leaf G (root i) (mate i))
    (hm : ∀ i,nativeDegree G (mate i)=2)
    (ha : ∀ i,NativePerfect G {root i}) :
    ∃ attach : Fin 4→V,
      Function.Injective mate ∧ (∀ i j,root i≠mate j) ∧
      (∀ i,Mid G (mate i) (root i) (attach i)) ∧
      (∀ i j,attach i≠root j) ∧ (∀ i j,attach i≠mate j) := by
  have hdis (i j : Fin 4) : root i≠mate j := by
    intro he
    have hh := degree_leaf (hl i)
    rw [he,hm j] at hh
    omega
  have hmi : Function.Injective mate := by
    intro i j he
    by_contra hn
    obtain ⟨k,hki,hkj⟩ := third_index i j
    obtain ⟨P,hP⟩ := ha k
    have h1 := leaf_forced hinj hl hki.symm hP
    have h2 := leaf_forced hinj hl hkj.symm hP
    rw [he] at h1
    exact hn (hinj (pairing_unique hP (hP.1 _ _ h1) (hP.1 _ _ h2)))
  have hex (i : Fin 4) : ∃ a,Mid G (mate i) (root i) a :=
    second_neighbor G (mate i) (root i) ((hl i (mate i)).mpr rfl).symm (hm i)
  choose attach hat using hex
  have har (i j : Fin 4) : attach i≠root j := by
    intro he
    have he' := (hat i).1
    by_cases hij:i=j
    · subst j
      exact he' he.symm
    · have ha' : G.Adj (mate i) (attach i) := ((hat i).2 _).mpr (Or.inr rfl)
      rw [he] at ha'
      have hm := (hl j _).mp ha'.symm
      exact hij (hmi hm)
  have ham (i j : Fin 4) : attach i≠mate j := by
    intro he
    have hadj : G.Adj (mate i) (attach i) := ((hat i).2 _).mpr (Or.inr rfl)
    have hij : i≠j := by
      intro hh
      subst j
      exact G.loopless.irrefl _ (he ▸ hadj)
    obtain ⟨P,hP⟩ := ha i
    obtain ⟨v,hv,_⟩ := hP.2.2 (mate i) (by
      intro hh
      exact hdis i i ((by simpa using hh : mate i=root i).symm))
    have hvEdge := (hP.2.1 _ _ hv).2.2
    have hvA : v=attach i := by
      rcases ((hat i).2 v).mp hvEdge with hh|hh
      · exact False.elim ((hP.2.1 _ _ hv).2.1 (by simp [hh]))
      · exact hh
    rw [hvA,he] at hv
    have hz := leaf_forced hinj hl hij.symm hP
    have hEq := pairing_unique hP (hP.1 _ _ hv) (hP.1 _ _ hz)
    exact hdis j i hEq.symm
  exact ⟨attach,hmi,hdis,hat,har,ham⟩

abbrev Core {V : Type*} (root mate : Fin 4→V) := {v : V // ∀ i, v≠root i ∧ v≠mate i}

def coreGraph {V : Type*} (G : SimpleGraph V) (root mate : Fin 4→V) : SimpleGraph (Core root mate) :=
  G.comap Subtype.val

def coreAttach {V : Type*} {root mate attach : Fin 4→V}
    (har : ∀ i j,attach i≠root j) (ham : ∀ i j,attach i≠mate j) (i : Fin 4) : Core root mate :=
  ⟨attach i,fun j=>⟨har i j,ham i j⟩⟩

/-- The original labeling is decomposed by a native equivalence, not an
arbitrary chosen canonical graph. -/
def armEquiv {V : Type*} {root mate : Fin 4→V}
    (hri : Function.Injective root) (hmi : Function.Injective mate)
    (hdis : ∀ i j,root i≠mate j) : ArmV (Core root mate) ≃ V := by
  let f : ArmV (Core root mate)→V := fun v=>match v with
    | .inl c=>c.val
    | .inr (i,b)=>if b then root i else mate i
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (x|⟨i,b⟩) (y|⟨j,c⟩) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · cases c
      · exact False.elim ((x.property j).2 he)
      · exact False.elim ((x.property j).1 he)
    · cases b
      · exact False.elim ((y.property i).2 he.symm)
      · exact False.elim ((y.property i).1 he.symm)
    · cases b <;> cases c
      · exact congrArg Sum.inr (Prod.ext (hmi he) rfl)
      · exact False.elim (hdis j i he.symm)
      · exact False.elim (hdis i j he)
      · exact congrArg Sum.inr (Prod.ext (hri he) rfl)
  · intro v
    by_cases h : ∃ i,v=root i
    · obtain ⟨i,he⟩ := h
      exact ⟨leaf i,by simpa [f,leaf] using he.symm⟩
    by_cases hm : ∃ i,v=mate i
    · obtain ⟨i,he⟩ := hm
      exact ⟨mid i,by simpa [f,mid] using he.symm⟩
    exact ⟨.inl ⟨v,fun i=>⟨fun hi=>h ⟨i,hi⟩,fun hi=>hm ⟨i,hi⟩⟩⟩,rfl⟩

/-- Exact original graph isomorphism from the split vertex type. It
preserves the marked leaves (and the degree-two neighbors) pointwise. -/
def armIso {V : Type*} {G : SimpleGraph V} {root mate attach : Fin 4→V}
    (hri : Function.Injective root) (hmi : Function.Injective mate)
    (hdis : ∀ i j,root i≠mate j) (hl : ∀ i,Leaf G (root i) (mate i))
    (hm : ∀ i,Mid G (mate i) (root i) (attach i))
    (har : ∀ i j,attach i≠root j) (ham : ∀ i j,attach i≠mate j) :
    armGraph (coreGraph G root mate) (coreAttach har ham) ≃g G where
  toEquiv := armEquiv hri hmi hdis
  map_rel_iff' := by
    rintro (x|⟨i,b⟩) (y|⟨j,c⟩)
    · rfl
    · cases c
      · change G.Adj x.val (mate j) ↔ false=false ∧ x=coreAttach har ham j
        rw [G.adj_comm,(hm j).2]; simp [coreAttach,(x.property j).1]
        exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
      · change G.Adj x.val (root j) ↔ true=false ∧ x=coreAttach har ham j
        rw [G.adj_comm,hl]; simp [(x.property j).2]
    · cases b
      · change G.Adj (mate i) y.val ↔ false=false ∧ y=coreAttach har ham i
        rw [(hm i).2]; simp [coreAttach,(y.property i).1]
        exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
      · change G.Adj (root i) y.val ↔ true=false ∧ y=coreAttach har ham i
        rw [hl]; simp [(y.property i).2]
    · cases b <;> cases c
      · change G.Adj (mate i) (mate j) ↔ i=j ∧ false≠false
        rw [(hm i).2]
        constructor
        · intro he; exact False.elim (he.elim (fun h=>hdis i j h.symm) (fun h=>ham i j h.symm))
        · intro he; exact False.elim (he.2 rfl)
      · change G.Adj (mate i) (root j) ↔ i=j ∧ false≠true
        rw [G.adj_comm,hl]
        simp [hmi.eq_iff]
      · change G.Adj (root i) (mate j) ↔ i=j ∧ true≠false
        rw [hl]
        simp [hmi.eq_iff,eq_comm]
      · change G.Adj (root i) (root j) ↔ i=j ∧ true≠true
        rw [hl]
        simp [hdis j i]

theorem core_card {V : Type*} [Fintype V] {root mate : Fin 4→V} (hn : Fintype.card V=13)
    (hri : Function.Injective root) (hmi : Function.Injective mate)
    (hdis : ∀ i j,root i≠mate j) : Fintype.card (Core root mate)=5 := by
  have he := Fintype.card_congr (armEquiv hri hmi hdis)
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hn] at he
  omega

/-- More than four high vertices on order 13, with this exact arm
decomposition, means every one of the five core vertices is high. -/
theorem core_all_high {V : Type*} [Fintype V] {root mate attach : Fin 4→V}
    {G : SimpleGraph V} (hn : Fintype.card V=13)
    (hri : Function.Injective root) (hmi : Function.Injective mate)
    (hdis : ∀ i j,root i≠mate j) (hl : ∀ i,Leaf G (root i) (mate i))
    (hm : ∀ i,Mid G (mate i) (root i) (attach i))
    (har : ∀ i j,attach i≠root j) (ham : ∀ i j,attach i≠mate j)
    (hh : 4 < (Finset.univ.filter (fun v=>3≤nativeDegree G v)).card) :
    ∀ c : Core root mate,3≤nativeDegree (armGraph (coreGraph G root mate) (coreAttach har ham)) (.inl c) := by
  let H := Finset.univ.filter (fun v=>3≤nativeDegree G v)
  let X := Finset.univ.filter (fun c : Core root mate=>3≤nativeDegree G c.val)
  have he : X.image Subtype.val=H := by
    ext v
    simp only [X,H,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact hc
    · intro hv
      have hvCore : ∀ i,v≠root i ∧ v≠mate i := by
        intro i
        refine ⟨?_,?_⟩
        · intro he
          rw [he,degree_leaf (hl i)] at hv
          omega
        · intro he
          rw [he,degree_mid (hm i)] at hv
          omega
      exact ⟨⟨v,hvCore⟩,hv,rfl⟩
  have hX : X.card=H.card := by rw [←he,Finset.card_image_of_injective _ Subtype.val_injective]
  have hc : Fintype.card (Core root mate)=5 := core_card hn hri hmi hdis
  have hfull : X=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_univ,hc,hX]; exact Nat.succ_le_of_lt hh)
  intro c
  have hv : c∈X := by rw [hfull]; exact Finset.mem_univ _
  have hdeg := (Finset.mem_filter.mp hv).2
  rw [nativeDegree_eq_mathlib] at hdeg ⊢
  let e := armIso hri hmi hdis hl hm har ham
  have hd := e.degree_eq (Sum.inl c)
  change G.degree c.val = _ at hd
  rwa [hd] at hdeg

/-- Full original restricted classification. The normalized graph has
underlying native core universal center plus a fixed-point-free pairing
of the four attachment vertices. Original named leaves and middles are
carried by an actual graph isomorphism. -/
theorem original_arm_bowtie {V : Type*} [Fintype V] (G : SimpleGraph V) (root mate : Fin 4→V)
    (hn : Fintype.card V=13) (hri : Function.Injective root)
    (hl : ∀ i,Leaf G (root i) (mate i)) (hm : ∀ i,nativeDegree G (mate i)=2)
    (ha : ∀ i,NativePerfect G {root i})
    (hmin : ∀ a b,G.Adj a b→∃ i,¬NativePerfect (nativeRemove G a b) {root i})
    (hh : 4 < (Finset.univ.filter (fun v=>3≤nativeDegree G v)).card) :
    ∃ (attach : Fin 4→Core root mate) (e : armGraph (coreGraph G root mate) attach ≃g G),
      (∀ i,e (leaf i)=root i ∧ e (mid i)=mate i) ∧
      ∃ h : Core root mate, ∃ m : Fin 4→Fin 4,
        Function.Injective attach ∧ (∀ i,attach i≠h) ∧
        (∀ v,(coreGraph G root mate).Adj h v ↔ v≠h) ∧ Function.Involutive m ∧
        (∀ i,m i≠i) ∧ ∀ i j,(coreGraph G root mate).Adj (attach i) (attach j)↔j=m i := by
  obtain ⟨ats,hmi,hdis,hmid,har,ham⟩ := arms_disjoint G root mate hri hl hm ha
  let K := coreGraph G root mate
  let attach := coreAttach har ham
  let H := armGraph K attach
  let e := armIso hri hmi hdis hl hmid har ham
  have ha' (i : Fin 4) : NativePerfect H {leaf i} := (perfect_iso e (leaf i)).mpr (ha i)
  have hmin' (a b : ArmV (Core root mate)) (he : H.Adj a b) :
      ∃ i,¬NativePerfect (nativeRemove H a b) {leaf i} := by
    obtain ⟨i,hi⟩ := hmin (e a) (e b) (e.map_adj_iff.mpr he)
    exact ⟨i,fun hp=>hi ((perfect_iso (removeIso e a b) (leaf i)).mp hp)⟩
  refine ⟨attach,e,fun i=>⟨rfl,rfl⟩,?_⟩
  exact normalized_bowtie K attach (core_card hn hri hmi hdis) ha' hmin'
    (core_all_high hn hri hmi hdis hl hmid har ham hh)

end
end LovaszMin.ThirteenArmNormalize