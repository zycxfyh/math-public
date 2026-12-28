import LovaszFourSmall
import LovaszBasisPath

namespace LovaszMin.FourSmallGeneral
open Classical
noncomputable section

/- Generalization of the previously checked finite matching incidence arguments
to arbitrary finite order, not a fresh graph census. -/
def High {N : Nat} (g : Graph N) : Finset (Fin N) := Finset.univ.filter (fun v=>3≤degree g v)
def RootSet {N : Nat} (q : Fin 4→Fin N) : Finset (Fin N) := Finset.univ.image q

theorem singleton_tests {N : Nat} {g : Graph N} {ds : Fin 4→Option (Fin N)}
    (hodd : N % 2 = 1) (ha : AdmissibleT g ds) : ∃ q : Fin 4→Fin N, ∀ i,ds i=some (q i) := by
  have hex (i : Fin 4) : ∃ r : Fin N, ds i=some r := by
    cases h : ds i with
    | none =>
      have hp : Perfect g none := h ▸ ha i
      have hh := matching_none_even hp
      omega
    | some r => exact ⟨r,rfl⟩
  exact ⟨fun i=>Classical.choose (hex i),fun i=>Classical.choose_spec (hex i)⟩

/-- Choose the SAME matching whenever deletion vertices coincide. -/
def canonical {N : Nat} (g : Graph N) (r : Fin N) : Fin N→Fin N :=
  if h : Perfect g (some r) then Classical.choose h else id

theorem canonical_matching {N : Nat} {g : Graph N} {r : Fin N}
    (h : Perfect g (some r)) : Matching g (some r) (canonical g r) := by
  unfold canonical
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem degree_le_rootset {N : Nat} {g : Graph N} {q : Fin 4→Fin N}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q))
    (v : Fin N) : degree g v≤(RootSet q).card := by
  classical
  let ms := fun i=>canonical g (q i)
  have hms : ∀ i, Matching g ((some∘q) i) (ms i) :=
    fun i=>canonical_matching (ha i)
  rw [FourSmall.degree_eq_filter_card]
  have hS : Finset.univ.filter (fun b=>g.adj v b=true) ⊆
      (RootSet q).image (fun r=>canonical g r v) := by
    intro b hb
    obtain ⟨i,hi⟩ := matched_partner_coverT hm ms hms v b (Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨q i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,hi⟩
  exact (Finset.card_le_card hS).trans Finset.card_image_le

theorem root_degree_le_rootset_pred {N : Nat} {g : Graph N} {q : Fin 4→Fin N}
    (ha : ∀ i,Perfect g (some (q i))) (hm : MinimalT g (some∘q))
    (v : Fin N) (hv : v∈RootSet q) : degree g v≤(RootSet q).card-1 := by
  classical
  let ms := fun i=>canonical g (q i)
  have hms : ∀ i, Matching g ((some∘q) i) (ms i) :=
    fun i=>canonical_matching (ha i)
  rw [FourSmall.degree_eq_filter_card]
  have hS : Finset.univ.filter (fun b=>g.adj v b=true) ⊆
      ((RootSet q).erase v).image (fun r=>canonical g r v) := by
    intro b hb
    have hadj := (Finset.mem_filter.mp hb).2
    obtain ⟨i,hi⟩ := matched_partner_coverT hm ms hms v b hadj
    have hne : q i≠v := by
      intro he
      have hk := (hms i).1 v (congrArg some he)
      rw [hk] at hi
      rw [←hi,g.loopless] at hadj
      contradiction
    exact Finset.mem_image.mpr ⟨q i,Finset.mem_erase.mpr
      ⟨hne,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩,hi⟩
  have h := (Finset.card_le_card hS).trans Finset.card_image_le
  rwa [Finset.card_erase_of_mem hv] at h

theorem rootset_card_lt_of_repeat {N : Nat} {q : Fin 4→Fin N} {i j : Fin 4}
    (hne : i≠j) (he : q i=q j) : (RootSet q).card≤3 := by
  classical
  have hs : RootSet q = (Finset.univ.erase i).image q := by
    ext v
    constructor
    · intro hv
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      by_cases h : k=i
      · subst k
        exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ j⟩,he.symm⟩
      · exact Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨h,Finset.mem_univ k⟩,rfl⟩
    · intro hv
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩
  rw [hs]
  have h := Finset.card_image_le (s:=Finset.univ.erase i) (f:=q)
  simpa [Finset.card_erase_of_mem (Finset.mem_univ i)] using h

theorem disagreement_four {N : Nat} {g : Graph N} {r : Fin N} {m n : Fin N→Fin N}
    (hm : Matching g (some r) m) (hn : Matching g (some r) n) (hne : m≠n) :
    4≤(Finset.univ.filter (fun v=>m v≠n v)).card := by
  classical
  obtain ⟨x,hx⟩ : ∃ x,m x≠n x := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  let y := m x
  let z := n x
  let w := m z
  have hi := BasisCatalog.mate_involution hm
  have hj := BasisCatalog.mate_involution hn
  have hr : x≠r := by
    intro he
    subst x
    exact hx ((hm.1 _ rfl).trans (hn.1 _ rfl).symm)
  have xny : x≠y := (matching_noFixed hm (fun h=>hr (Option.some.inj h).symm)).symm
  have xnz : x≠z := (matching_noFixed hn (fun h=>hr (Option.some.inj h).symm)).symm
  have ynz : y≠z := hx
  have zne : z≠r := fun he=>(hn.2 x (fun h=>hr (Option.some.inj h).symm)).1 (congrArg some he.symm)
  have znw : z≠w := (matching_noFixed hm (fun h=>zne (Option.some.inj h).symm)).symm
  have xnw : x≠w := by
    intro he
    have hh := congrArg m he
    change m x=m (m z) at hh
    rw [hi] at hh
    exact ynz hh
  have ynw : y≠w := by
    intro he
    have hh := congrArg m he
    change m (m x)=m (m z) at hh
    rw [hi,hi] at hh
    exact xnz hh
  have closed (v : Fin N) (hv : m v≠n v) : m (m v)≠n (m v) := by
    intro he
    rw [hi] at he
    have hh := congrArg n he
    rw [hj] at hh
    exact hv hh.symm
  have hy : m y≠n y := closed x hx
  have hz : m z≠n z := by
    intro he
    have hh : m z=x := by simpa [z,hj] using he
    have hhh := congrArg m hh
    rw [hi] at hhh
    exact ynz hhh.symm
  have hw : m w≠n w := closed z hz
  let S : Finset (Fin N) := ({x,y,z,w} : Finset (Fin N))
  have hs : S ⊆ Finset.univ.filter (fun v=>m v≠n v) := by
    intro v hv
    have h : v=x ∨ v=y ∨ v=z ∨ v=w := by simpa [S] using hv
    rcases h with rfl|rfl|rfl|rfl <;> simp [hx,hy,hz,hw]
  have hcard : S.card=4 := by simp [S,xny,xnz,xnw,ynz,ynw,znw]
  have h := Finset.card_le_card hs
  omega


theorem forced_orientation {N : Nat} {g : Graph N} {r a b : Fin N}
    (h : ¬Perfect (removeEdge g a b) (some r))
    {m : Fin N→Fin N} (hm : Matching g (some r) m) : m a=b := by
  by_contra hno
  have hno' : m b≠a := by
    intro he
    have hi := BasisCatalog.mate_involution hm b
    rw [he] at hi
    exact hno hi
  exact h ⟨m,matching_survives hm hno hno'⟩

theorem not_forced_at_nonunique5 {g : Graph 5} {r a b : Fin 5}
    {m k : Fin 5→Fin 5} (hm : Matching g (some r) m)
    (hk : Matching g (some r) k) (hne : m≠k)
    (hforce : ¬Perfect (removeEdge g a b) (some r)) (hab : a≠b) : False := by
  have ham := forced_orientation hforce hm
  have hak := forced_orientation hforce hk
  have hbr : b≠r := by
    intro he
    have har : a≠r := by
      intro ha
      have hf := hm.1 a (congrArg some ha.symm)
      exact hab (hf.symm.trans ham)
    exact (hm.2 a (fun h=>har (Option.some.inj h).symm)).1
      (congrArg some (he.symm.trans ham.symm))
  have har : a≠r := by
    intro he
    exact hab ((hm.1 a (congrArg some he.symm)).symm.trans ham)
  have hbm : m b=a := by simpa [ham] using (BasisCatalog.mate_involution hm a)
  have hbk : k b=a := by simpa [hak] using (BasisCatalog.mate_involution hk a)
  let S : Finset (Fin 5) := {a,b,r}
  have hS : S.card=3 := by simp [S,hab,har,hbr]
  have hsub : Finset.univ.filter (fun v=>m v≠k v) ⊆ Sᶜ := by
    intro v hv
    apply Finset.mem_compl.mpr
    intro h
    have he : v=a ∨ v=b ∨ v=r := by simpa [S] using h
    have hn := (Finset.mem_filter.mp hv).2
    rcases he with rfl|rfl|rfl
    · exact hn (ham.trans hak.symm)
    · exact hn (hbm.trans hbk.symm)
    · exact hn ((hm.1 _ rfl).trans (hk.1 _ rfl).symm)
  have h := Finset.card_le_card hsub
  have hc := Finset.card_add_card_compl S
  simp only [Fintype.card_fin] at hc
  have hd := disagreement_four hm hk hne
  omega

#print axioms disagreement_four
#print axioms degree_le_rootset
#print axioms root_degree_le_rootset_pred
#print axioms not_forced_at_nonunique5
end
end LovaszMin.FourSmallGeneral
