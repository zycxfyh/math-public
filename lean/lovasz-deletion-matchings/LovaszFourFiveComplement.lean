import LovaszFourFiveUnique

namespace LovaszMin.FourFiveComplement
open Classical FourSmallGeneral FourSmall FourFiveUnique
noncomputable section

def Missing (g : Graph 5) (u : Fin 5) : Finset (Fin 5) :=
  Finset.univ.filter (fun v => v≠u ∧ g.adj u v=false)

theorem missing_card (g : Graph 5) (u : Fin 5) :
    (Missing g u).card + degree g u = 4 := by
  classical
  let N := Finset.univ.filter (fun v=>g.adj u v=true)
  have hd : Disjoint (Missing g u) N := by
    rw [Finset.disjoint_left]
    intro v hv hw
    have h := (Finset.mem_filter.mp hv).2.2
    have h' := (Finset.mem_filter.mp hw).2
    rw [h] at h'
    contradiction
  have hu : Missing g u ∪ N = Finset.univ.erase u := by
    ext v
    simp only [Missing,N,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    constructor
    · rintro (h|h)
      · exact h.1
      · intro he
        subst v
        rw [g.loopless] at h
        contradiction
    · intro h
      cases he:g.adj u v
      · exact Or.inl ⟨h,rfl⟩
      · exact Or.inr rfl
  have hc := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd,Finset.card_erase_of_mem (Finset.mem_univ u)] at hc
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  rw [degree_eq_filter_card]
  exact hc

theorem missing_self (g : Graph 5) (u : Fin 5) : u∉Missing g u := by
  simp [Missing]

theorem missing_symm {g : Graph 5} {u v : Fin 5} (h : v∈Missing g u) :
    u∈Missing g v := by
  rcases (Finset.mem_filter.mp h).2 with ⟨hne,ha⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne.symm,by rwa [g.symm]⟩

theorem bad_factor_witness {g : Graph 5} {p : Fin 5} {i : Fin 3}
    (h : ¬GoodFactor g p i) :
    ∃ u,u≠p ∧ oneFactor5 p i u ∈ (Missing g u).erase p := by
  classical
  by_contra hn
  apply h
  intro u hu
  cases ha:g.adj u (oneFactor5 p i u)
  · have hr := factor5_retained p i u hu
    exact False.elim (hn ⟨u,hu,Finset.mem_erase.mpr ⟨hr.1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.2,ha⟩⟩⟩)
  · rfl

theorem bad_factor_flip {g : Graph 5} {p u : Fin 5} {i : Fin 3}
    (hu : u≠p) (h : oneFactor5 p i u ∈ (Missing g u).erase p) :
    oneFactor5 p i u≠p ∧
      oneFactor5 p i (oneFactor5 p i u) ∈ (Missing g (oneFactor5 p i u)).erase p := by
  refine ⟨(Finset.mem_erase.mp h).1,?_⟩
  rw [factor5_involutive]
  exact Finset.mem_erase.mpr ⟨hu,missing_symm (Finset.mem_erase.mp h).2⟩

/-- A unique near-perfect matching on four retained labels implies
two missing edges meeting at a retained vertex. The already checked
standard 1-factors suffice; no graph census is performed. -/
theorem unique_requires_low_center {g : Graph 5} {p : Fin 5}
    {m : Fin 5→Fin 5} (huniq : ∀ k,Matching g (some p) k→k=m) :
    ∃ u,u≠p ∧ degree g u<3 ∧ 2≤((Missing g u).erase p).card := by
  classical
  have hbad : ∃ i j : Fin 3,i≠j ∧ ¬GoodFactor g p i ∧ ¬GoodFactor g p j := by
    have honly (i j : Fin 3) (hne : i≠j) (hi : GoodFactor g p i) (hj : GoodFactor g p j) : False := by
      have he := (huniq _ (goodFactor_matching g p i hi)).trans
        (huniq _ (goodFactor_matching g p j hj)).symm
      obtain ⟨u,hu⟩ : ∃ u : Fin 5,u≠p := by
        by_cases h:p=0
        · exact ⟨1,by simp [h]⟩
        · exact ⟨0,Ne.symm h⟩
      exact (factor5_distinct p i j u hne hu) (congrFun he u)
    by_cases h0 : GoodFactor g p 0
    · exact ⟨1,2,by decide,fun h=>honly 0 1 (by decide) h0 h,
        fun h=>honly 0 2 (by decide) h0 h⟩
    · by_cases h1 : GoodFactor g p 1
      · exact ⟨0,2,by decide,h0,fun h=>honly 1 2 (by decide) h1 h⟩
      · exact ⟨0,1,by decide,h0,h1⟩
  obtain ⟨i,j,hij,hi,hj⟩ := hbad
  obtain ⟨u,hu,hU⟩ := bad_factor_witness hi
  obtain ⟨v,hv,hV⟩ := bad_factor_witness hj
  have hu' := bad_factor_flip hu hU
  have hv' := bad_factor_flip hv hV
  obtain ⟨w,hw,hw₁,hw₂⟩ :
      ∃ w,w≠p ∧ oneFactor5 p i w∈(Missing g w).erase p ∧
        oneFactor5 p j w∈(Missing g w).erase p := by
    rcases factor5_intersect p i j u v hij hu hv with he | he | he | he
    · exact ⟨u,hu,hU,by simpa [he] using hV⟩
    · exact ⟨u,hu,hU,by simpa [he] using hv'.2⟩
    · exact ⟨oneFactor5 p i u,hu'.1,hu'.2,by simpa [he] using hV⟩
    · exact ⟨oneFactor5 p i u,hu'.1,hu'.2,by simpa [he] using hv'.2⟩
  have hcard : 2≤((Missing g w).erase p).card := by
    exact Finset.one_lt_card.mpr ⟨_,hw₁,_,hw₂,factor5_distinct p i j w hij hw⟩
  have hc := Finset.card_le_card (Finset.erase_subset p (Missing g w))
  have hd := missing_card g w
  exact ⟨w,hw,by omega,hcard⟩

theorem rootset_card4 {q : Fin 4→Fin 5} (hq : Function.Injective q) :
    (RootSet q).card=4 := by
  rw [RootSet,Finset.card_image_of_injective _ hq]
  simp

theorem nonroot_unique5 {q : Fin 4→Fin 5} (hq : Function.Injective q)
    {u v : Fin 5} (hu : u∉RootSet q) (hv : v∉RootSet q) : u=v := by
  have hc := Finset.card_add_card_compl (RootSet q)
  rw [rootset_card4 hq] at hc
  simp only [Fintype.card_fin] at hc
  exact (Finset.card_le_one.mp (show (RootSet q)ᶜ.card≤1 by omega)) u
    (Finset.mem_compl.mpr hu) v (Finset.mem_compl.mpr hv)

theorem nonroot_degree_two5 {g : Graph 5} {q : Fin 4→Fin 5}
    (hq : Function.Injective q) (ha : ∀ i,Perfect g (some (q i)))
    {u : Fin 5} (hu : u∉RootSet q) : 2≤degree g u := by
  by_contra hlow
  let S := Finset.univ.filter (fun v=>g.adj u v=true)
  have hS : S.card≤1 := by
    rw [degree_eq_filter_card] at hlow
    change ¬ 2≤S.card at hlow
    omega
  have hp (i : Fin 4) : some (q i)≠some u := by
    intro h
    exact hu (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Option.some.inj h⟩)
  obtain ⟨m,hm⟩ := ha 0
  have hv : m u∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,((hm.2 u (hp 0)).2.2)⟩
  have hv' : m u≠u := matching_noFixed hm (hp 0)
  have hr : m u∉RootSet q := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    obtain ⟨k,hk⟩ := ha i
    have hmem : k u∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,((hk.2 u (hp i)).2.2)⟩
    have he := Finset.card_le_one.mp hS _ hmem _ hv
    exact (hk.2 u (hp i)).1 (congrArg some (hi.trans he.symm))
  exact hv' (nonroot_unique5 hq hr hu)

def Low (g : Graph 5) : Finset (Fin 5) := Finset.univ.filter (fun v=>degree g v<3)

theorem low_card_bound {g : Graph 5} (hh : 3≤(High g).card) : (Low g).card≤2 := by
  have he : Low g=(High g)ᶜ := by ext v; simp [Low,High,not_le]
  rw [he]
  have hc := Finset.card_add_card_compl (High g)
  simp only [Fintype.card_fin] at hc
  omega

theorem low_center_impossible5 (g : Graph 5) (q : Fin 4→Fin 5)
    (hq : Function.Injective q) (ha : ∀ i,Perfect g (some (q i)))
    (hh : 3≤(High g).card)
    (hcenter : ∀ p∈RootSet q, ∃ u,u∈Low g ∧ u≠p ∧ 2≤((Missing g u).erase p).card) : False := by
  classical
  have hL := low_card_bound hh
  have hr0 : q 0∈RootSet q := Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  by_cases hsmall : (Low g).card≤1
  · obtain ⟨u,hu,_,hm⟩ := hcenter (q 0) hr0
    have hnr : u∉RootSet q := by
      intro hr
      obtain ⟨v,hv,hne,_⟩ := hcenter u hr
      exact hne (Finset.card_le_one.mp hsmall v hv u hu)
    have hd := nonroot_degree_two5 hq ha hnr
    have hc := missing_card g u
    have hpos : 0<(Missing g u).card :=
      (show 0<((Missing g u).erase (q 0)).card by omega).trans_le
        (Finset.card_le_card (Finset.erase_subset _ _))
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
    have hvn := (Finset.mem_filter.mp hv).2.1
    have hvr : v∈RootSet q := by
      by_contra hn
      exact hvn (nonroot_unique5 hq hn hnr)
    obtain ⟨w,hw,_,hwm⟩ := hcenter v hvr
    have hwu := Finset.card_le_one.mp hsmall w hw u hu
    subst w
    rw [Finset.card_erase_of_mem hv] at hwm
    omega
  · obtain ⟨c₀,d₀,hcd₀,hpair₀⟩ := Finset.card_eq_two.mp (show (Low g).card=2 by omega)
    obtain ⟨c,d,hcd,hpair,hcr⟩ :
        ∃ c d,c≠d ∧ Low g=({c,d} : Finset (Fin 5)) ∧ c∈RootSet q := by
      by_cases h : c₀∈RootSet q
      · exact ⟨c₀,d₀,hcd₀,hpair₀,h⟩
      · have hd : d₀∈RootSet q := by
          by_contra hn
          exact hcd₀ (nonroot_unique5 hq h hn)
        exact ⟨d₀,c₀,hcd₀.symm,by rw [hpair₀,Finset.pair_comm],hd⟩
    obtain ⟨w,hw,hwn,hwm⟩ := hcenter c hcr
    have hwd : w=d := by
      rw [hpair] at hw
      have h : w=c ∨ w=d := by simpa using hw
      exact h.resolve_left hwn
    subst w
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1<((Missing g d).erase c).card by omega)
    have hxc := (Finset.mem_erase.mp hx).1
    have hyc := (Finset.mem_erase.mp hy).1
    have hxd := (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2.1
    have hyd := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2.1
    have hxh : 3≤degree g x := by
      by_contra hn
      have hx' : x∈Low g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      rw [hpair] at hx'
      simpa [hxc,hxd] using hx'
    have hyh : 3≤degree g y := by
      by_contra hn
      have hy' : y∈Low g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      rw [hpair] at hy'
      simpa [hyc,hyd] using hy'
    have hxdm := missing_symm (Finset.mem_erase.mp hx).2
    have hydm := missing_symm (Finset.mem_erase.mp hy).2
    have hnx : x∉Missing g c := by
      intro h
      have h1 := missing_card g x
      exact hcd (Finset.card_le_one.mp (show (Missing g x).card≤1 by omega) c
        (missing_symm h) d hxdm)
    have hny : y∉Missing g c := by
      intro h
      have h1 := missing_card g y
      exact hcd (Finset.card_le_one.mp (show (Missing g y).card≤1 by omega) c
        (missing_symm h) d hydm)
    let T : Finset (Fin 5) := {c,d,x,y}
    have hT : T.card=4 := by simp [T,hcd,hxc.symm,hyc.symm,hxd.symm,hyd.symm,hxy]
    have hsub : (Missing g c).erase d ⊆ Tᶜ := by
      intro v hv
      apply Finset.mem_compl.mpr
      intro h
      have he : v=c ∨ v=d ∨ v=x ∨ v=y := by simpa [T] using h
      rcases he with he|he|he|he <;> rw [he] at hv
      · exact missing_self g c (Finset.mem_erase.mp hv).2
      · exact (Finset.mem_erase.mp hv).1 rfl
      · exact hnx (Finset.mem_erase.mp hv).2
      · exact hny (Finset.mem_erase.mp hv).2
    have hc1 := Finset.card_le_card hsub
    have hct := Finset.card_add_card_compl T
    simp only [Fintype.card_fin] at hct
    have hc2 : ((Missing g c).erase d).card≤1 := by omega
    by_cases hdr : d∈RootSet q
    · obtain ⟨v,hv,hvn,hvm⟩ := hcenter d hdr
      rw [hpair] at hv
      have h : v=c ∨ v=d := by simpa using hv
      have he := h.resolve_right hvn
      subst v
      omega
    · have hd := nonroot_degree_two5 hq ha hdr
      have hmd := missing_card g d
      have hnot : c∉Missing g d := by
        intro hm
        rw [Finset.card_erase_of_mem hm] at hwm
        omega
      have hnot' : d∉Missing g c := fun h=>hnot (missing_symm h)
      rw [Finset.erase_eq_of_notMem hnot'] at hc2
      have hcl : c∈Low g := by rw [hpair];simp
      have hcdg := (Finset.mem_filter.mp hcl).2
      have hmc := missing_card g c
      omega

theorem five_high_at_most_two (g : Graph 5) (ds : Fin 4→Option (Fin 5))
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) : (High g).card≤2 := by
  classical
  by_contra h
  have hh : 3≤(High g).card := by omega
  obtain ⟨q,hq⟩ := singleton_tests (by decide : 5%2=1) ha
  have hds : ds=some∘q := funext hq
  rw [hds] at ha hm
  have hqin := roots_injective_high5 ha hm hh
  let ms : Fin 4→Fin 5→Fin 5 := fun i=>Classical.choose (ha i)
  have hM : ∀ i, Matching g (some (q i)) (ms i) := fun i=>Classical.choose_spec (ha i)
  have hu := all_roots_unique5 hqin hm hM hh
  apply low_center_impossible5 g q hqin ha hh
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨u,hne,hl,hc⟩ := unique_requires_low_center (hu i)
  exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,hne,hc⟩

#print axioms missing_card
#print axioms unique_requires_low_center
#print axioms nonroot_degree_two5
#print axioms low_center_impossible5
#print axioms five_high_at_most_two
end
end LovaszMin.FourFiveComplement
