import LovaszFourGenericContractionMatching

/- Degree accounting for the native contracted graph. Every other
vertex retains exactly its old degree. The two sets of exterior
neighbors of a,b are disjoint, and their union is the representative's
neighbor set. Thus deg(rep)+2=deg(a)+deg(b), not just a loose bound. -/
namespace LovaszMin.FourGenericContractionDegree
open FourGenericContractionGeometry FourGenericContractionMatching
open BasisCatalog Classical
noncomputable section
variable {n : Nat} {q : Fin 4 → Fin n}

theorem degree_decode_generic (g : Graph n) (v : Fin n) :
    degree g v=(decode g).degree v := by
  have h := degree_transport (Equiv.refl (Fin n)) (decode g) v
  simpa [encode_decode,nativeDegree_eq_mathlib] using h


theorem mid_degree_generic {g : Graph n} {v a b : Fin n} (h : Mid g v a b) : degree g v ≤ 2 := by
  rw [FourSmall.degree_eq_filter_card]
  have hs : Finset.univ.filter (fun u=>g.adj v u=true) ⊆ ({a,b}:Finset (Fin n)) := by
    intro u hu
    have hh := (h.2 u).mp (Finset.mem_filter.mp hu).2
    simpa using hh
  exact (Finset.card_le_card hs).trans Finset.card_le_two

theorem exterior_not_adj_u {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (w : CutV u b) (hwa : w.val≠a) : g.adj w.val u≠true := by
  intro he
  rcases (P.mid.2 w.val).mp (adj_symm he) with h|h
  · exact hwa h
  · exact w.property.2 h

set_option maxHeartbeats 1200000 in
theorem external_degree_exact {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (w : CutV u b) (hwa : w.val≠a) :
    degree g w.val = (fusedGraph g P.au P.ab).degree w := by
  let K := fusedGraph g P.au P.ab
  let emb : CutV u b ↪ (Fin n) := ⟨Subtype.val,Subtype.val_injective⟩
  let e : Equiv.Perm (Fin n) := if g.adj w.val b=true then Equiv.swap b a else Equiv.refl (Fin n)
  have hwr : w≠fuseRep P.au P.ab := fun h=>hwa (congrArg Subtype.val h)
  have mapval (x : (Fin n)) (hx : g.adj w.val x=true) (hxU : x≠u) :
      e x = (project P.au P.ab ⟨x,hxU⟩).val := by
    by_cases hb:g.adj w.val b=true
    · have hxa : x≠a := by
        intro he
        exact P.noCommon w.val w.property.1 (adj_symm (by simpa [he] using hx)) (adj_symm hb)
      by_cases hxb:x=b
      · subst x
        simp [e,hb]
      · simp [e,hb,hxb,hxa,Equiv.swap_apply_of_ne_of_ne]
    · have hxb : x≠b := fun he=>hb (by simpa [he] using hx)
      simp [e,hb,hxb]
  have H : ((decode g).neighborFinset w.val).image e = (K.neighborFinset w).map emb := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      have he : g.adj w.val x=true := ((decode g).mem_neighborFinset w.val x).mp hx
      have hxu : x≠u := fun h=>exterior_not_adj_u P w hwa (by simpa [h] using he)
      let q := project P.au P.ab (⟨x,hxu⟩:Away u)
      have hh : K.Adj w q := by
        have hg := projected_external_edge P (x:=⟨w.val,w.property.1⟩) (y:=⟨x,hxu⟩) he
        simpa only [project_kept] using hg
      exact Finset.mem_map.mpr ⟨q,(K.mem_neighborFinset w q).mpr hh,(mapval x he hxu).symm⟩
    · intro hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨_,x,y,hx,hy,hg⟩ := (K.mem_neighborFinset w q).mp hq
      have hxx := project_preimage_off_rep P.au P.ab hx hwr
      have he : g.adj w.val y.val=true := by simpa [hxx] using hg
      refine Finset.mem_image.mpr ⟨y.val,((decode g).mem_neighborFinset w.val y.val).mpr he,?_⟩
      exact (mapval y.val he y.property).trans (congrArg Subtype.val hy)
  have hc := congrArg Finset.card H
  rw [Finset.card_image_of_injective _ e.injective,Finset.card_map] at hc
  change (decode g).degree w.val=K.degree w at hc
  rw [degree_decode_generic]
  exact hc

set_option maxHeartbeats 1200000 in
theorem representative_degree_exact {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) :
    (fusedGraph g P.au P.ab).degree (fuseRep P.au P.ab)+2=degree g a+degree g b := by
  let K := fusedGraph g P.au P.ab
  let r := fuseRep P.au P.ab
  let emb : CutV u b ↪ (Fin n) := ⟨Subtype.val,Subtype.val_injective⟩
  let A := ((decode g).neighborFinset a).erase u
  let B := ((decode g).neighborFinset b).erase u
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    obtain ⟨hzu,ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨_,hb⟩ := Finset.mem_erase.mp hb
    exact P.noCommon z hzu (((decode g).mem_neighborFinset a z).mp ha) (((decode g).mem_neighborFinset b z).mp hb)
  have H : A∪B=(K.neighborFinset r).map emb := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with ha|hb
      · obtain ⟨hzu,ha⟩ := Finset.mem_erase.mp ha
        have he : g.adj a z=true := ((decode g).mem_neighborFinset a z).mp ha
        have hzb : z≠b := fun h=>P.noAB (by simpa [h] using he)
        let q : CutV u b := ⟨z,hzu,hzb⟩
        have hp : project P.au P.ab (⟨a,P.au⟩:Away u)=r := (project_eq_rep_iff P.au P.ab _).mpr (Or.inl rfl)
        have hq : K.Adj r q := by
          have hg := projected_external_edge P (x:=⟨a,P.au⟩) (y:=⟨z,hzu⟩) he
          have hqproj : project P.au P.ab ⟨z,hzu⟩=q := project_kept P.au P.ab q
          rw [hp,hqproj] at hg
          exact hg
        exact Finset.mem_map.mpr ⟨q,(K.mem_neighborFinset r q).mpr hq,rfl⟩
      · obtain ⟨hzu,hb⟩ := Finset.mem_erase.mp hb
        have he : g.adj b z=true := ((decode g).mem_neighborFinset b z).mp hb
        have hzb := (adj_ne he).symm
        let q : CutV u b := ⟨z,hzu,hzb⟩
        have hp : project P.au P.ab (⟨b,P.bu⟩:Away u)=r := (project_eq_rep_iff P.au P.ab _).mpr (Or.inr rfl)
        have hq : K.Adj r q := by
          have hg := projected_external_edge P (x:=⟨b,P.bu⟩) (y:=⟨z,hzu⟩) he
          have hqproj : project P.au P.ab ⟨z,hzu⟩=q := project_kept P.au P.ab q
          rw [hp,hqproj] at hg
          exact hg
        exact Finset.mem_map.mpr ⟨q,(K.mem_neighborFinset r q).mpr hq,rfl⟩
    · intro hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hz
      have hg := (K.mem_neighborFinset r q).mp hq
      rcases fused_adj_cases P hg with h|⟨_,h⟩|⟨h,_⟩
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨q.property.1,((decode g).mem_neighborFinset a q.val).mpr h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨q.property.1,((decode g).mem_neighborFinset b q.val).mpr h⟩))
      · exact False.elim (hg.1 h.symm)
  have hc := congrArg Finset.card H
  rw [Finset.card_union_of_disjoint hdis,Finset.card_map] at hc
  have hua : u∈(decode g).neighborFinset a :=
    ((decode g).mem_neighborFinset a u).mpr (adj_symm ((P.mid.2 a).mpr (Or.inl rfl)))
  have hub : u∈(decode g).neighborFinset b :=
    ((decode g).mem_neighborFinset b u).mpr (adj_symm ((P.mid.2 b).mpr (Or.inr rfl)))
  have hda := Finset.card_erase_add_one hua
  have hdb := Finset.card_erase_add_one hub
  change A.card+1=(decode g).degree a at hda
  change B.card+1=(decode g).degree b at hdb
  change A.card+B.card=K.degree r at hc
  change K.degree r+2=degree g a+degree g b
  rw [degree_decode_generic,degree_decode_generic]
  omega

/-- Exact vertex cardinality: one contraction removes two vertices. -/
theorem fused_card {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) :
    Fintype.card (CutV u b)=n-2 := by
  have h := Fintype.card_congr (insertPairEquiv P.bu.symm)
  simp at h
  omega

def fusedHigh {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) : Finset (CutV u b) :=
  Finset.univ.filter (fun w=>3≤(fusedGraph g P.au P.ab).degree w)

def exteriorHigh (g : Graph n) (a b : (Fin n)) : Finset (Fin n) := (FourSmallGeneral.High g).erase a |>.erase b

theorem exterior_high_sub {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) :
    exteriorHigh g a b ⊆ (fusedHigh P).map ⟨Subtype.val,Subtype.val_injective⟩ := by
  intro w hw
  obtain ⟨hwb,hw⟩ := Finset.mem_erase.mp hw
  obtain ⟨hwa,hw⟩ := Finset.mem_erase.mp hw
  have hd := (Finset.mem_filter.mp hw).2
  have hwu : w≠u := by
    intro h
    have hn := mid_degree_generic P.mid
    rw [h] at hd
    omega
  let w0 : CutV u b := ⟨w,hwu,hwb⟩
  refine Finset.mem_map.mpr ⟨w0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
  rw [←external_degree_exact P w0 hwa]
  exact hd

theorem high_split {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) :
    (FourSmallGeneral.High g).card=(exteriorHigh g a b).card +
      (if 3≤degree g a then 1 else 0)+(if 3≤degree g b then 1 else 0) := by
  let H := FourSmallGeneral.High g
  have hma : a∈H ↔ 3≤degree g a := by simp [H,FourSmallGeneral.High]
  have hmb : b∈H.erase a ↔ 3≤degree g b := by simp [H,FourSmallGeneral.High,P.ab.symm]
  have h1 : (H.erase a).card+(if 3≤degree g a then 1 else 0)=H.card := by
    by_cases h:3≤degree g a
    · simpa [h] using Finset.card_erase_add_one (hma.mpr h)
    · have hn : a∉H := fun e=>h (hma.mp e)
      simp [h,Finset.erase_eq_of_notMem hn]
  have h2 : ((H.erase a).erase b).card+(if 3≤degree g b then 1 else 0)=(H.erase a).card := by
    by_cases h:3≤degree g b
    · simpa [h] using Finset.card_erase_add_one (hmb.mpr h)
    · have hn : b∉H.erase a := fun e=>h (hmb.mp e)
      simp [h,Finset.erase_eq_of_notMem hn]
  change H.card=((H.erase a).erase b).card+_+_
  omega

theorem exterior_high_count {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) :
    (exteriorHigh g a b).card≤(fusedHigh P).card := by
  have h := Finset.card_le_card (exterior_high_sub P)
  simpa only [Finset.card_map] using h

theorem exterior_high_plus_rep {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (hr : 3≤(fusedGraph g P.au P.ab).degree (fuseRep P.au P.ab)) :
    (exteriorHigh g a b).card+1≤(fusedHigh P).card := by
  let C := exteriorHigh g a b
  have hna : a∉C := by simp [C,exteriorHigh,Finset.mem_erase]
  have hs : insert a C ⊆ (fusedHigh P).map ⟨Subtype.val,Subtype.val_injective⟩ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact Finset.mem_map.mpr ⟨fuseRep P.au P.ab,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩,rfl⟩
    · exact exterior_high_sub P hx
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem hna,Finset.card_map] at hc
  exact hc

theorem fused_high_loss_le_one {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b) :
    (FourSmallGeneral.High g).card≤(fusedHigh P).card+1 := by
  rw [high_split P]
  have h := exterior_high_count P
  by_cases ha:3≤degree g a <;> by_cases hb:3≤degree g b <;> simp [ha,hb]
  · have hd := representative_degree_exact P
    have hp := exterior_high_plus_rep P (by omega)
    omega
  all_goals omega

theorem fused_high_no_loss {g : Graph n} {u a b : (Fin n)} (P : CleanMid g q u a b)
    (hn : ¬(3≤degree g a ∧ 3≤degree g b))
    (h1 : 3≤degree g a → 2≤degree g b) (h2 : 3≤degree g b → 2≤degree g a) :
    (FourSmallGeneral.High g).card≤(fusedHigh P).card := by
  rw [high_split P]
  have h := exterior_high_count P
  have hd := representative_degree_exact P
  by_cases ha:3≤degree g a <;> by_cases hb:3≤degree g b <;> simp [ha,hb]
  · exact False.elim (hn ⟨ha,hb⟩)
  · have hp := exterior_high_plus_rep P (by have h:=h1 ha;omega)
    omega
  · have hp := exterior_high_plus_rep P (by have h:=h2 hb;omega)
    omega
  · omega

#print axioms external_degree_exact
#print axioms representative_degree_exact
#print axioms fused_card
#print axioms exterior_high_sub
#print axioms high_split
#print axioms fused_high_loss_le_one
#print axioms fused_high_no_loss
end
end LovaszMin.FourGenericContractionDegree
