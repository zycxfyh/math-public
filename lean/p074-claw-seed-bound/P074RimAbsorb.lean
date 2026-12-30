/- P074 native rim absorption, UNCOMPILED. Consumes the actual exterior
   rim/sign and boundary extension interfaces, not any contracted multigraph. -/
import P074ExteriorRim
import Mathlib.Tactic.Ring
namespace P074
open Finset SimpleGraph
open scoped BigOperators Classical
variable {V : Type*} [Fintype V]

theorem pred_succCyclic {n : ℕ} (hn : 0<n) (i : Fin n) :
    predCyclic hn (succCyclic hn i)=i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases he:i.val+1=n
  · have hs : (succCyclic hn i).val=0 := by simp [succCyclic,he]
    simp [predCyclic,hs]
    omega
  · have hs : (succCyclic hn i).val=i.val+1 := by simp [succCyclic,he]
    simp [predCyclic,hs]

theorem succ_eq_iff {n : ℕ} (hn : 0<n) (i j : Fin n) :
    i=succCyclic hn j ↔ j=predCyclic hn i := by
  constructor
  · rintro rfl
    rw [pred_succCyclic]
  · rintro rfl
    rw [succ_predCyclic]

def rimValue {n : ℕ} (hn : 0<n) (s : Fin n → Three) : Assignment (Fin n) :=
  fun i j => (if j=succCyclic hn i then s i else 0) -
    (if i=succCyclic hn j then s j else 0)

theorem rimValue_skew {n : ℕ} (hn : 0<n) (s : Fin n → Three) :
    Skew (rimValue hn s) := by
  intro i j
  unfold rimValue
  ring

theorem rimValue_support {n : ℕ} (hn : 0<n) (h3 : 3≤n)
    (s : Fin n → Three) (hs : ∀ i,s i≠0) (i j : Fin n) :
    rimValue hn s i j≠0 ↔ j=predCyclic hn i ∨ j=succCyclic hn i := by
  unfold rimValue
  rw [if_congr (succ_eq_iff hn i j) rfl rfl]
  have hne := predCyclic_ne_succ hn h3 i
  by_cases hp:j=predCyclic hn i
  · have hns : j≠succCyclic hn i := by intro h; exact hne (hp.symm.trans h)
    simp [hp,hns,hs,hne]
  · by_cases hjs:j=succCyclic hn i <;> simp [hp,hjs,hs,hne,hne.symm]

theorem rimValue_div {n : ℕ} (hn : 0<n) (s : Fin n → Three) (i : Fin n) :
    divOn Finset.univ (rimValue hn s) i=s i-s (predCyclic hn i) := by
  unfold divOn rimValue
  rw [Finset.sum_sub_distrib]
  have he : (∑ j : Fin n, if i=succCyclic hn j then s j else 0) =
      ∑ j : Fin n, if j=predCyclic hn i then s j else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [if_congr (succ_eq_iff hn i j) rfl rfl]
  rw [he]
  simp

/-- Absorb one actual even exterior component, using its precise indexed
   rim plus one native spoke at each exterior vertex. Every residual edge
   has a nonzero label; no edge is added/removed from the original graph. -/
theorem absorb_even_rim (G : SimpleGraph V) (U T : Finset V)
    (n : ℕ) (hn : 0<n) (h3 : 3≤n) (hev : n%2=0)
    (e : Fin n ↪ V) (hT : T=Finset.univ.image e) (hTB : T⊆exterior U)
    (hAdj : ∀ i j,G.Adj (e i) (e j) ↔ j=predCyclic hn i ∨ j=succCyclic hn i)
    (hdegree : ∀ v∈T,(neighborsIn G U v).card=1)
    (hU : ZThreeConnectedOn G U) :
    ZThreeConnectedOn G (U∪T) := by
  classical
  intro b hb
  let W:=U∪T
  have heT : ∀ i,e i∈T := fun i=>hT.symm ▸
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hd : Disjoint U T := Finset.disjoint_left.mpr
    (fun v hv ht=>(Finset.mem_sdiff.mp (hTB ht)).2 hv)
  have hnU : ∀ v∈T,v∉U := fun _ ht=>(Finset.mem_sdiff.mp (hTB ht)).2
  have hnT : ∀ v∈U,v∉T := fun _ hu ht=>Finset.disjoint_left.mp hd hu ht
  let E : Fin n ≃ ↥T := Equiv.ofBijective (fun i=>⟨e i,heT i⟩)
    ⟨fun i j h=>e.injective (congrArg Subtype.val h),by
      intro v
      have hmem : v.val∈Finset.univ.image e := hT ▸ v.property
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
      exact ⟨i,Subtype.ext hi⟩⟩
  let β : Fin n → Three := fun i=>b (E i).val
  obtain ⟨s,hs,hsb⟩ := even_cycle_signs n hn hev β
  let R : Assignment V := fun v w=>if hv:v∈T then
      if hw:w∈T then rimValue hn s (E.symm ⟨v,hv⟩) (E.symm ⟨w,hw⟩) else 0 else 0
  have hRsk : Skew R := by
    intro v w
    by_cases hv:v∈T <;> by_cases hw:w∈T
    · simpa [R,hv,hw] using rimValue_skew hn s (E.symm ⟨v,hv⟩) (E.symm ⟨w,hw⟩)
    · simp [R,hv,hw]
    · simp [R,hv,hw]
    · simp [R,hv,hw]
  have hRs : SupportedOn G T R := by
    intro v w
    by_cases hv:v∈T
    · by_cases hw:w∈T
      · let i:=E.symm ⟨v,hv⟩
        let j:=E.symm ⟨w,hw⟩
        have hi:e i=v := congrArg Subtype.val (E.apply_symm_apply ⟨v,hv⟩)
        have hj:e j=w := congrArg Subtype.val (E.apply_symm_apply ⟨w,hw⟩)
        simp only [R,dif_pos hv,dif_pos hw,hv,hw,true_and]
        change rimValue hn s i j≠0 ↔ G.Adj v w
        rw [←hi,←hj,hAdj]
        exact rimValue_support hn h3 s hs i j
      · simp [R,hv,hw]
    · simp [R,hv]
  have hRdiv : ∀ v (hv:v∈T), divOn T R v =
      s (E.symm ⟨v,hv⟩)-s (predCyclic hn (E.symm ⟨v,hv⟩)) := by
    intro v hv
    let i:=E.symm ⟨v,hv⟩
    calc
      divOn T R v = ∑ w : ↥T,R v w.val := (Finset.sum_coe_sort T (R v)).symm
      _ = ∑ w : ↥T,rimValue hn s i (E.symm w) := by
        apply Finset.sum_congr rfl
        intro w _
        simp [R,hv,w.property,i]
      _ = ∑ j : Fin n,rimValue hn s i j := E.symm.sum_comp _
      _ = _ := rimValue_div hn s i
  let g : Assignment V := fun v w=>if v∈T ∧ w∈U ∧ G.Adj v w then b v-divOn T R v else 0
  have hgs : ∀ v w,g v w≠0 ↔ v∈T ∧ w∈U ∧ G.Adj v w := by
    intro v w
    by_cases h:v∈T ∧ w∈U ∧ G.Adj v w
    · have hb' := hsb (E.symm ⟨v,h.1⟩)
      have he : β (E.symm ⟨v,h.1⟩)=b v := by simp [β]
      rw [he,←hRdiv v h.1] at hb'
      simp [g,h,sub_ne_zero.mpr hb']
    · simp [g,h]
  have hg0 : ∀ v w,¬(v∈T ∧ w∈U ∧ G.Adj v w) → g v w=0 := by
    intro v w h
    exact not_ne_iff.mp (fun he=>h ((hgs v w).mp he))
  let f : Assignment V := fun v w=>R v w+g v w-g w v
  have hfsk : Skew f := by
    intro v w
    change R w v+g w v-g v w=-(R v w+g v w-g w v)
    rw [hRsk v w]; ring
  apply boundary_extend G U T hd hU b hb f hfsk
  · intro v w
    by_cases hv:v∈T <;> by_cases hw:w∈T
    · have h1:g v w=0 := hg0 v w (fun h=>hnU w hw h.2.1)
      have h2:g w v=0 := hg0 w v (fun h=>hnU v hv h.2.1)
      simp [f,h1,h2,hRs v w,hv,hw,hnU v hv,hnU w hw]
    · have hR:R v w=0 := not_ne_iff.mp (fun h=>hw ((hRs v w).mp h).2.1)
      have h2:g w v=0 := hg0 w v (fun h=>hw h.1)
      simp [f,hR,h2,hgs v w,hv,hw,hnU v hv]
    · have hR:R v w=0 := not_ne_iff.mp (fun h=>hv ((hRs v w).mp h).1)
      have h1:g v w=0 := hg0 v w (fun h=>hv h.1)
      simp [f,hR,h1,hgs w v,hv,hw,hnU w hw,G.adj_comm]
      <;> tauto
    · have hR:R v w=0 := not_ne_iff.mp (fun h=>hv ((hRs v w).mp h).1)
      have h1:g v w=0 := hg0 v w (fun h=>hv h.1)
      have h2:g w v=0 := hg0 w v (fun h=>hw h.1)
      simp [f,hR,h1,h2,hv,hw] <;> tauto
  · intro v hv
    have hgu : (∑ w∈U,g v w)=b v-divOn T R v := by
      let N:=neighborsIn G U v
      calc
        (∑ w∈U,g v w) = ∑ w∈N,g v w := by
          apply Eq.symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro w hw hn
          by_contra hg'
          have h := (hgs v w).mp hg'
          exact hn (Finset.mem_filter.mpr ⟨h.2.1,h.2.2⟩)
        _ = ∑ _w∈N,(b v-divOn T R v) := by
          apply Finset.sum_congr rfl
          intro w hw
          have h := Finset.mem_filter.mp hw
          simp [g,hv,h.1,h.2]
        _ = _ := by simp [N,hdegree v hv]
    have hR0 : (∑ w∈U,R v w)=0 := Finset.sum_eq_zero
      (fun w hw=>not_ne_iff.mp (fun he=>hnT w hw ((hRs v w).mp he).2.1))
    have hgT : (∑ w∈T,g v w)=0 := Finset.sum_eq_zero
      (fun w hw=>hg0 v w (fun h=>hnU w hw h.2.1))
    have hgback : (∑ w∈W,g w v)=0 := Finset.sum_eq_zero
      (fun w _=>hg0 w v (fun h=>hnU v hv h.2.1))
    change (∑ w∈W,(R v w+g v w-g w v))=b v
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hgback]
    change ((∑ w∈U∪T,R v w)+(∑ w∈U∪T,g v w))-0=b v
    rw [Finset.sum_union hd,Finset.sum_union hd,hR0,hgu,hgT]
    change 0+divOn T R v+(b v-divOn T R v+0)-0=b v
    ring

#print axioms pred_succCyclic
#print axioms rimValue_support
#print axioms rimValue_div
#print axioms absorb_even_rim
end P074
