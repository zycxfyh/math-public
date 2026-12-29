/- UNCOMPILED candidate. Exact five-core structure following removal of
four disjoint length-two marked leaf arms. Imports the already kernel
verified original five-vertex bound; no new graph census. -/
import LovaszSevenStrongAudit
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace LovaszMin.ThirteenArmCore
open Classical
open scoped BigOperators
noncomputable section

def attachmentCount {C : Type*} (attach : Fin 4 → C) (v : C) : Nat :=
  ((Finset.univ : Finset (Fin 4)).filter (fun i => attach i = v)).card

/-- The precise core consequence of the original admissible and minimal
four singleton tests, with each original core vertex degree at least
three after adding the indicated leaf arms. The conclusion records a
universal center and the actual fixed-point-free involution on peripheral
labels, hence exactly two disjoint peripheral edges. -/
theorem five_core_bowtie {C : Type*} [Fintype C]
    (K : SimpleGraph C) (attach : Fin 4 → C)
    (hn : Fintype.card C = 5)
    (ha : ∀ i, NativePerfect K {attach i})
    (hm : ∀ a b, K.Adj a b → ∃ i, ¬NativePerfect (nativeRemove K a b) {attach i})
    (hfloor : ∀ v, 3 ≤ K.degree v + attachmentCount attach v) :
    ∃ h : C, ∃ m : Fin 4 → Fin 4,
      Function.Injective attach ∧ (∀ i, attach i ≠ h) ∧
      (∀ v, K.Adj h v ↔ v ≠ h) ∧
      Function.Involutive m ∧ (∀ i, m i ≠ i) ∧
      ∀ i j, K.Adj (attach i) (attach j) ↔ j = m i := by
  classical
  let X := Finset.univ.image attach
  let H := Finset.univ.filter (fun v => 3 ≤ K.degree v)
  have hH : H.card ≤ 1 :=
    SevenStrongAudit.original_order_five K (fun i => {attach i}) hn
      (fun _ => by simp)
      (fun i => (nativePerfect_iff_subgraphMatching _ _).mp (ha i))
      (fun a b he => by
        obtain ⟨i,hi⟩ := hm a b he
        exact ⟨i,fun hh => hi ((nativePerfect_iff_subgraphMatching _ _).mpr hh)⟩)
  have hXbound : X.card ≤ 4 := by
    have h := Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := attach)
    simpa [X] using h
  have hcomp : (Finset.univ \ X).card = 5 - X.card := by simp [Finset.card_sdiff,hn]
  have hzero (v : C) (hv : v ∉ X) : attachmentCount attach v = 0 := by
    have he : (Finset.univ.filter fun i => attach i=v) = ∅ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty]
      exact iff_false_intro (fun hi => hv (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))
    simp [attachmentCount,he]
  have hsub : (Finset.univ \ X) ⊆ H := by
    intro v hv
    have h := hfloor v
    rw [hzero v (Finset.mem_sdiff.mp hv).2,add_zero] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hlow := Finset.card_le_card hsub
  have hXcard : X.card = 4 := by omega
  have hInj : Function.Injective attach := by
    have he : (Finset.univ.image attach).card = (Finset.univ : Finset (Fin 4)).card := by simpa [X] using hXcard
    exact fun i j h => (Finset.card_image_iff.mp he) (Finset.mem_univ i) (Finset.mem_univ j) h
  obtain ⟨h,hh⟩ := Finset.card_eq_one.mp (show (Finset.univ \ X).card=1 by omega)
  have hnh : h ∉ X := (Finset.mem_sdiff.mp (by rw [hh]; exact Finset.mem_singleton_self _)).2
  have hmemH : h ∈ H := hsub (by rw [hh]; exact Finset.mem_singleton_self _)
  have hHeq : H={h} := (Finset.eq_of_subset_of_card_le
    ((Finset.singleton_subset_iff).mpr hmemH) (by simpa using hH)).symm
  have hhigh : 3≤K.degree h := (Finset.mem_filter.mp hmemH).2
  have hne (i : Fin 4) : attach i ≠ h := fun he => hnh
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  have hcount (i : Fin 4) : attachmentCount attach (attach i)=1 := by
    have he : (Finset.univ.filter (fun j => attach j=attach i)) = {i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun h=>hInj h,fun h=>congrArg attach h⟩
    simp [attachmentCount,he]
  have hdeg (i : Fin 4) : K.degree (attach i)=2 := by
    have hlo := hfloor (attach i)
    rw [hcount i] at hlo
    have hno : attach i ∉ H := by rw [hHeq,Finset.mem_singleton]; exact hne i
    have hhi : ¬3≤K.degree (attach i) := fun h => hno (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    omega
  have hXeq : Finset.univ.erase h = X := by
    ext v
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro hv
      by_contra hx
      exact hv (by have hm : v∈Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩
                   simpa [hh] using hm)
    · intro hv he
      exact hnh (he ▸ hv)
  have hsumX : (∑ v∈X,K.degree v)=8 := by
    have he : ∀ v∈X,K.degree v=2 := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact hdeg i
    rw [Finset.sum_congr rfl he]
    simp [hXcard]
  have hsum : (∑ v,K.degree v)=8+K.degree h := by
    have he := Finset.sum_erase_add (Finset.univ : Finset C) (fun v=>K.degree v) (Finset.mem_univ h)
    rw [hXeq,hsumX] at he
    exact he.symm
  let N := Finset.univ.filter (K.Adj h)
  have hNc : N.card = K.degree h := by simp only [N,←nativeDegree_eq_mathlib,nativeDegree]
  have hNsub : N⊆Finset.univ.erase h := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨(K.ne_of_adj (Finset.mem_filter.mp hv).2).symm,Finset.mem_univ _⟩
  have hNbound := Finset.card_le_card hNsub
  rw [hNc,hXeq,hXcard] at hNbound
  have hhand := K.sum_degrees_eq_twice_card_edges
  rw [hsum] at hhand
  have hhd : K.degree h=4 := by omega
  have hNeq : N=Finset.univ.erase h := Finset.eq_of_subset_of_card_le hNsub (by rw [hNc,hhd,hXeq,hXcard])
  have hcenter (v : C) : K.Adj h v ↔ v≠h := by
    have he : v∈N ↔ v∈Finset.univ.erase h := by rw [hNeq]
    simpa [N] using he
  have hnbr (i : Fin 4) : ∃! j : Fin 4, K.Adj (attach i) (attach j) := by
    let F := Finset.univ.filter (K.Adj (attach i))
    have hF : F.card=2 := by rw [show F.card=K.degree (attach i) from by simp only [F,←nativeDegree_eq_mathlib,nativeDegree],hdeg i]
    have hf : h∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,((hcenter _).mpr (hne i)).symm⟩
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp (show (F.erase h).card=1 by rw [Finset.card_erase_of_mem hf,hF])
    have hvF : v∈F.erase h := by rw [hv]; exact Finset.mem_singleton_self _
    have hvX : v∈X := by rw [←hXeq]; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hvF).1,Finset.mem_univ _⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hvX
    refine ⟨j,?_,?_⟩
    · change K.Adj (attach i) (attach j); rw [hj]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hvF).2).2
    · intro k hk
      have hkF : attach k∈F.erase h := Finset.mem_erase.mpr ⟨hne k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
      rw [hv,Finset.mem_singleton] at hkF
      exact hInj (hkF.trans hj.symm)
  let m (i : Fin 4) := Classical.choose ((hnbr i).exists)
  have hmAdj (i : Fin 4) : K.Adj (attach i) (attach (m i)) := Classical.choose_spec ((hnbr i).exists)
  have hmUnique (i j : Fin 4) (hj : K.Adj (attach i) (attach j)) : j=m i :=
    (hnbr i).unique hj (hmAdj i)
  exact ⟨h,m,hInj,hne,hcenter,
    fun i=>(hmUnique (m i) i (hmAdj i).symm).symm,
    fun i he=>K.loopless.irrefl _ (he ▸ hmAdj i),
    fun i j=>⟨hmUnique i j,fun he=>he.symm ▸ hmAdj i⟩⟩

end
end LovaszMin.ThirteenArmCore