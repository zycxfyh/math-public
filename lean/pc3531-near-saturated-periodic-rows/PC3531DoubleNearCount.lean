/- UNCOMPILED: stars-and-bars consumer by ordered image, no transfer matrix. -/
import PC3531DoubleNearEquiv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

namespace PC3531

-- Reverse symbol order and add index: a weakly decreasing word becomes a
-- strict increasing sequence in Fin (L+m), for length m+1.
def shiftWeak {L m : ℕ} (w : WeakRow L m) (i : Fin (m+1)) : Fin (L+m) :=
  ⟨L-1-(w.val i).val+i.val,by have := (w.val i).isLt; have := i.isLt; omega⟩

theorem shiftWeak_strict {L m : ℕ} (w : WeakRow L m) : StrictMono (shiftWeak w) := by
  intro i j hij
  have hh := w.property (le_of_lt hij)
  change (w.val j).val ≤ (w.val i).val at hh
  change i.val<j.val at hij
  change L-1-(w.val i).val+i.val < L-1-(w.val j).val+j.val
  omega

theorem strictGap_mono {L m : ℕ} (f : Fin (m+1) → Fin (L+m)) (hf : StrictMono f) :
    Monotone (fun i => ((f i).val:ℤ)-(i.val:ℤ)) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have h := hf (Fin.castSucc_lt_succ (i := i))
  change (f i.castSucc).val < (f i.succ).val at h
  change ((f i.castSucc).val:ℤ)-(i.val:ℤ) ≤ ((f i.succ).val:ℤ)-((i.val+1:ℕ):ℤ)
  omega

theorem strictGap_bounds {L m : ℕ} (f : Fin (m+1) → Fin (L+m)) (hf : StrictMono f)
    (i : Fin (m+1)) : i.val≤(f i).val ∧ (f i).val-i.val<L := by
  have hm := strictGap_mono f hf
  have hz : (0 : Fin (m+1)) ≤ i := Fin.zero_le _
  have h0 := hm hz
  have hl : i ≤ Fin.last m := Fin.le_last _
  have h1 := hm hl
  change ((f 0).val:ℤ)-0≤((f i).val:ℤ)-(i.val:ℤ) at h0
  change ((f i).val:ℤ)-(i.val:ℤ)≤((f (Fin.last m)).val:ℤ)-(m:ℤ) at h1
  have := (f (Fin.last m)).isLt
  omega

def unshiftWeak {L m : ℕ} (f : Fin (m+1) → Fin (L+m)) (hf : StrictMono f) : WeakRow L m :=
  ⟨fun i => ⟨L-1-((f i).val-i.val),by have := strictGap_bounds f hf i; omega⟩, by
    intro i j hij
    have h := strictGap_mono f hf hij
    change ((f i).val:ℤ)-(i.val:ℤ) ≤ ((f j).val:ℤ)-(j.val:ℤ) at h
    have h0 := strictGap_bounds f hf i
    have h1 := strictGap_bounds f hf j
    change L-1-((f j).val-j.val) ≤ L-1-((f i).val-i.val)
    omega⟩

theorem shift_unshift {L m : ℕ} (f : Fin (m+1) → Fin (L+m)) (hf : StrictMono f) :
    shiftWeak (unshiftWeak f hf)=f := by
  funext i
  apply Fin.ext
  change L-1-(L-1-((f i).val-i.val))+i.val=(f i).val
  have := strictGap_bounds f hf i
  omega

theorem unshift_shift {L m : ℕ} (w : WeakRow L m) :
    unshiftWeak (shiftWeak w) (shiftWeak_strict w)=w := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  change L-1-((L-1-(w.val i).val+i.val)-i.val)=(w.val i).val
  have := (w.val i).isLt
  omega

def weakImage {L m : ℕ} (w : WeakRow L m) :
    ↥((Finset.univ : Finset (Fin (L+m))).powersetCard (m+1)) :=
  ⟨Finset.univ.image (shiftWeak w),Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,by rw [Finset.card_image_of_injective _ (shiftWeak_strict w).injective]; simp⟩⟩

noncomputable def weakSubsetEquiv (L m : ℕ) :
    WeakRow L m ≃ ↥((Finset.univ : Finset (Fin (L+m))).powersetCard (m+1)) :=
  Equiv.ofBijective weakImage (by
    constructor
    · intro w u h
      have he := congrArg Subtype.val h
      let s := (weakImage w).val
      have hc := (Finset.mem_powersetCard.mp (weakImage w).property).2
      have hw : shiftWeak w=s.orderEmbOfFin hc :=
        Finset.orderEmbOfFin_unique hc (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
          (shiftWeak_strict w)
      have hu : shiftWeak u=s.orderEmbOfFin hc :=
        Finset.orderEmbOfFin_unique hc (fun i => by
          change shiftWeak u i ∈ (weakImage w).val
          rw [he]
          exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) (shiftWeak_strict u)
      have hfun := hw.trans hu.symm
      apply Subtype.ext
      funext i
      apply Fin.ext
      have hh := congrArg Fin.val (congrFun hfun i)
      change L-1-(w.val i).val+i.val=L-1-(u.val i).val+i.val at hh
      have := (w.val i).isLt
      have := (u.val i).isLt
      omega
    · intro s
      have hc := (Finset.mem_powersetCard.mp s.property).2
      let f := s.val.orderEmbOfFin hc
      refine ⟨unshiftWeak f f.strictMono,Subtype.ext ?_⟩
      change Finset.univ.image (shiftWeak (unshiftWeak f f.strictMono))=s.val
      rw [shift_unshift]
      exact Finset.image_orderEmbOfFin_univ _ _)

theorem doubleNear_table_closed_count (L m : ℕ)
    (hL : (L:Color)=2) (hM : ((((m+1:ℕ):ℤ)-2):Color)=0) :
    cyclicTableCount L (m+1) (((m+1:ℕ):ℤ)-2) =
      3*((m+1)*Nat.choose (L+m) (m+1)) := by
  classical
  rw [cyclic_table_count (by omega) hL (by push_cast at hM ⊢; exact hM)]
  unfold cyclicSeqCount
  rw [← Fintype.card_congr (doubleDataEquiv L m),Fintype.card_prod,Fintype.card_fin,
      Fintype.card_congr (weakSubsetEquiv L m)]
  simp

end PC3531
