/- UNCOMPILED: assemble the double-near sector as a cut + antitone word. -/
import PC3531DoubleNearCut

namespace PC3531
open scoped BigOperators

abbrev WeakRow (L m : ℕ) := {w : Fin (m+1) → Fin L // Antitone w}

def doubleData {L m : ℕ} (p : Fin (m+1)) (w : WeakRow L m) : RowData L (m+1) :=
  (fun y => w.val (uncutIndex p y),
   fun y => if y=cutIndex p (Fin.last m) then false else true)

theorem doubleData_sign {L m : ℕ} (p : Fin (m+1)) (w : WeakRow L m) (y : Fin (m+1)) :
    stepInt ((doubleData p w).2 y) =
      if y=cutIndex p (Fin.last m) then (-1:ℤ) else 1 := by
  by_cases h : y=cutIndex p (Fin.last m) <;> simp [doubleData,stepInt,h]

theorem doubleData_ok {L m : ℕ} (p : Fin (m+1)) (w : WeakRow L m) :
    rowDataOK (((m+1:ℕ):ℤ)-2) (doubleData p w) := by
  constructor
  · simp_rw [doubleData_sign]
    exact unique_defect_sum (cutIndex p (Fin.last m))
  · intro y
    let i := uncutIndex p y
    have hy : cutIndex p i=y := cut_right p y
    have hn : cutIndex p (nextRow i)=nextRow y := by rw [cut_next,hy]
    have hi : uncutIndex p (nextRow y)=nextRow i := by
      rw [← hn,cut_left]
    have hvalue : (doubleData p w).1 (nextRow y)=w.val (nextRow i) := by
      change w.val (uncutIndex p (nextRow y))=_
      rw [hi]
    have hvalue' : (doubleData p w).1 y=w.val i := rfl
    by_cases hlast : i=Fin.last m
    · have hz : y=cutIndex p (Fin.last m) := by rw [← hy,hlast]
      have hstep : nextRow i=0 := by rw [hlast,next_last]
      have hle : w.val i≤w.val (nextRow i) := by
        rw [hstep]
        exact w.property (by change (0 : Fin (m+1)).val ≤ i.val; simp)
      constructor
      · intro _
        simp [doubleData,stepInt,hz]
      · intro hc
        rw [hvalue,hvalue'] at hc
        exact False.elim ((not_lt_of_ge hle) hc)
    · have hz : y≠cutIndex p (Fin.last m) := by
        intro h
        exact hlast ((cutEquiv p).injective (hy.trans h))
      have hlt : i.val+1<m+1 := by
        by_contra hn'
        apply hlast
        apply Fin.ext
        change i.val = m
        have := i.isLt
        omega
      have hle : w.val (nextRow i)≤w.val i :=
        w.property (by change i.val≤(nextRow i).val; simp [nextRow,hlt])
      constructor
      · intro hc
        rw [hvalue,hvalue'] at hc
        exact False.elim ((not_lt_of_ge hle) hc)
      · intro _
        simp [doubleData,stepInt,hz]

theorem doubleData_injective {L m : ℕ} :
    Function.Injective (fun z : Fin (m+1) × WeakRow L m => doubleData z.1 z.2) := by
  rintro ⟨p,w⟩ ⟨q,u⟩ he
  have hk : cutIndex p (Fin.last m)=cutIndex q (Fin.last m) := by
    have h := congrArg (fun s : RowData L (m+1) => s.2 (cutIndex p (Fin.last m))) he
    simp only [doubleData,if_pos rfl] at h
    by_contra hn
    simp [hn] at h
  have hpq : p=q := by
    have h := congrArg nextRow hk
    simpa only [cut_last] using h
  subst q
  have hw : w=u := by
    apply Subtype.ext
    funext i
    have h := congrArg (fun s : RowData L (m+1) => s.1 (cutIndex p i)) he
    simpa only [doubleData,cut_left] using h
  subst u
  rfl

theorem doubleData_surjective {L m : ℕ} (s : RowData L (m+1))
    (hs : rowDataOK (((m+1:ℕ):ℤ)-2) s) :
    ∃ (p : Fin (m+1)) (w : WeakRow L m), doubleData p w=s := by
  obtain ⟨k,hk⟩ := double_near_unique_negative s hs
  let p := nextRow k
  let w : WeakRow L m :=
    ⟨fun i => s.1 (cutIndex p i),cut_data_antitone s hs k hk⟩
  have hlast : cutIndex p (Fin.last m)=k :=
    (nextRow_bijective (m+1)).1 (cut_last p)
  refine ⟨p,w,Prod.ext ?_ ?_⟩
  · funext y
    change s.1 (cutIndex p (uncutIndex p y))=s.1 y
    rw [cut_right]
  · funext y
    change (if y=cutIndex p (Fin.last m) then false else true)=s.2 y
    rw [hlast]
    by_cases hy : y=k
    · subst y
      simp [(hk k).mpr rfl]
    · have hh : s.2 y=true := by
        cases h : s.2 y with
        | true => rfl
        | false => exact False.elim (hy ((hk y).mp h))
      simp [hy,hh]

noncomputable def doubleDataEquiv (L m : ℕ) :
    Fin (m+1) × WeakRow L m ≃ {s : RowData L (m+1) // rowDataOK (((m+1:ℕ):ℤ)-2) s} :=
  Equiv.ofBijective (fun z => ⟨doubleData z.1 z.2,doubleData_ok z.1 z.2⟩)
    ⟨fun _ _ h => doubleData_injective (congrArg Subtype.val h),
     fun s => by
       obtain ⟨p,w,h⟩ := doubleData_surjective s.val s.property
       exact ⟨(p,w),Subtype.ext h⟩⟩

end PC3531
