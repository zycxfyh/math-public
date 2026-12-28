import LovaszElevenPair
import LovaszFourNineThreeUniqueChord

/- Reuses the native Mathlib path construction in the previously
   kernel-verified LovaszBasisPath, with the strictly weaker pair
   uniqueness/disjointness premises appropriate for t=4.
   No graph enumeration. -/
namespace LovaszMin.BasisCatalog
open Classical
noncomputable section
variable {n : ℕ} {g : Graph n} {q : I→Fin n} {ms : I→Fin n→Fin n}
    (hm : ∀ i,Matching g (some (q i)) (ms i))

local notation "H" => twoColor ms hm
include hm

theorem pair_diff_reachable (hq : Function.Injective q)
    (hu : ∀ p,Matching g (some (q 1)) p→p=ms 1)
    (v : Fin n) (hdiff : ms 2 v≠ms 1 v) : (H).Reachable (q 2) v := by
  by_contra hv
  let C := fun x => (H).Reachable (q 2) x
  have hc2 : C (q 2) := SimpleGraph.Reachable.refl _
  have hc1 : C (q 1) := two_holes_connected hm hq
  have cm (x) (i:I) (hi:i=1∨i=2) : C x ↔ C (ms i x) := by
    constructor
    · intro hx
      exact hx.trans (color_step_reachable hm x i hi)
    · intro hx
      exact hx.trans (color_step_reachable hm x i hi).symm
  let p : Fin n→Fin n := fun x => if C x then ms 1 x else ms 2 x
  have hp : Matching g (some (q 1)) p := by
    refine ⟨?_,?_⟩
    · intro x hx
      have he := Option.some.inj hx
      subst x
      simp [p,hc1,(hm 1).1 _ rfl]
    · intro x hx
      by_cases hcx:C x
      · have hc := (cm x 1 (Or.inl rfl)).mp hcx
        simpa [p,hcx,hc] using (hm 1).2 x hx
      · have hcx2 : some (q 2)≠some x := by
          intro hd
          have he := Option.some.inj hd
          subst x
          exact hcx hc2
        have hc := not_congr (cm x 2 (Or.inr rfl)) |>.mp hcx
        obtain ⟨hn,hi,he⟩ := (hm 2).2 x hcx2
        refine ⟨?_,by simpa [p,hcx,hc] using hi,by simpa [p,hcx] using he⟩
        intro hd
        have eq := Option.some.inj hd
        have eq' : q 1=ms 2 x := by simpa [p,hcx] using eq
        have hc' : C (ms 2 x) := eq' ▸ hc1
        exact hc hc'
  have he := hu p hp
  exact hdiff (by simpa [p,show ¬C v from hv] using congrArg (fun f=>f v) he)

/-- Obtain the original finite sequence of consecutive vertices using
Mathlib's actual simple path API, and prove its support is full.
Internal vertices' two neighbors are exactly their two color mates.
The endpoint has only the mate of its non-missing color. -/
theorem pair_diff_path (hq : Function.Injective q)
    (hu : ∀ p,Matching g (some (q 1)) p→p=ms 1)
    : ∃ w : (H).Walk (q 2) (q 1), w.IsPath ∧
      ∀ x, (∃ k ≤ w.length, w.getVert k=x) ↔ ms 2 x≠ms 1 x := by
  obtain ⟨w,hpath⟩ := (two_holes_connected hm hq).exists_isPath
  have hlen : 0 < w.length := by
    by_contra h
    have h0 : w.length=0 := by omega
    have he := w.getVert_length
    rw [h0,w.getVert_zero] at he
    exact (by decide : (2:I)≠1) (hq he)
  let P := fun x => ∃ k ≤ w.length, w.getVert k=x
  have hfirst : P (q 2) := ⟨0,by omega,w.getVert_zero⟩
  have hclosed (x y) (hx:P x) (hxy:(H).Adj x y) : P y := by
    obtain ⟨k,hk,rfl⟩ := hx
    by_cases hk0 : k=0
    · subst k
      have h0 := w.adj_getVert_succ hlen
      rw [w.getVert_zero] at h0 hxy
      have hf := (mate_fixed_iff (hm 2) (q 2)).mpr rfl
      have next : w.getVert 1=ms 1 (q 2) := by
        rcases h0.2 with he|he
        · exact he.symm
        · exact False.elim (h0.1 (hf.symm.trans he))
      rcases hxy.2 with hy|hy
      · exact ⟨1,by omega,next.trans hy⟩
      · exact False.elim (hxy.1 (hf.symm.trans hy))
    by_cases hkL:k=w.length
    · subst k
      have hprev := w.adj_getVert_succ (i:=w.length-1) (by omega)
      have hstep : w.length-1+1=w.length := by omega
      rw [hstep,w.getVert_length] at hprev
      rw [w.getVert_length] at hxy
      have hprev' := hprev.symm
      have hf := (mate_fixed_iff (hm 1) (q 1)).mpr rfl
      have pre : w.getVert (w.length-1)=ms 2 (q 1) := by
        rcases hprev'.2 with he|he
        · exact False.elim (hprev'.1 (hf.symm.trans he))
        · exact he.symm
      rcases hxy.2 with hy|hy
      · exact False.elim (hxy.1 (hf.symm.trans hy))
      · exact ⟨w.length-1,by omega,pre.trans hy⟩
    have hnext := w.adj_getVert_succ (i:=k) (by omega)
    have hprev := w.adj_getVert_succ (i:=k-1) (by omega)
    have hstep : k-1+1=k := by omega
    rw [hstep] at hprev
    have hprev' := hprev.symm
    have hneq : w.getVert (k-1)≠w.getVert (k+1) := by
      intro hh
      have hbad := hpath.getVert_injOn (show k-1 ≤ w.length by omega)
        (show k+1 ≤ w.length by omega) hh
      omega
    rcases hprev'.2 with hpr|hpr <;> rcases hnext.2 with hnx|hnx
    · exact False.elim (hneq (hpr.symm.trans hnx))
    · rcases hxy.2 with hy|hy
      · exact ⟨k-1,by omega,hpr.symm.trans hy⟩
      · exact ⟨k+1,by omega,hnx.symm.trans hy⟩
    · rcases hxy.2 with hy|hy
      · exact ⟨k+1,by omega,hnx.symm.trans hy⟩
      · exact ⟨k-1,by omega,hpr.symm.trans hy⟩
    · exact False.elim (hneq (hpr.symm.trans hnx))
  refine ⟨w,hpath,?_⟩
  intro x
  constructor
  · rintro ⟨k,hk,rfl⟩ he
    by_cases hzero:k=0
    · subst k
      rw [w.getVert_zero] at he
      have h := w.adj_getVert_succ hlen
      rw [w.getVert_zero] at h
      have hf := (mate_fixed_iff (hm 2) (q 2)).mpr rfl
      rcases h.2 with hh|hh
      · exact h.1 (hf.symm.trans (he.trans hh))
      · exact h.1 (hf.symm.trans hh)
    by_cases hend:k=w.length
    · subst k
      rw [w.getVert_length] at he
      have h := w.adj_getVert_succ (i:=w.length-1) (by omega)
      rw [show w.length-1+1=w.length by omega,w.getVert_length] at h
      have hh := h.symm
      have hf := (mate_fixed_iff (hm 1) (q 1)).mpr rfl
      rcases hh.2 with hh'|hh'
      · exact hh.1 (hf.symm.trans hh')
      · exact hh.1 (hf.symm.trans (he.symm.trans hh'))
    have hnext := w.adj_getVert_succ (i:=k) (by omega)
    have hprev := w.adj_getVert_succ (i:=k-1) (by omega)
    rw [show k-1+1=k by omega] at hprev
    have hp := hprev.symm
    have hneq : w.getVert (k-1)≠w.getVert (k+1) := by
      intro hh
      have hbad := hpath.getVert_injOn (show k-1≤w.length by omega) (show k+1≤w.length by omega) hh
      omega
    rcases hp.2 with hh|hh <;> rcases hnext.2 with hh'|hh'
    · exact hneq (hh.symm.trans hh')
    · exact hneq (hh.symm.trans (he.symm.trans hh'))
    · exact hneq (hh.symm.trans (he.trans hh'))
    · exact hneq (hh.symm.trans hh')
  · intro hv
    have hr := pair_diff_reachable hm hq hu x hv
    have hseq := (SimpleGraph.reachable_iff_reflTransGen (G:=H) _ _).mp hr
    change P x
    clear hr hv
    induction hseq with
    | refl => exact hfirst
    | tail _ hstep ih => exact hclosed _ _ ih hstep


#print axioms pair_diff_reachable
#print axioms pair_diff_path
end
end LovaszMin.BasisCatalog
