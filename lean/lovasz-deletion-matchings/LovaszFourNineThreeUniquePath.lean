import LovaszFourNineThreeUniqueSizes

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

theorem pair_all_reachable (hq : Function.Injective q)
    (hu : ∀ p,Matching g (some (q 1)) p→p=ms 1)
    (hdiff : ∀ v, v≠q 1→v≠q 2→ms 2 v≠ms 1 v) :
    ∀ v, (H).Reachable (q 2) v := by
  intro v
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
  have hd1 : v≠q 1 := by
    intro he
    exact hv (show C v from he.symm ▸ hc1)
  have hd2 : v≠q 2 := by
    intro he
    exact hv (show C v from he.symm ▸ hc2)
  have hdiffv := hdiff v hd1 hd2
  have hvC : ¬C v := hv
  exact hdiffv (by simpa [p,hvC] using congrArg (fun f=>f v) he)

/-- Obtain the original finite sequence of consecutive vertices using
Mathlib's actual simple path API, and prove its support is full.
Internal vertices' two neighbors are exactly their two color mates.
The endpoint has only the mate of its non-missing color. -/
theorem pair_path (hq : Function.Injective q)
    (hu : ∀ p,Matching g (some (q 1)) p→p=ms 1)
    (hdiff : ∀ v, v≠q 1→v≠q 2→ms 2 v≠ms 1 v) :
    ∃ w : (H).Walk (q 2) (q 1), w.IsPath ∧
      ∀ x, ∃ k ≤ w.length, w.getVert k=x := by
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
  have hr := pair_all_reachable hm hq hu hdiff x
  have hseq := (SimpleGraph.reachable_iff_reflTransGen (G:=H) _ _).mp hr
  change P x
  clear hr
  induction hseq with
  | refl => exact hfirst
  | tail _ hstep ih => exact hclosed _ _ ih hstep

theorem pair_coordinate_exists (hq : Function.Injective q)
    (hu : ∀ p,Matching g (some (q 1)) p→p=ms 1)
    (hdiff : ∀ v, v≠q 1→v≠q 2→ms 2 v≠ms 1 v) :
    ∃ e : Fin n ≃ Fin n, (e ⟨0,by have h:=(q 1).isLt;omega⟩=q 2) ∧
      (e ⟨n-1,by have h:=(q 1).isLt;omega⟩=q 1) ∧
      ∀ (k : ℕ) (hk : k+1 < n),
      ms (pathColor k) (e ⟨k,by omega⟩)=e ⟨k+1,hk⟩ := by
  obtain ⟨w,hw,hall⟩ := pair_path hm hq hu hdiff
  let f : Fin (w.length+1)→Fin n := fun i=>w.getVert i.val
  have finj : Function.Injective f := by
    intro x y h
    apply Fin.ext
    have hx : x.val≤w.length := Nat.le_of_lt_succ x.isLt
    have hy : y.val≤w.length := Nat.le_of_lt_succ y.isLt
    exact hw.getVert_injOn hx hy h
  have fsurj : Function.Surjective f := by
    intro x
    obtain ⟨k,hk,he⟩ := hall x
    exact ⟨⟨k,by omega⟩,he⟩
  let e0 := Equiv.ofBijective f ⟨finj,fsurj⟩
  have hc : w.length+1=n := by simpa using Fintype.card_congr e0
  let e : Fin n≃Fin n := (finCongr hc.symm).trans e0
  refine ⟨e,?_,?_,?_⟩
  · change w.getVert 0=q 2
    exact w.getVert_zero
  · change w.getVert (n-1)=q 1
    rw [show n-1=w.length by omega,w.getVert_length]
  · intro k hk
    change ms (pathColor k) (w.getVert k)=w.getVert (k+1)
    exact twoColor_path_alternates hm hw k (by omega)


#print axioms pair_all_reachable
#print axioms pair_path
#print axioms pair_coordinate_exists
end
end LovaszMin.BasisCatalog

namespace LovaszMin.FourNineThreeUniquePath
open FourNineReduction FourNineCNF FourNineUnique FourNineThreeUniqueCount FourNineThreeUniqueSizes
open Classical
noncomputable section

theorem unique_hamilton_coordinates {g : Graph 9} {ms : Test→W9→W9}
    (hm : ∀i,Matching g (fixed9 i) (ms i)) (hmin : MinimalT g fixed9)
    (hh : 5≤(High9 g).card) (h2 : (uniqueSet g ms).card=2)
    {a b : Test} (hne : a≠b) (ha : UniqueRoot g ms a) (hb : UniqueRoot g ms b) :
    ∃ e : Equiv.Perm W9, e 0=root9 b ∧ e 8=root9 a ∧
      ∀ (k : ℕ) (hk : k+1<9),
        ms (if k%2=0 then a else b) (e ⟨k,by omega⟩)=e ⟨k+1,hk⟩ := by
  have ht : ∀ i j : Test,∃ k : Test,k≠i∧k≠j := by decide
  obtain ⟨c,hca,hcb⟩ := ht a b
  let triple : BasisCatalog.I→Test := fun i=>if i=1 then a else if i=2 then b else c
  have hinj : Function.Injective triple := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [triple,hne,hne.symm,hca,hca.symm,hcb,hcb.symm]
  let q : BasisCatalog.I→W9 := root9 ∘ triple
  let ts : BasisCatalog.I→W9→W9 := ms ∘ triple
  have hmatch (i : BasisCatalog.I) : Matching g (some (q i)) (ts i) := hm (triple i)
  have hq : Function.Injective q := root9_injective.comp hinj
  have hu : ∀ p,Matching g (some (q 1)) p→p=ts 1 := by
    simpa [q,ts,triple,fixed9,UniqueRoot] using ha
  have hdiff : ∀ v, v≠q 1→v≠q 2→ts 2 v≠ts 1 v := by
    intro v hv hw he
    have hd := unique_pair_disjoint hm hmin hh h2 hne ha hb
    rw [Finset.disjoint_left] at hd
    have ha' := selected_mem_of_retained (hm a) (show v≠root9 a from hv)
    have hb' := selected_mem_of_retained (hm b) (show v≠root9 b from hw)
    exact hd ha' (show s(v,ms a v) ∈ selectedEdges (ms b) from by
      rw [show ms a v=ms b v from he.symm]; exact hb')
  obtain ⟨e,hstart,hfinish,hpath⟩ := BasisCatalog.pair_coordinate_exists hmatch hq hu hdiff
  refine ⟨e,hstart,hfinish,?_⟩
  intro k hk
  have h := hpath k hk
  by_cases he : k%2=0 <;> simpa [BasisCatalog.pathColor,he,ts,triple] using h

#print axioms unique_hamilton_coordinates
end
end LovaszMin.FourNineThreeUniquePath
