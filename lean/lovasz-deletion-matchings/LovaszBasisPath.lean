/-
UNCOMPILED candidate: connectedness and actual Mathlib path coordinates
for the union of two distinct uniquely restricted near-perfect matchings.
This removes the structural Along hypothesis of LovaszBasisAlternation.
No graph enumeration. Native Mathlib Walk path selection is reused.
-/
import LovaszBasisAlternation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

namespace LovaszMin.BasisCatalog

open Classical
noncomputable section

theorem mate_involution {n : ℕ} {g : Graph n} {q : Fin n}
    {m : Fin n→Fin n} (hm : Matching g (some q) m) :
    ∀ v, m (m v)=v := by
  intro v
  by_cases hd : some q=some v
  · rw [hm.1 v hd,hm.1 v hd]
  · exact (hm.2 v hd).2.1

theorem mate_fixed_iff {n : ℕ} {g : Graph n} {q : Fin n}
    {m : Fin n→Fin n} (hm : Matching g (some q) m) (v : Fin n) :
    m v=v ↔ v=q := by
  constructor
  · intro he
    by_contra hn
    exact matching_noFixed hm (fun hd=>hn (Option.some.inj hd).symm) he
  · rintro rfl
    exact hm.1 _ rfl

/-- A finite subset closed under a fixed-point-free involution has
even cardinality. This is the same lower/upper matching bijection
used earlier for singleton_deleted_odd_order, generalized to a
closed finset, rather than counting graph cases. -/
theorem closed_involution_even {n : ℕ} (S : Finset (Fin n))
    (m : Fin n→Fin n) (hinv:∀ x,m (m x)=x)
    (hclosed:∀ x∈S,m x∈S) (hn:∀ x∈S,m x≠x) :
    ∃ k : ℕ, S.card=2*k := by
  let L := S.filter (fun x=>x < m x)
  let R := S.filter (fun x=>m x < x)
  have he : L.image m=R := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyS,hlt⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hclosed y hyS,by simpa [hinv] using hlt⟩
    · intro hx
      obtain ⟨hxS,hlt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨m x,Finset.mem_filter.mpr
        ⟨hclosed x hxS,by simpa [hinv] using hlt⟩,hinv x⟩
  have hc : R.card=L.card := by
    rw [←he,Finset.card_image_of_injective]
    intro x y h
    exact (hinv x).symm.trans ((congrArg m h).trans (hinv y))
  have hd : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact lt_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hu : L∪R=S := by
    ext x
    simp only [L,R,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hx
      rcases lt_or_gt_of_ne (hn x hx).symm with hh|hh
      · exact Or.inl ⟨hx,hh⟩
      · exact Or.inr ⟨hx,hh⟩
  have hk := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd] at hk
  exact ⟨L.card,by omega⟩

def twoColor {n : ℕ} {g : Graph n} {q : I→Fin n}
    (ms : I→Fin n→Fin n) (hm : ∀ i,Matching g (some (q i)) (ms i)) :
    SimpleGraph (Fin n) where
  Adj x y := x≠y ∧ (ms 1 x=y ∨ ms 2 x=y)
  symm := by
    constructor
    rintro x y ⟨hne,h|h⟩
    · exact ⟨hne.symm,Or.inl (mate_symm (hm 1) hne h)⟩
    · exact ⟨hne.symm,Or.inr (mate_symm (hm 2) hne h)⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

variable {n : ℕ} {g : Graph n} {q : I→Fin n} {ms : I→Fin n→Fin n}
    (hm : ∀ i,Matching g (some (q i)) (ms i))

local notation "H" => twoColor ms hm
include hm

theorem color_step_reachable (x : Fin n) (i : I) (hi:i=1∨i=2) :
    (H).Reachable x (ms i x) := by
  by_cases he : x=ms i x
  · simpa [←he] using (SimpleGraph.Reachable.refl (G:=H) x)
  · apply SimpleGraph.Adj.reachable
    refine ⟨he,?_⟩
    rcases hi with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The two missed vertices are in the same component: if not, the
component of q2 would have odd cardinality under M2 (one missed
vertex) and even cardinality under M1 (none). -/
theorem two_holes_connected (hq : Function.Injective q) :
    (H).Reachable (q 2) (q 1) := by
  by_contra hn
  let S := Finset.univ.filter (fun x:Fin n => (H).Reachable (q 2) x)
  have memS (x) : x∈S ↔ (H).Reachable (q 2) x := by simp [S]
  have hroot : q 2∈S := (memS _).mpr (SimpleGraph.Reachable.refl _)
  have hother : q 1∉S := fun he=>hn ((memS _).mp he)
  have closed (x) (hx:x∈S) (i:I) (hi:i=1∨i=2) : ms i x∈S :=
    (memS _).mpr (((memS _).mp hx).trans (color_step_reachable hm x i hi))
  have h1 : ∃ k, S.card=2*k := closed_involution_even S (ms 1)
    (mate_involution (hm 1)) (fun x hx=>closed x hx 1 (Or.inl rfl))
    (fun x hx he=>hother (((mate_fixed_iff (hm 1) x).mp he) ▸ hx))
  let T := S.erase (q 2)
  have h2 : ∃ k, T.card=2*k := by
    apply closed_involution_even T (ms 2) (mate_involution (hm 2))
    · intro x hx
      obtain ⟨hn,hxS⟩ := Finset.mem_erase.mp hx
      have hs := closed x hxS 2 (Or.inr rfl)
      have he : ms 2 x≠q 2 := by
        intro he
        have hh := mate_involution (hm 2) x
        rw [he,(mate_fixed_iff (hm 2) _).mpr rfl] at hh
        exact hn hh.symm
      exact Finset.mem_erase.mpr ⟨he,hs⟩
    · intro x hx he
      exact (Finset.mem_erase.mp hx).1 ((mate_fixed_iff (hm 2) x).mp he)
  obtain ⟨k,hk⟩ := h1
  obtain ⟨l,hl⟩ := h2
  have hr : T.card+1=S.card := by
    change (S.erase (q 2)).card+1=S.card
    rw [Finset.card_erase_of_mem hroot]
    have hp := Finset.card_pos.mpr ⟨q 2,hroot⟩
    omega
  omega

/-- All vertices must be in the component of the two holes. On any
other component switch the two colors, preserving the deletion q1;
both colors cover it and give distinct edges. Matching uniqueness
rules out even a single such vertex. -/
theorem twoColor_all_reachable (hq : Function.Injective q)
    (hmin : Minimal g (marks q)) (hs : SingleColor g ms) :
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
  have he := core_matching_unique hmin hm hs 1 hp
  have hdiff : ms 2 v≠ms 1 v := by
    intro he
    have hd : some (q 1)≠some v := by
      intro h
      exact hv ((Option.some.inj h) ▸ hc1)
    have hadj := (hm 1).2 v hd |>.2.2
    have hi := hs v (ms 1 v) hadj 2 1 he rfl
    exact (by decide : (2:I)≠1) hi
  have hvC : ¬C v := hv
  exact hdiff (by simpa [p,hvC] using congrArg (fun f=>f v) he)

/-- Obtain the original finite sequence of consecutive vertices using
Mathlib's actual simple path API, and prove its support is full.
Internal vertices' two neighbors are exactly their two color mates.
The endpoint has only the mate of its non-missing color. -/
theorem twoColor_path (hq : Function.Injective q)
    (hmin : Minimal g (marks q)) (hs : SingleColor g ms) :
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
  have hr := twoColor_all_reachable hm hq hmin hs x
  have hseq := (SimpleGraph.reachable_iff_reflTransGen (G:=H) _ _).mp hr
  change P x
  clear hr
  induction hseq with
  | refl => exact hfirst
  | tail _ hstep ih => exact hclosed _ _ ih hstep

/-- Successive edges of the path alternate, and the first edge has
color 1 because its start is q2. There is no hidden phase shift:
this exactly matches pathColor's even-position convention. -/
theorem twoColor_path_alternates
    {w : (H).Walk (q 2) (q 1)} (hw:w.IsPath) :
    ∀ k, k < w.length → ms (pathColor k) (w.getVert k)=w.getVert (k+1) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hadj := w.adj_getVert_succ hk
    rw [w.getVert_zero] at hadj ⊢
    rcases hadj.2 with h|h
    · simpa [pathColor] using h
    · exact False.elim (hadj.1 (((mate_fixed_iff (hm 2) _).mpr rfl).symm.trans h))
  | succ k ih =>
    intro hk
    have hold := ih (by omega)
    have hnext := w.adj_getVert_succ hk
    have hback : ms (pathColor k) (w.getVert (k+1))=w.getVert k :=
      mate_symm (hm (pathColor k)) (by
        intro he
        have hh := hw.getVert_injOn (show k ≤ w.length by omega)
          (show k+1 ≤ w.length by omega) he
        omega) hold
    have hne : w.getVert k≠w.getVert (k+2) := by
      intro he
      have hh := hw.getVert_injOn (show k ≤ w.length by omega)
        (show k+2 ≤ w.length by omega) he
      omega
    by_cases hpar : k%2=0
    · have hp : (k+1)%2≠0 := by omega
      simp [pathColor,hpar] at hback
      change ms (pathColor (k+1)) (w.getVert (k+1))=w.getVert (k+2)
      simp only [pathColor,if_neg hp]
      rcases hnext.2 with h|h
      · exact False.elim (hne (hback.symm.trans h))
      · exact h
    · have hp : (k+1)%2=0 := by omega
      simp [pathColor,hpar] at hback
      change ms (pathColor (k+1)) (w.getVert (k+1))=w.getVert (k+2)
      simp only [pathColor,if_pos hp]
      rcases hnext.2 with h|h
      · exact h
      · exact False.elim (hne (hback.symm.trans h))

/-- Full coordinate equivalence via the actual path getVert. Its
dimension follows from bijection, not an assumed path length. -/
theorem alternating_coordinate_exists (hq : Function.Injective q)
    (hmin : Minimal g (marks q)) (hs : SingleColor g ms) :
    ∃ e : Fin n ≃ Fin n, ∀ (k : ℕ) (hk : k+1 < n),
      ms (pathColor k) (e ⟨k,by omega⟩)=e ⟨k+1,hk⟩ := by
  obtain ⟨w,hw,hall⟩ := twoColor_path hm hq hmin hs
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
  refine ⟨e,?_⟩
  intro k hk
  change ms (pathColor k) (w.getVert k)=w.getVert (k+1)
  exact twoColor_path_alternates hm hw k (by omega)

#print axioms closed_involution_even
#print axioms two_holes_connected
#print axioms twoColor_all_reachable
#print axioms twoColor_path
#print axioms twoColor_path_alternates
#print axioms alternating_coordinate_exists

end
end LovaszMin.BasisCatalog
