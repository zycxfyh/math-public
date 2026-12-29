import LovaszElevenWalk

namespace LovaszMin.BasisCatalog
open Classical
noncomputable section
variable {n : Nat} {g : Graph n} {q : I→Fin n} {ms : I→Fin n→Fin n}

structure SharedPairPath (q : I→Fin n) (ms : I→Fin n→Fin n) (m : Nat) where
  e : Fin (2*m+1) ↪ Fin n
  start : e ⟨0,by omega⟩=q 2
  finish : e ⟨2*m,by omega⟩=q 1
  follows : ∀ k (hk:k<2*m),
    ms (pathColor k) (e ⟨k,by omega⟩)=e ⟨k+1,by omega⟩
  diff : ∀ v, v∈Set.range e ↔ ms 2 v≠ms 1 v

/-- Exact generic alternating-path normalization. This reuses the already
checked native Mathlib path extraction (which was itself generic in n);
no bound on how many pairs the two selected matchings share. -/
theorem shared_pair_path_exists (hm : ∀ i,Matching g (some (q i)) (ms i))
    (hq : Function.Injective q) (hu : ∀ p,Matching g (some (q 1)) p→p=ms 1) :
    ∃ m : Nat, Nonempty (SharedPairPath q ms m) := by
  obtain ⟨w,hw,hsupport⟩ := pair_diff_path hm hq hu
  have hlen : 0<w.length := by
    by_contra h
    have h0 : w.length=0 := by omega
    have he := w.getVert_length
    rw [h0,w.getVert_zero] at he
    exact (by decide : (2:I)≠1) (hq he)
  have heven : w.length%2=0 := by
    by_contra hn
    let k := w.length-1
    have hk : k<w.length := by omega
    have hkpar : k%2=0 := by unfold k; omega
    have h := twoColor_path_alternates hm hw k hk
    have he : k+1=w.length := by unfold k; omega
    rw [pathColor,if_pos hkpar,he,w.getVert_length] at h
    have hfix := (hm 1).1 (q 1) rfl
    have inv := mate_involution (hm 1) (w.getVert k)
    rw [h,hfix] at inv
    have bad := hw.getVert_injOn (show k≤w.length by omega) (show w.length≤w.length by omega)
      (inv.symm.trans w.getVert_length.symm)
    omega
  let m := w.length/2
  have hL : 2*m=w.length := by unfold m; omega
  let e : Fin (2*m+1) ↪ Fin n :=
    ⟨fun k=>w.getVert k.val,fun a b he=>Fin.ext
      (hw.getVert_injOn (by omega : a.val≤w.length) (by omega : b.val≤w.length) he)⟩
  refine ⟨m,⟨e,w.getVert_zero,?_,?_,?_⟩⟩
  · change w.getVert (2*m)=q 1
    rw [hL,w.getVert_length]
  · intro k hk
    exact twoColor_path_alternates hm hw k (by omega)
  · intro v
    rw [←hsupport]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k.val,by omega,hk⟩
    · rintro ⟨k,hk,he⟩
      exact ⟨⟨k,by omega⟩,he⟩

/-- The complement of the path is exactly the shared mate domain,
and is a fixed-point-free involution in either matching. -/
theorem shared_outside_pair {m : Nat} (P : SharedPairPath q ms m)
    (hm : ∀ i, Matching g (some (q i)) (ms i)) {v : Fin n}
    (hv : v∉Set.range P.e) :
    ms 1 v=ms 2 v ∧ ms 1 v≠v ∧ ms 1 (ms 1 v)=v ∧ ms 1 v∉Set.range P.e := by
  have hsame : ms 1 v=ms 2 v := by
    by_contra h
    exact hv ((P.diff v).mpr (Ne.symm h))
  have hne : ms 1 v≠v := by
    intro hh
    have hr := (mate_fixed_iff (hm 1) v).mp hh
    exact hv ⟨⟨2*m,by omega⟩,P.finish.trans hr.symm⟩
  have h1 := mate_involution (hm 1) v
  have h2 := mate_involution (hm 2) v
  rw [←hsame] at h2
  refine ⟨hsame,hne,h1,?_⟩
  intro he
  exact (P.diff _).mp he (h2.trans h1.symm)

/-- Every normalized consecutive edge is an actual graph edge,
in the correct orientation and with its assigned endpoint color. -/
theorem shared_path_edge {m : Nat} (P : SharedPairPath q ms m)
    (hm : ∀ i, Matching g (some (q i)) (ms i))
    (k : Nat) (hk : k<2*m) :
    g.adj (P.e ⟨k,by omega⟩) (P.e ⟨k+1,by omega⟩)=true := by
  have h := P.follows k hk
  have hn : some (q (pathColor k))≠some (P.e ⟨k,by omega⟩) := by
    intro he
    have hv := (hm (pathColor k)).1 (P.e ⟨k,by omega⟩) he
    rw [h] at hv
    have hh := congrArg Fin.val (P.e.injective hv)
    change k+1=k at hh
    omega
  simpa [h] using ((hm (pathColor k)).2 _ hn).2.2

#print axioms shared_pair_path_exists
#print axioms shared_outside_pair
#print axioms shared_path_edge
end
end LovaszMin.BasisCatalog
