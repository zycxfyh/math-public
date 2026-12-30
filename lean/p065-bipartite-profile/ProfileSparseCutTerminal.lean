import ProfileSparseCutRectangle
import ProfileCutDefectNative

open scoped BigOperators Classical
open SimpleGraph
namespace SparsePartition.RealPower
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- No same-shore edge when the missing cross count is strictly below
both shore sizes. This does not need a local maximum-cut hypothesis. -/
theorem cutBelowMin_no_inner (G : SimpleGraph (A ⊕ B)) (ht : G.CliqueFree 3)
    (ha : (cutMissingPairs G).card<Fintype.card A)
    (hb : (cutMissingPairs G).card<Fintype.card B) :
    G≤completeBipartiteGraph A B := by
  obtain ⟨S,hS,hcover⟩:=cutInner_small_cover G ht
  rw [Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb] at hS
  have he : S=∅:=Finset.card_eq_zero.mp (by omega)
  intro u v hu
  by_contra hh
  have h:=hcover u v (show (G\completeBipartiteGraph A B).Adj u v from ⟨hu,hh⟩)
  simpa [he] using h

theorem cutZero_complete (G : SimpleGraph (A ⊕ B)) (ht : G.CliqueFree 3)
    (hd : (cutMissingPairs G).card=0) : G=completeBipartiteGraph A B := by
  classical
  apply le_antisymm (cutBelowMin_no_inner G ht
    (by rw [hd]; exact Fintype.card_pos) (by rw [hd]; exact Fintype.card_pos))
  have he : cutMissingPairs G=∅:=Finset.card_eq_zero.mp hd
  have hcross (x : A) (y : B) : G.Adj (.inl x) (.inr y) := by
    by_contra hh
    have hm : (x,y)∈cutMissingPairs G:=by simpa [cutMissingPairs] using hh
    simpa [he] using hm
  intro u v huv
  cases u <;> cases v <;> simp [completeBipartiteGraph] at huv
  · exact hcross _ _
  · exact (hcross _ _).symm

/-- Integer floor guard directly consumes the actual existing finite
cut-defect theorem; no new approximation of maximumValue. -/
theorem finite_sparse_cut_floor_exclusion {k m a d : ℕ} {p B : ℝ}
    (hm : 2≤m) (hp : 1≤p) (ha : 0<a) (hb : a<k*m)
    (hB : maximumValue p k m=some B)
    (G : SimpleGraph (Fin a ⊕ Fin (k*m-a))) (ht : G.CliqueFree 3)
    (hl : CutLocallyMaximal G) (hd : (cutMissingPairs G).card<(d+1)^2)
    (hguard : p*(m.choose 2:ℝ)^(p-1)*
      ((d*((cutMissingPairs G).card/(k*m-a)+(cutMissingPairs G).card/a) : ℕ):ℝ) <
      ((cutMissingPairs G).card:ℝ)*B/((a:ℝ)*((k*m-a : ℕ):ℝ))) :
    ∃ q : Fin a ⊕ Fin (k*m-a)→Fin k,balanced m q ∧ graphCost p G q<B ∧
      (graphCost p G q)^(1/p)<B^(1/p) := by
  letI : Nonempty (Fin a):=⟨⟨0,ha⟩⟩
  letI : Nonempty (Fin (k*m-a)):=⟨⟨0,by omega⟩⟩
  have hE := cutLocal_edges_floor G ht hl hd
  have hEc : ((G\completeBipartiteGraph (Fin a) (Fin (k*m-a))).edgeSet.ncard:ℝ)≤
      ((d*((cutMissingPairs G).card/(k*m-a)+(cutMissingPairs G).card/a) : ℕ):ℝ) := by
    exact_mod_cast (by simpa using hE :
      (G\completeBipartiteGraph (Fin a) (Fin (k*m-a))).edgeSet.ncard≤
        d*((cutMissingPairs G).card/(k*m-a)+(cutMissingPairs G).card/a))
  have hc : 0≤p*(m.choose 2:ℝ)^(p-1):=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  exact finite_cut_defect_below_bipartite_max hm hp ha hb hB G
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hEc hc) hguard)

/-- Simpler factor-one sufficient exclusion from D<(d+1)^2 and positive
missing defect. This is local, not a claim of global triangle-free
stability or of the existence of the indicated cut. -/
theorem finite_sparse_cut_factor_one_exclusion {k m a d : ℕ} {p B : ℝ}
    (hm : 2≤m) (hp : 1≤p) (ha : 0<a) (hb : a<k*m)
    (hB : maximumValue p k m=some B)
    (G : SimpleGraph (Fin a ⊕ Fin (k*m-a))) (ht : G.CliqueFree 3)
    (hl : CutLocallyMaximal G) (hd : (cutMissingPairs G).card<(d+1)^2)
    (hDpos : 0<(cutMissingPairs G).card)
    (hguard : p*(m.choose 2:ℝ)^(p-1)*(d:ℝ)*((k*m:ℕ):ℝ)<B) :
    ∃ q : Fin a ⊕ Fin (k*m-a)→Fin k,balanced m q ∧ graphCost p G q<B ∧
      (graphCost p G q)^(1/p)<B^(1/p) := by
  letI : Nonempty (Fin a):=⟨⟨0,ha⟩⟩
  letI : Nonempty (Fin (k*m-a)):=⟨⟨0,by omega⟩⟩
  let E:=(G\completeBipartiteGraph (Fin a) (Fin (k*m-a))).edgeSet.ncard
  let D:=(cutMissingPairs G).card
  let R : ℝ:=p*(m.choose 2:ℝ)^(p-1)
  let b:=k*m-a
  have hE : (a:ℝ)*(b:ℝ)*(E:ℝ)≤(D:ℝ)*(d:ℝ)*((a:ℝ)+(b:ℝ)) := by
    exact_mod_cast (by simpa [b,E,D] using cutLocal_edges_factor_one G ht hl hd :
      a*b*E≤D*d*(a+b))
  have hs : (a:ℝ)+(b:ℝ)=((k*m:ℕ):ℝ):=by exact_mod_cast (by dsimp [b]; omega : a+b=k*m)
  have hR : 0≤R:=by dsimp [R]; exact mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  have hab : 0<(a:ℝ)*(b:ℝ):=mul_pos (by exact_mod_cast ha) (by exact_mod_cast (by dsimp [b]; omega : 0<b))
  have hD' : 0<(D:ℝ):=by exact_mod_cast hDpos
  have hg : R*(d:ℝ)*((a:ℝ)+(b:ℝ))<B:=by rw [hs]; exact hguard
  have hnew : R*(E:ℝ)<(D:ℝ)*B/((a:ℝ)*(b:ℝ)):=by
    apply (lt_div_iff₀ hab).mpr
    calc
      _=R*((a:ℝ)*(b:ℝ)*(E:ℝ)):=by ring
      _≤R*((D:ℝ)*(d:ℝ)*((a:ℝ)+(b:ℝ))):=mul_le_mul_of_nonneg_left hE hR
      _=(D:ℝ)*(R*(d:ℝ)*((a:ℝ)+(b:ℝ))):=by ring
      _<_:=mul_lt_mul_of_pos_left hg hD'
  exact finite_cut_defect_below_bipartite_max hm hp ha hb hB G hnew

#print axioms cutBelowMin_no_inner
#print axioms cutZero_complete
#print axioms finite_sparse_cut_floor_exclusion
#print axioms finite_sparse_cut_factor_one_exclusion
end
end SparsePartition.RealPower
