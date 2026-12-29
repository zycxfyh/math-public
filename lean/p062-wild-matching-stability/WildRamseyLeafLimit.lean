import WildRamseyLeafTransfer
import WildRamseyApexForest

namespace WildRamseyLeafLimit
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseyMaximumBridge
open WildRamseyOriginalDensity WildRamseyTwoLayer WildRamseyRecurrenceLimit
open WildRamseyLeafAttachment WildRamseyLeafTransfer
noncomputable section
variable {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- A target containing any edge needs at least two host vertices for
the actual native wild least threshold. No matching-immunity assumption. -/
theorem W_ge_two_of_edge (H : SimpleGraph Z) (he : ∃x y,H.Adj x y) (n : ℕ) :
    2≤W H n := by
  obtain ⟨x,y,hxy⟩ := he
  obtain ⟨M,hm⟩ := maximum_exists (X:=Fin (W H n))
  obtain ⟨i,f,hfi,hfa⟩ := (W_least H n).1 M hm
    (fun _ _=>⟨0,by omega⟩) (fun _ _=>rfl)
  have hd := (hfa x y hxy).1
  have hv : (f x).val≠(f y).val := fun h=>hd (Fin.ext h)
  have hx := (f x).isLt
  have hy := (f y).isLt
  omega

/-- Analytic transport across a same-colour polynomial comparison, with
explicit exponential ordinary lower bound on the seed. This also applies
to a seed which is already an attachment extension and no longer is
matching-immune. The graph embedding handles both actual least numbers. -/
theorem pointwise_of_same_colour (G : SimpleGraph Y) (H : SimpleGraph Z)
    (he : Embeds H G) (hedge : ∃x y,H.Adj x y) (b : ℕ)
    (hR : ∀ n, R G n≤(2*((n+1)*b)+1)*(R H n-1)+1)
    (hExp : ∀ n,2^n+1≤R H n)
    (hbase : Tendsto (fun n=>B H (n+1)/A H (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) := by
  let C : ℝ := Real.log ((2*(2*b+1):ℕ):ℝ)
  let L (n : ℕ) : ℝ := C+Real.log ((n+1:ℕ):ℝ)
  have hC : 0≤C := by
    dsimp [C]
    exact Real.log_nonneg (by exact_mod_cast (show 1≤2*(2*b+1) by omega))
  have hLn (n : ℕ) : 0≤L n := by
    exact add_nonneg hC (Real.log_nonneg (by exact_mod_cast (show 1≤n+1 by omega)))
  have h2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hmono (n : ℕ) := copy_numbers G H he n
  have hW (n : ℕ) : 2≤W H n := W_ge_two_of_edge H hedge n
  have hRH (n : ℕ) : 2≤R H n := (hW n).trans (W_le_R H n)
  have hRG (n : ℕ) : 2≤R G n := (hRH n).trans (hmono n).1
  have hWG (n : ℕ) : 2≤W G n := (hW n).trans (hmono n).2
  have hAH (n : ℕ) : 0<A H n := Real.log_pos (by exact_mod_cast (show 1<R H n by have h:=hRH n;omega))
  have hAG (n : ℕ) : 0<A G n := Real.log_pos (by exact_mod_cast (show 1<R G n by have h:=hRG n;omega))
  have hAmono (n : ℕ) : A H n≤A G n := by
    apply Real.log_le_log
    · exact_mod_cast (show 0<R H n by have h:=hRH n;omega)
    · exact_mod_cast (hmono n).1
  have hBmono (n : ℕ) : B H n≤B G n := by
    apply Real.log_le_log
    · exact_mod_cast (show 0<W H n by have h:=hW n;omega)
    · exact_mod_cast (hmono n).2
  have hBH (n : ℕ) : B H n≤A H n := by
    apply Real.log_le_log
    · exact_mod_cast (show 0<W H n by have h:=hW n;omega)
    · exact_mod_cast W_le_R H n
  have hBG (n : ℕ) : B G n≤A G n := by
    apply Real.log_le_log
    · exact_mod_cast (show 0<W G n by have h:=hWG n;omega)
    · exact_mod_cast W_le_R G n
  have hden (n : ℕ) : ((n+1:ℕ):ℝ)*Real.log 2≤A H (n+1) := by
    have h := hExp (n+1)
    have hc : (2:ℝ)^(n+1)≤(R H (n+1):ℝ) := by
      exact_mod_cast (show 2^(n+1)≤R H (n+1) by omega)
    have hh := Real.log_le_log (by positivity : 0<(2:ℝ)^(n+1)) hc
    rw [Real.log_pow] at hh
    exact hh
  have hdelta (n : ℕ) : A G (n+1)-A H (n+1)≤L n := by
    let q := 2*((n+2)*b)+1
    have hq : 1≤q := by dsimp [q];omega
    have hr := hRH (n+1)
    have hh : R G (n+1)≤q*R H (n+1) := by
      calc
        R G (n+1)≤q*(R H (n+1)-1)+1 := hR (n+1)
        _≤q*(R H (n+1)-1)+q := Nat.add_le_add_left hq _
        _=q*(R H (n+1)-1+1) := by rw [Nat.mul_add,Nat.mul_one]
        _=q*R H (n+1) := congrArg (q * ·) (by omega)
    have hq' : q≤(2*(2*b+1))*(n+1) := by
      calc
        q = (2*b)*(n+2)+1 := by dsimp [q];ring
        _ ≤ (2*b)*(n+2)+(n+2) := by omega
        _ = (2*b+1)*(n+2) := by ring
        _ ≤ (2*b+1)*(2*(n+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = (2*(2*b+1))*(n+1) := by ring
    have hbnd : R G (n+1)≤((2*(2*b+1))*(n+1))*R H (n+1) :=
      hh.trans (Nat.mul_le_mul_right _ hq')
    have hcast : (R G (n+1):ℝ)≤((2*(2*b+1):ℕ):ℝ)*((n+1:ℕ):ℝ)*(R H (n+1):ℝ) := by
      exact_mod_cast hbnd
    have hlog := Real.log_le_log (by exact_mod_cast (show 0<R G (n+1) by have h:=hRG (n+1);omega)) hcast
    have hbpos : 0<((2*(2*b+1):ℕ):ℝ) := by positivity
    have hnpos : 0<((n+1:ℕ):ℝ) := by positivity
    have hRpos : 0<(R H (n+1):ℝ) := by exact_mod_cast (show 0<R H (n+1) by omega)
    rw [Real.log_mul (ne_of_gt (mul_pos hbpos hnpos)) (ne_of_gt hRpos),
      Real.log_mul (ne_of_gt hbpos) (ne_of_gt hnpos)] at hlog
    unfold A
    dsimp [L,C]
    linarith
  have hbound (n : ℕ) :
      0≤1-B G (n+1)/A G (n+1) ∧
      1-B G (n+1)/A G (n+1)≤
        (1-B H (n+1)/A H (n+1))+
          L n/(((n+1:ℕ):ℝ)*Real.log 2) := by
    have ha := hAG (n+1)
    have hb := hAH (n+1)
    have hd := hdelta n
    have hm := hBmono (n+1)
    have hnonneg : 0≤(A H (n+1)-B H (n+1))+L n :=
      add_nonneg (sub_nonneg.mpr (hBH (n+1))) (hLn n)
    have hdenpos : 0<((n+1:ℕ):ℝ)*Real.log 2 := by positivity
    refine ⟨sub_nonneg.mpr ((div_le_one ha).mpr (hBG (n+1))),?_⟩
    calc
      1-B G (n+1)/A G (n+1) = (A G (n+1)-B G (n+1))/A G (n+1) := by
        rw [sub_div,div_self (ne_of_gt ha)]
      _ ≤ ((A H (n+1)-B H (n+1))+L n)/A G (n+1) :=
        div_le_div_of_nonneg_right (by linarith) ha.le
      _ ≤ ((A H (n+1)-B H (n+1))+L n)/A H (n+1) :=
        div_le_div_of_nonneg_left hnonneg hb (hAmono (n+1))
      _ = (1-B H (n+1)/A H (n+1))+L n/A H (n+1) := by
        rw [add_div,sub_div,div_self (ne_of_gt hb)]
      _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (hLn n) hdenpos (hden n)) _
  have hnat' : Tendsto (fun n : ℕ=>n+1) atTop atTop :=
    tendsto_atTop.2 (fun b=>(eventually_ge_atTop b).mono (fun n hn=>by omega))
  have hnat : Tendsto (fun n : ℕ=>((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnat'
  have hinv := tendsto_inv_atTop_zero.comp hnat
  have hconst : Tendsto (fun n : ℕ=>C/((n+1:ℕ):ℝ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ=>C) atTop (𝓝 C) := tendsto_const_nhds
    simpa [div_eq_mul_inv] using hc.mul hinv
  have hlogdivR : Tendsto (fun x : ℝ=>Real.log x/x) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlogdiv := hlogdivR.comp hnat
  have hpenalty : Tendsto (fun n : ℕ=>L n/(((n+1:ℕ):ℝ)*Real.log 2)) atTop (𝓝 0) := by
    simpa only [L,div_mul_eq_div_div,add_div,add_zero,zero_div,Function.comp_apply] using
      (hconst.add hlogdiv).div_const (Real.log 2)
  have h1 : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hseed : Tendsto (fun n=>1-B H (n+1)/A H (n+1)) atTop (𝓝 0) := by
    simpa only [sub_self] using h1.sub hbase
  have hsum : Tendsto (fun n=>(1-B H (n+1)/A H (n+1))+
      L n/(((n+1:ℕ):ℝ)*Real.log 2)) atTop (𝓝 0) := by
    simpa only [add_zero] using hseed.add hpenalty
  have hdef : Tendsto (fun n=>1-B G (n+1)/A G (n+1)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · exact Eventually.of_forall (fun n=>(hbound n).1)
    · exact Eventually.of_forall (fun n=>(hbound n).2)
  simpa using h1.sub hdef

/-- Propagation from any seed satisfying pointwise stability and an
exponential ordinary lower bound. G need not itself be matching-immune;
each genuine leaf can create a matching cut. -/
theorem leaf_pointwise (G : SimpleGraph Y) (C : Finset Y)
    (hC : C.Nonempty) (hsize : 2≤Fintype.card Y)
    (hnoIso : ∀ x : (C : Set Y),∃y : (C : Set Y),(G.induce (C : Set Y)).Adj x y)
    (horder : LeafTail G C Finset.univ)
    (hExp : ∀n,2^n+1≤R (G.induce (C : Set Y)) n)
    (hbase : Tendsto (fun n=>B (G.induce (C : Set Y)) (n+1)/
      A (G.induce (C : Set Y)) (n+1)) atTop (𝓝 1)) :
    Tendsto (fun n=>B G (n+1)/A G (n+1)) atTop (𝓝 1) := by
  obtain ⟨u,hu⟩ := hC
  obtain ⟨v,hv⟩ := hnoIso ⟨u,hu⟩
  exact pointwise_of_same_colour G _ (seed_embeds G C) ⟨_,_,hv⟩
    (Fintype.card Y-2)
    (fun n=>(leaf_R_bound G C ⟨u,hu⟩ hsize hnoIso horder n).2) hExp hbase

/-- Literal original pointwise theorem for trees attached to any previously
verified matching-immune one-apex-forest seed. The full graph may have
matching cuts. No universal-vertex assumption on the seed apex. -/
theorem apex_leaf_pointwise (G : SimpleGraph Y) (C : Finset Y)
    (hC : C.Nonempty) (hsize : 2≤Fintype.card Y)
    (hnoIso : ∀ x : (C : Set Y),∃y : (C : Set Y),(G.induce (C : Set Y)).Adj x y)
    (horder : LeafTail G C Finset.univ) (a : (C : Set Y))
    (ha : ((G.induce (C : Set Y)).induce {y|y≠a}).IsAcyclic)
    (hm : 2≤Fintype.card {y : (C : Set Y) // y≠a})
    (hn : Nonbipartite (G.induce (C : Set Y)))
    (hi : MatchingImmune (G.induce (C : Set Y))) :
    Tendsto (fun n=>Real.log (W G (n+1):ℝ)/Real.log (R G (n+1):ℝ)) atTop (𝓝 1) := by
  apply leaf_pointwise G C hC hsize hnoIso horder
    (exponential_R _ hn hi)
  exact WildRamseyApexForest.apex_forest_pointwise _ a ha hm hn hi

/-- Positive zero-attachment check: the numbers are genuinely invariant
when the seed is the entire graph, not just bounded by a loose factor. -/
theorem univ_same_numbers (G : SimpleGraph Y) (n : ℕ) :
    R (G.induce ((Finset.univ : Finset Y) : Set Y)) n=R G n ∧
    W (G.induce ((Finset.univ : Finset Y) : Set Y)) n=W G n := by
  let C : Finset Y := Finset.univ
  have he : Embeds G (G.induce (C : Set Y)) :=
    ⟨fun x=>⟨x,Finset.mem_univ _⟩,fun _ _ h=>congrArg Subtype.val h,fun _ _ h=>h⟩
  have h1 := copy_numbers G _ (seed_embeds G C) n
  have h2 := copy_numbers _ G he n
  exact ⟨le_antisymm h1.1 h2.1,le_antisymm h1.2 h2.2⟩

#print axioms W_ge_two_of_edge
#print axioms pointwise_of_same_colour
#print axioms leaf_pointwise
#print axioms apex_leaf_pointwise
#print axioms univ_same_numbers
#check apex_leaf_pointwise
end
end WildRamseyLeafLimit
