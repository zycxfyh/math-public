import LovaszFourNineUnionTable

namespace LovaszMin.FourNineUnionSemantics
open FourNineCNF FourNineReduction FourNineUnionTable FourNinePairProfiles
open FourSmall FourNineStrongAudit
open Classical
noncomputable section

abbrev Selection := Test→Index
def selected (a b c d : Index) : Selection :=
  fun i=>if i=0 then a else if i=1 then b else if i=2 then c else d

def tableShape (i : Test) (k : Index) : Bool :=
  (List.finRange 9).all fun v =>
    if fixed9 i=some v then decide (mt i k v=v)
    else decide (fixed9 i≠some (mt i k v) ∧ mt i k (mt i k v)=v)

theorem table_shape_true : ∀ i : Test,∀ k : Index,tableShape i k=true := by
  decide +kernel

theorem mate_shape_true (i : Test) (k : Index) : shape i k=true := by
  have h := table_shape_true i k
  simpa only [tableShape,shape,mt_eq] using h

def edgeIn (n : Nat) (ks : Selection) (u v : W9) : Bool :=
  decide (u≠v) && (List.finRange 4).any (fun i=>
    decide (i.val<n) && decide (mt i (ks i) u=v ∨ mt i (ks i) v=u))

theorem edgeIn_iff (n : Nat) (ks : Selection) (u v : W9) :
    edgeIn n ks u v=true ↔ u≠v ∧ ∃ i : Test,i.val<n ∧
      (mateAt i (ks i) u=v ∨ mateAt i (ks i) v=u) := by
  simp [edgeIn,List.any_eq_true,mt_eq]

theorem edgeIn_sound {g : Graph 9} {ks : Selection}
    (hM : ∀ i,Matching g (fixed9 i) (mateAt i (ks i)))
    {n : Nat} {u v : W9} (h : edgeIn n ks u v=true) : g.adj u v=true := by
  rcases (edgeIn_iff n ks u v).mp h with ⟨hne,i,_,he|he⟩
  · have hd : fixed9 i≠some u := by
      intro h
      exact hne (((hM i).1 _ h).symm.trans he)
    simpa [he] using (hM i).2 u hd |>.2.2
  · have hd : fixed9 i≠some v := by
      intro h
      exact hne.symm (((hM i).1 _ h).symm.trans he)
    exact BasisCatalog.adj_symm (by simpa [he] using (hM i).2 v hd |>.2.2)

theorem full_edge_iff {g : Graph 9} {ks : Selection}
    (hmin : MinimalT g fixed9)
    (hM : ∀ i,Matching g (fixed9 i) (mateAt i (ks i)))
    (u v : W9) : edgeIn 4 ks u v=true ↔ g.adj u v=true := by
  refine ⟨edgeIn_sound hM,?_⟩
  intro he
  obtain ⟨i,hi⟩ := matched_partner_coverT hmin (fun i=>mateAt i (ks i)) hM u v he
  exact (edgeIn_iff 4 ks u v).mpr ⟨BasisCatalog.adj_ne he,i,i.isLt,Or.inl hi⟩

def fits (n : Nat) (ks : Selection) (i : Test) (k : Index) : Bool :=
  (List.finRange 9).all (fun v=> if fixed9 i=some v then true else edgeIn n ks v (mt i k v))

theorem fits_sound {g : Graph 9} {ks : Selection}
    (hM : ∀ i,Matching g (fixed9 i) (mateAt i (ks i)))
    {n : Nat} {i : Test} {k : Index} (h : fits n ks i k=true) :
    Matching g (fixed9 i) (mateAt i k) := by
  apply (match_iff_shape g i k).mpr
  refine ⟨mate_shape_true i k,?_⟩
  intro v hv
  have hret := (mem_remaining _ _).mp hv
  have hh := List.all_eq_true.mp h v (List.mem_finRange v)
  have he : edgeIn n ks v (mt i k v)=true := by simpa [hret] using hh
  simpa only [mt_eq] using edgeIn_sound hM he

def different (i : Test) (k k' : Index) : Bool :=
  (List.finRange 9).any (fun v=>decide (mt i k v≠mt i k' v))

theorem different_sound {i : Test} {k k' : Index} (h : different i k k'=true) :
    mateAt i k≠mateAt i k' := by
  obtain ⟨v,_,hv⟩ := List.any_eq_true.mp h
  have hv' : mt i k v≠mt i k' v := of_decide_eq_true hv
  intro he
  exact hv' (by simp [mt_eq,he])

def prefDegree (n : Nat) (ks : Selection) (u : W9) : Nat :=
  (List.finRange 9).countP (edgeIn n ks u)

theorem prefDegree_eq (n : Nat) (ks : Selection) (u : W9) :
    prefDegree n ks u=(Finset.univ.filter (fun v=>edgeIn n ks u v=true)).card := by
  have hu : (List.finRange 9).toFinset=(Finset.univ : Finset W9) := by
    ext v
    simp
  have h := (finRange_nodup 9).card_eq_countP (P:=fun v=>edgeIn n ks u v=true)
  rw [hu] at h
  simpa [prefDegree] using h.symm

theorem full_degree_exact {g : Graph 9} {ks : Selection}
    (hmin : MinimalT g fixed9)
    (hM : ∀ i,Matching g (fixed9 i) (mateAt i (ks i))) (u : W9) :
    degree g u=prefDegree 4 ks u := by
  rw [degree_eq_filter_card,prefDegree_eq]
  congr 1
  ext v
  simp [full_edge_iff hmin hM]

theorem prefix_degree_upper {g : Graph 9} {ks : Selection}
    (hmin : MinimalT g fixed9)
    (hM : ∀ i,Matching g (fixed9 i) (mateAt i (ks i))) (u : W9) :
    degree g u≤prefDegree 3 ks u+(if u=3 then 0 else 1) := by
  let S := Finset.univ.filter (fun v=>g.adj u v=true)
  let P := Finset.univ.filter (fun v=>edgeIn 3 ks u v=true)
  have hcover (v : W9) (hv : v∈S) :
      v∈P ∨ v=mateAt 3 (ks 3) u := by
    have he := (Finset.mem_filter.mp hv).2
    obtain ⟨i,hi⟩ := matched_partner_coverT hmin (fun i=>mateAt i (ks i)) hM u v he
    by_cases hlt : i.val<3
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(edgeIn_iff 3 ks u v).mpr
        ⟨BasisCatalog.adj_ne he,i,hlt,Or.inl hi⟩⟩)
    · have heq : i=3 := Fin.ext (by have h:=i.isLt;omega)
      subst i
      exact Or.inr hi.symm
  rw [degree_eq_filter_card,prefDegree_eq]
  change S.card ≤ P.card+(if u=3 then 0 else 1)
  by_cases hu : u=3
  · have hsub : S⊆P := by
      intro v hv
      rcases hcover v hv with h|h
      · exact h
      · have hf : mateAt 3 (ks 3) u=u := by subst u;exact (hM 3).1 _ rfl
        have hadj := (Finset.mem_filter.mp hv).2
        rw [h,hf,g.loopless] at hadj
        contradiction
    simpa [hu] using Finset.card_le_card hsub
  · have hsub : S⊆P∪{mateAt 3 (ks 3) u} := by
      intro v hv
      exact Finset.mem_union.mpr ((hcover v hv).imp id Finset.mem_singleton.mpr)
    have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simpa [hu] using hh

def need (u : W9) : Nat := if u.val<4 then 2 else 3

theorem bad_degree_need {g : Graph 9} (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hh : 5≤(High9 g).card) (u : W9) : need u≤degree g u := by
  have h := fixed_bad9_degree_structure ha hm hh
  unfold need
  split
  · exact h.2 u
  · rename_i hn
    exact h.1 u (FourNineNoLowCluster.unmarked_of_nonroot_label u (by omega))

inductive Reject where
  | alt (i : Test) (k : Index)
  | degree (u : W9)
  | fourth (k : Index) (u v : W9)
  deriving Repr

def check (n : Nat) (ks : Selection) : Reject→Bool
  | .alt i k => decide (i.val<3) && decide (i.val<n) &&
      different i k (ks i) && fits n ks i k
  | .degree u => if n=3 then
      decide (prefDegree 3 ks u+(if u=3 then 0 else 1)<need u)
      else if n=4 then decide (prefDegree 4 ks u<need u) else false
  | .fourth k u v => decide (n=4) && edgeIn 4 ks u v &&
      !edgeIn 3 ks u v && fits 4 ks 3 k &&
      decide (mt 3 k u≠v ∧ mt 3 k v≠u)

theorem check_sound {g : Graph 9} {ks : Selection}
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9)
    (hh : 5≤(High9 g).card)
    (hM : ∀ i,Matching g (fixed9 i) (mateAt i (ks i)))
    (hUnique : ∀ i : Test,i.val<3→∀ m,Matching g (fixed9 i) m→m=mateAt i (ks i))
    {n : Nat} {r : Reject} (hc : check n ks r=true) : False := by
  cases r with
  | alt i k =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hi,hn⟩,hd⟩,hf⟩
    exact different_sound hd (hUnique i hi _ (fits_sound hM hf))
  | degree u =>
    have h := bad_degree_need ha hm hh u
    by_cases hn : n=3
    · subst n
      have hbad : prefDegree 3 ks u+(if u=3 then 0 else 1)<need u := by
        simpa [check] using hc
      have h' := prefix_degree_upper hm hM u
      omega
    · by_cases hn' : n=4
      · subst n
        have hbad : prefDegree 4 ks u<need u := by simpa [check] using hc
        have h' := full_degree_exact hm hM u
        omega
      · simp [check,hn,hn'] at hc
  | fourth k u v =>
    simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨_,he⟩,hn⟩,hf⟩,hav,hbv⟩
    have hEdge := edgeIn_sound hM he
    obtain ⟨i,hi⟩ := hm u v hEdge
    by_cases hlt : i.val<3
    · have hmate := FourSmallGeneral.forced_orientation hi (hM i)
      have hp := (edgeIn_iff 3 ks u v).mpr ⟨BasisCatalog.adj_ne hEdge,i,hlt,Or.inl hmate⟩
      rw [hn] at hp
      contradiction
    · have heq : i=3 := Fin.ext (by have h:=i.isLt;omega)
      subst i
      have hM' := fits_sound hM hf
      apply hi
      refine ⟨mateAt 3 k,matching_survives hM' ?_ ?_⟩
      · simpa only [mt_eq] using hav
      · simpa only [mt_eq] using hbv

#print axioms mate_shape_true
#print axioms full_edge_iff
#print axioms prefix_degree_upper
#print axioms check_sound
end
end LovaszMin.FourNineUnionSemantics
