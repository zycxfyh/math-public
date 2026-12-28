import LovaszFourSevenHighUnique
import LovaszFourSevenFinal

/- The previous coordinate/path normalization is retained verbatim. The
only changed inputs are the new stronger root/degree consequences and
the terminal degree-sum contradiction. The 317 prequalified finite path
domain is used from its exact archived object, never re-evaluated. -/
namespace LovaszMin.FourSevenStrong
open FourSevenPaths FourSevenFlip FourSevenNormalized FourSevenCount FourSevenSelection
open FourSevenCoordinates FourSevenFinal
open Classical
open scoped BigOperators
noncomputable section

theorem seven_exclusion_strong_labeled (g : Graph 7) (ds : Fin 4→Option W)
    (ha : AdmissibleT g ds) (hmin : MinimalT g ds) : (High g).card≤3 := by
  classical
  by_contra hn
  have hh : 4≤(High g).card := by omega
  obtain ⟨q,hq⟩ := singleton_tests ha
  have hds : ds=some∘q := funext hq
  rw [hds] at ha hmin
  have hqin := FourSevenThreeRoots.four_roots_injective_high7 ha hmin hh
  let ms : Fin 4→W→W := fun i=>Classical.choose (ha i)
  have hm : ∀ i,Matching g (some (q i)) (ms i) :=
    fun i=>Classical.choose_spec (ha i)
  have hdeg := FourSevenUniqueStrong.noleaf_min_degree_two hqin hmin hm hh
  obtain ⟨i0,hhigh,huniq⟩ := FourSevenHighUnique.high_unique_root7 hqin hmin hm hh
  let p0 := Equiv.swap (0:Fin 4) i0
  let q1 := q∘p0
  let ms1 := ms∘p0
  have hq1 : Function.Injective q1 := hqin.comp p0.injective
  have hm1 : ∀ i, Matching g (some (q1 i)) (ms1 i) := fun i=>hm (p0 i)
  have hmin1 : MinimalT g (some∘q1) := reindex_minimal hmin p0 p0.surjective
  have hhigh1 : 3≤degree g (q1 0) := by simpa [q1,p0] using hhigh
  have hu1 : ∀ m,Matching g (some (q1 0)) m→m=ms1 0 := by
    intro m h
    have h' : Matching g (some (q i0)) m := by simpa [q1,p0] using h
    simpa [ms1,p0] using huniq m h'
  let A := fun i : Fin 3=>ms1 i.succ (q1 0)
  have hA : Function.Injective A := root_seed_injective hm1 hmin1 hhigh1
  have hAr : ∀ i,A i≠q1 0 := root_seed_not_root hq1 hm1
  obtain ⟨s,p,e,hr,hcomm,hseed⟩ := seed_normalization (hm1 0) A hA hAr
  let g' := relabeled e g
  let q2 := e.symm∘q1∘restReindex p
  let ms2 := fun i=>BasisCatalog.labelMate e (ms1 (restReindex p i))
  have hq2 : Function.Injective q2 :=
    e.symm.injective.comp (hq1.comp (rest_injective p))
  have hmin2 : MinimalT g' (some∘q2) := by
    exact reindex_minimal (relabeled_minimalT e hmin1) (restReindex p) (rest_surjective p)
  have hm2 : ∀ i,Matching g' (some (q2 i)) (ms2 i) := fun i=>
    BasisCatalog.relabel_matching e (hm1 (restReindex p i))
  have hroot : q2 0=root := by
    change e.symm (q1 0)=root
    rw [←hr,e.symm_apply_apply]
  have hbase : ms2 0=baseMate := by
    funext v
    change e.symm (ms1 0 (e v))=baseMate v
    rw [hcomm,e.symm_apply_apply]
  have hb : Matching g' (some root) baseMate := by
    simpa only [hroot,hbase] using hm2 0
  have hu : ∀ m,Matching g' (some root) m→m=baseMate := by
    intro m mh
    have hx := BasisCatalog.relabel_matching e.symm mh
    change Matching (relabeled e.symm g') (some (e root)) (BasisCatalog.labelMate e.symm m) at hx
    rw [relabeled_inverse,hr] at hx
    have he := hu1 _ hx
    funext v
    apply e.injective
    have he' := congrArg (fun f=>f (e v)) he
    change e (m (e.symm (e v)))=ms1 0 (e v) at he'
    simpa only [e.symm_apply_apply,hcomm] using he'
  have hpath (i : Fin 3) : ∃ t : Tail,
      t∈allTails (start s i) ∧ endpoint (seed s i) t=q2 i.succ ∧
        ms2 i.succ=pathMate (seed s i) t := by
    have hnroot : q2 i.succ≠root := by
      intro he
      have hh := hq2 (he.trans hroot.symm)
      exact Fin.succ_ne_zero i hh
    obtain ⟨a,t,hfit,hf⟩ := normalized_actual_decomposition hnroot hb hu (hm2 i.succ)
    have hfirst : ms2 i.succ root=emb (seed s i) := by
      change e.symm (ms1 (p i).succ (e root))=emb (seed s i)
      rw [hr]
      change e.symm (A (p i))=emb (seed s i)
      rw [←hseed i,e.symm_apply_apply]
    have ha' : a=seed s i := emb_injective (hfit.first.symm.trans hfirst)
    subst a
    exact ⟨t,hfit.valid,hfit.last,hf⟩
  let T : Fin 3→Tail := fun i=>Classical.choose (hpath i)
  let P : Family := ⟨T 0,T 1,T 2⟩
  have hT : ∀ i,P.tail i=T i := by
    exact fin3Cases _ rfl rfl rfl
  have hfit (i : Fin 3) :
      P.tail i∈allTails (start s i) ∧ hole s P i=q2 i.succ ∧
        ms2 i.succ=path s P i := by
    simpa only [hole,target,path,hT,T,endpoint,start] using Classical.choose_spec (hpath i)
  have hd2 : deletions s P=some∘q2 := by
    funext k
    refine Fin.cases ?_ (fun i=>?_) k
    · exact congrArg some hroot.symm
    · exact congrArg some (hfit i).2.1
  have hminP : MinimalT g' (deletions s P) := hd2.symm ▸ hmin2
  have ht : GoodTails s P := fun i=>(hfit i).1
  have hM : TruePaths g' s P := by
    intro i
    rw [(hfit i).2.1,←(hfit i).2.2]
    exact hm2 i.succ
  have htarget : Function.Injective (target s P) := by
    intro i j he
    have hh' : hole s P i=hole s P j := congrArg emb he
    rw [(hfit i).2.1,(hfit j).2.1] at hh'
    exact Fin.succ_inj.mp (hq2 hh')

  have hExtra := normalized_extra_bound hb hu hminP ht hM htarget
  have hlen : (allEdges s P).length≤8 := by
    have h : (allEdges s P).length = 6+(extraEdges s P).length := by
      simp [allEdges,basePairs,indices,Nat.add_assoc] <;> omega
    omega
  have hupper := total_degree_le_twice_length (allEdges s P)
    (all_edges_cover hb hminP ht hM)
  have hlower := FourSevenUniqueStrong.high_degree_sum_lower_two g' (fun v=>by
    rw [relabeled_degree]
    exact hdeg (e v))
  have hcount := relabeled_high_card e g
  change (High g').card=(High g).card at hcount
  change (∑ v : Fin 7,degree g' v)≤2*(allEdges s P).length at hupper
  change 14+(High g').card≤(∑ v : Fin 7,degree g' v) at hlower
  omega

#print axioms seven_exclusion_strong_labeled
end
end LovaszMin.FourSevenStrong
