import LovaszFourSevenCoordinates
import LovaszBasisCoreClosure

/- Final transport from arbitrary original seven-vertex four tests.
Reuses the qualified coordinate/graph equivalence and native
matching transport rather than introducing a graph framework. -/
namespace LovaszMin.FourSevenFinal
open FourSevenPaths FourSevenFlip FourSevenNormalized FourSevenCount FourSevenSelection
open FourSevenCoordinates
open Classical
noncomputable section

def relabeled (e : W≃W) (g : Graph 7) : Graph 7 := encode e.symm (decode g)

theorem relabeled_adj (e : W≃W) (g : Graph 7) (a b : W) :
    (relabeled e g).adj a b=true ↔ g.adj (e a) (e b)=true :=
  BasisCatalog.encode_relabel_adj e g a b

theorem relabeled_inverse (e : W≃W) (g : Graph 7) : relabeled e.symm (relabeled e g)=g := by
  apply graph_ext
  intro a b
  have h : (relabeled e.symm (relabeled e g)).adj a b=true ↔ g.adj a b=true := by
    rw [relabeled_adj,relabeled_adj]
    simp
  cases h1 : (relabeled e.symm (relabeled e g)).adj a b <;> cases h2 : g.adj a b <;> simp_all

theorem relabeled_degree (e : W≃W) (g :Graph 7) (v : W) :
    degree (relabeled e g) v=degree g (e v) := by
  have h := degree_transport e.symm (decode g) (e v)
  have h' := degree_transport (Equiv.refl W) (decode g) (e v)
  simp only [Equiv.symm_apply_apply] at h
  simpa [relabeled,encode_decode] using h.trans (by simpa [encode_decode] using h'.symm)

theorem relabeled_high_card (e : W≃W) (g : Graph 7) :
    (High (relabeled e g)).card=(High g).card := by
  classical
  have hm : (High (relabeled e g)).map e.toEmbedding = High g := by
    ext v
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change 3≤degree g (e u)
      simpa only [relabeled_degree] using (Finset.mem_filter.mp hu).2
    · intro h
      refine Finset.mem_map.mpr ⟨e.symm v,?_,e.apply_symm_apply v⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simpa only [relabeled_degree,e.apply_symm_apply] using (Finset.mem_filter.mp h).2⟩
  exact (by simpa only [Finset.card_map] using congrArg Finset.card hm)

theorem relabeled_minimalT (e : W≃W) {g : Graph 7} {q : Fin 4→W}
    (hmin : MinimalT g (some∘q)) :
    MinimalT (relabeled e g) (some∘(e.symm∘q)) := by
  classical
  intro a b he
  obtain ⟨i,hi⟩ := hmin (e a) (e b) ((relabeled_adj e g _ _).mp he)
  refine ⟨i,?_⟩
  intro hp
  let G := nativeRemove (decode g) (e a) (e b)
  let Z : Finset W := {q i}
  have hn : NativePerfect G Z := by
    apply (pairing_transport e.symm G Z (some (e.symm (q i)))
      (by intro v; simp [Z,eq_comm])).mpr
    simpa [G,encode_remove,relabeled] using hp
  have hg := (pairing_transport (Equiv.refl W) G Z (some (q i))
    (by intro v; simp [Z,eq_comm])).mp hn
  exact hi (by simpa [G,encode_remove,encode_decode] using hg)

theorem reindex_minimal {g : Graph 7} {q : Fin 4→W} (h : MinimalT g (some∘q))
    (f : Fin 4→Fin 4) (hf : Function.Surjective f) :
    MinimalT g (some∘(q∘f)) := by
  intro a b he
  obtain ⟨i,hi⟩ := h a b he
  obtain ⟨j,hj⟩ := hf i
  exact ⟨j,by simpa [Function.comp_def,hj] using hi⟩

def restReindex (p : Equiv.Perm (Fin 3)) : Fin 4→Fin 4 :=
  Fin.cases 0 (fun i=>(p i).succ)
theorem rest_surjective (p : Equiv.Perm (Fin 3)) :
    Function.Surjective (restReindex p) := by
  intro k
  refine Fin.cases ⟨0,rfl⟩ (fun i=>⟨(p.symm i).succ,?_⟩) k
  simp [restReindex]

theorem rest_injective (p : Equiv.Perm (Fin 3)) :
    Function.Injective (restReindex p) :=
  Finite.injective_iff_surjective.mpr (rest_surjective p)

theorem root_seed_not_root {g : Graph 7} {q : Fin 4→W} (hq : Function.Injective q)
    {ms : Fin 4→W→W} (hm : ∀ i,Matching g (some (q i)) (ms i)) (i : Fin 3) :
    ms i.succ (q 0)≠q 0 := by
  apply matching_noFixed (hm i.succ)
  intro he
  have hh : i.succ=0 := hq (Option.some.inj he)
  exact Fin.succ_ne_zero i hh

theorem root_seed_injective {g : Graph 7} {q : Fin 4→W} {ms : Fin 4→W→W}
    (hm : ∀ i,Matching g (some (q i)) (ms i))
    (hmin : MinimalT g (some∘q)) (hhigh : 3≤degree g (q 0)) :
    Function.Injective (fun i : Fin 3=>ms i.succ (q 0)) := by
  classical
  let A := fun i : Fin 3=>ms i.succ (q 0)
  let S := Finset.univ.image A
  have hsub : Finset.univ.filter (fun v=>g.adj (q 0) v=true) ⊆ S := by
    intro v hv
    have hadj := (Finset.mem_filter.mp hv).2
    obtain ⟨i,hi⟩ := matched_partner_coverT hmin ms hm (q 0) v hadj
    revert hi
    refine Fin.cases ?_ (fun j=>?_) i
    · intro hi
      have hfix := (hm 0).1 (q 0) rfl
      rw [hfix] at hi
      rw [←hi,g.loopless] at hadj
      contradiction
    · intro hi
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hi⟩
  have hcard := Finset.card_le_card hsub
  rw [←FourSmall.degree_eq_filter_card] at hcard
  have hlen : S.card≤3 := by
    have h := Finset.card_image_le (s:=Finset.univ) (f:=A)
    simpa [S] using h
  have he : (Finset.univ.image A).card=(Finset.univ : Finset (Fin 3)).card := by
    change S.card=_
    simp
    omega
  have hh := Finset.card_image_iff.mp he
  intro i j hij
  exact hh (by simp) (by simp) hij

/-- At the chosen high root, derive a real normalized path family
with the SAME four deletion vertices and the SAME minimal graph up
to exact relabeling. All hypotheses of the normalized theorem arise
from previously proved consequences of the original statement. -/
theorem seven_exclusion_labeled (g : Graph 7) (ds : Fin 4→Option W)
    (ha : AdmissibleT g ds) (hmin : MinimalT g ds) : (High g).card≤4 := by
  classical
  by_contra hn
  have hh : 5≤(High g).card := by omega
  obtain ⟨q,hq⟩ := singleton_tests ha
  have hds : ds=some∘q := funext hq
  rw [hds] at ha hmin
  have hqin := roots_injective_of_many_high ha hmin hh
  let ms : Fin 4→W→W := fun i=>Classical.choose (ha i)
  have hm : ∀ i,Matching g (some (q i)) (ms i) :=
    fun i=>Classical.choose_spec (ha i)
  obtain ⟨i0,hhigh,huniq⟩ := exists_high_unique_root hqin hmin hm hh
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
  have hnorm := normalized_high_count_le_four hb hu hminP ht hM htarget
  have hcount := relabeled_high_card e g
  change (High g').card≤4 at hnorm
  change (High g').card=(High g).card at hcount
  omega

theorem four_at_most_seven (n : Nat) (g : Graph n) (ds : Fin 4→Option (Fin n))
    (hn : n≤7) (ha : AdmissibleT g ds) (hm : MinimalT g ds) :
    (Finset.univ.filter (fun v=>3≤degree g v)).card≤4 := by
  by_cases h : n≤6
  · exact FourSmall.four_at_most_six n g ds h ha hm
  · have he : n=7 := by omega
    subst n
    exact seven_exclusion_labeled g ds ha hm

#print axioms relabeled_minimalT
#print axioms root_seed_injective
#print axioms seven_exclusion_labeled
#print axioms four_at_most_seven
end
end LovaszMin.FourSevenFinal

