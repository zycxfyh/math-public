import LovaszFourNinePairProfiles

/- UNCOMPILED candidate: exact graph-independent negative PM cuts.
If M0 is unique at omitted root0, then no other actual matching can
disagree with M0 on a subset closed under the two partner involutions
and disjoint from both missing roots. Switching to that matching only
on the subset would produce a second actual matching at root0.
The computable closure procedure is NOT trusted to characterize all
alternating cycles. Its returned set is explicitly checked for closure,
root exclusion and a disagreement, which suffice for soundness. -/
namespace LovaszMin.FourNineCycleCuts
open FourNineReduction FourNineCNF FourNineSorted FourNineUnique FourNineUniqueCNF
open FourNineFirstThree FourNinePairProfiles
open Std.Sat
open Classical
noncomputable section

def expand (m n : W9→W9) (S : Finset W9) : Finset W9 :=
  (S∪S.image m)∪S.image n

def reached (m n : W9→W9) : Finset W9 :=
  (List.range 9).foldl (fun S _=>expand m n S) {root9 0}

def candidateOutside (m n : W9→W9) : Finset W9 :=
  Finset.univ \ reached m n

def CycleCertificate (m n : W9→W9) (i : Test) (S : Finset W9) : Prop :=
  root9 0∉S ∧ root9 i∉S ∧
  (∀ v∈S,m v∈S) ∧ (∀ v∈S,n v∈S) ∧
  ∃ v∈S,m v≠n v

instance (m n : W9→W9) (i : Test) (S : Finset W9) :
    Decidable (CycleCertificate m n i S) := by unfold CycleCertificate;infer_instance

def rejects (p : Fin 3) (i : Test) (k : Index) : Bool :=
  let m := mateAt 0 (profileIndex p)
  let n := mateAt i k
  if i=0 then decide (∃ v : W9,m v≠n v)
  else decide (CycleCertificate m n i (candidateOutside m n))

/-- Sound regardless of how S was discovered. -/
theorem closed_cycle_switch {g : Graph 9} {m n : W9→W9} {i : Test} {S : Finset W9}
    (hm : Matching g (fixed9 0) m) (hn : Matching g (fixed9 i) n)
    (h : CycleCertificate m n i S) :
    ∃ p : W9→W9,Matching g (fixed9 0) p ∧ p≠m := by
  rcases h with ⟨h0,hi,hmc,hnc,x,hx,hxne⟩
  let p : W9→W9 := fun v=>if v∈S then n v else m v
  have hc (v : W9) (hv : v∉S) : m v∉S := by
    intro hmS
    have hS := hmc (m v) hmS
    rw [BasisCatalog.mate_involution hm] at hS
    exact hv hS
  have hp : Matching g (fixed9 0) p := by
    constructor
    · intro v hv
      have he : v=root9 0 := (Option.some.inj hv).symm
      subst v
      simpa [p,h0] using hm.1 _ rfl
    · intro v hv
      by_cases hvs : v∈S
      · have hnon : fixed9 i≠some v := fun h=>hi ((Option.some.inj h).symm ▸ hvs)
        have hns := hnc v hvs
        obtain ⟨_,hinv,hedge⟩ := hn.2 v hnon
        refine ⟨?_,by simpa [p,hvs,hns] using hinv,by simpa [p,hvs] using hedge⟩
        intro he
        have eq : root9 0=n v := by simpa [p,hvs,fixed9] using Option.some.inj he
        exact h0 (eq.symm ▸ hns)
      · have hms := hc v hvs
        simpa [p,hvs,hms] using hm.2 v hv
  refine ⟨p,hp,?_⟩
  intro he
  have hw := congrArg (fun f=>f x) he
  exact hxne (by simpa [p,hx] using hw.symm)

theorem rejected_not_matching {g : Graph 9} {ms : Test→W9→W9}
    (p : Fin 3) (i : Test) (k : Index)
    (h0 : UniqueRoot g ms 0)
    (hm : Matching g (fixed9 0) (mateAt 0 (profileIndex p)))
    (hc : rejects p i k=true) :
    ¬ Matching g (fixed9 i) (mateAt i k) := by
  intro hn
  by_cases he : i=0
  · subst i
    have hh : ∃v : W9,mateAt 0 (profileIndex p) v≠mateAt 0 k v := by simpa [rejects] using hc
    obtain ⟨x,hx⟩ := hh
    exact hx (congrArg (fun f=>f x) ((h0 _ hm).trans (h0 _ hn).symm))
  · have hh : CycleCertificate (mateAt 0 (profileIndex p)) (mateAt i k) i
        (candidateOutside (mateAt 0 (profileIndex p)) (mateAt i k)) := by
      simpa [rejects,he] using hc
    obtain ⟨new,hnew,hne⟩ := closed_cycle_switch hm hn hh
    exact hne ((h0 _ hnew).trans (h0 _ hm).symm)

def cycleCuts (p : Fin 3) : Form :=
  allTests.flatMap fun i=> (allIndices.filter (rejects p i)).map fun k=>[neg (.pm i k)]

def typedCycleCuts (p : Fin 3) : CNF Atom :=
  ⟨((cycleCuts p).map CNF.Clause.ofLiterals).toArray⟩

theorem cycleCuts_ok {g : Graph 9} {ms : Test→W9→W9}
    (p : Fin 3) (hu : UniqueRoot g ms 0)
    (hm : Matching g (fixed9 0) (mateAt 0 (profileIndex p))) :
    ok (valuation g) (cycleCuts p) := by
  intro c hc
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  have hr := (List.mem_filter.mp hk).2
  exact ⟨neg (.pm i k),by simp,neg_of_not_true
    (fun h=>rejected_not_matching p i k hu hm hr ((value_pm _ _ _).mp h))⟩

theorem typedCycleCuts_eval {g : Graph 9} {ms : Test→W9→W9}
    (p : Fin 3) (hu : UniqueRoot g ms 0)
    (hm : Matching g (fixed9 0) (mateAt 0 (profileIndex p))) :
    (typedCycleCuts p).eval (valuation g)=true := by
  change CNF.Sat (valuation g) (typedCycleCuts p)
  apply CNF.sat_of_all_mem_sat
  intro c hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp (CNF.Internal.mem_iff.mp hc))
  obtain ⟨x,hx,hv⟩ := cycleCuts_ok p hu hm l hl
  exact CNF.Clause.sat_iff_exists_mem_eq.mpr ⟨x,by simpa [←CNF.Clause.mem_literals_iff] using hx,hv⟩

def strongProfileCNF (p : Fin 3) : CNF Nat :=
  profileCNF p ++ CNF.relabel number (typedCycleCuts p)

theorem original_bad9_to_strong_profileSAT (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hv : 5≤(High9 g).card) :
    ∃ (p : Fin 3) (a : Nat→Bool),(strongProfileCNF p).eval a=true := by
  obtain ⟨p,G,haG,hmG,hvG,⟨ms,hs,hu⟩,hp⟩ := original_bad9_to_pair_profile g ds ha hm hv
  refine ⟨p,extAssign G ms,?_⟩
  rw [strongProfileCNF,CNF.eval_append,profileCNF,CNF.eval_append,CNF.eval_append,cnf,
    CNF.eval_relabel,CNF.eval_relabel,CNF.eval_relabel,extAssign_base G ms,extAssign_all G ms,
    typed_eval_of_ok _ (actual_bad_fixed_ok G haG hmG hvG),
    typedFirstExtra_eval G ms hu,unitPM_ok G ms p hp,
    typedCycleCuts_eval p (hu 0 (by decide)) hp]
  rfl

theorem original9_of_all_strong_profiles_unsat
    (h : ∀ p : Fin 3,(strongProfileCNF p).Unsat)
    (g : Graph 9) (ds : Test→Option W9) (ha : AdmissibleT g ds)
    (hm : MinimalT g ds) : (High9 g).card≤4 := by
  by_contra hn
  obtain ⟨p,a,ha'⟩ := original_bad9_to_strong_profileSAT g ds ha hm (by omega)
  rw [h p a] at ha'
  contradiction

#print axioms closed_cycle_switch
#print axioms rejected_not_matching
#print axioms cycleCuts_ok
#print axioms original_bad9_to_strong_profileSAT
#print axioms original9_of_all_strong_profiles_unsat
end
end LovaszMin.FourNineCycleCuts