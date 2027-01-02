import Q810CounterexampleRootCounts
import Q810CounterexampleCavityComponents
import Q810CounterexampleCavityAverages
import Q810CounterexampleCavityTail
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Q810.Counterexample
open Finset SimpleGraph
open scoped BigOperators Classical

theorem rootAvg_le {V : Type*} [DecidableEq V] (U : Finset V)
    (f g : Finset V→ℚ) (h : ∀ S⊆U, f S≤g S) :
    avg U f≤avg U g := by
  unfold avg
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun S hS=>h S (Finset.mem_powerset.mp hS)))
    (pow_nonneg (by decide : (0:ℚ)≤2) _)

theorem rootAvg_add {V : Type*} [DecidableEq V] (U : Finset V)
    (f g : Finset V→ℚ) :
    avg U (fun S=>f S+g S)=avg U f+avg U g := by
  simp [avg,Finset.sum_add_distrib,add_div]

theorem rootAvg_sum {V I : Type*} [DecidableEq V] (U : Finset V) (T : Finset I)
    (f : I→Finset V→ℚ) :
    avg U (fun S=>∑ q∈T,f q S)=∑ q∈T,avg U (f q) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

theorem rootCandidates_mass_le {n : ℕ} (Y : CoverData n) :
    1+(∑ q∈rootCandidates Y,(1/2:ℚ)^(rootWord q).length)≤51 := by
  classical
  let I:Finset Arc:=(Finset.univ : Finset Arc).filter (fun a=>a.val.2=Y.typ Y.root)
  have hs:(∑ q∈rootCandidates Y,(1/2:ℚ)^(rootWord q).length)=
      (1/2:ℚ)*(∑ a∈I,pathMass n a):=by
    unfold rootCandidates
    change (∑ q∈I.sigma (nodes n),(1/2:ℚ)^(rootWord q).length)=_
    rw [Finset.sum_sigma]
    calc
      _ = ∑ a∈I,∑ p∈nodes n a,(1/2:ℚ)^p.length*(1/2:ℚ) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro p hp
        simp [rootWord,pow_succ]
      _ = ∑ a∈I,pathMass n a*(1/2:ℚ) := by
        apply Finset.sum_congr rfl
        intro a ha
        unfold pathMass
        rw [Finset.sum_mul]
      _ = _ := by rw [←Finset.sum_mul,mul_comm]
  have hsum:(∑ a∈I,pathMass n a)≤∑ a∈I,cavityA a:=
    Finset.sum_le_sum (fun a _=>pathMass_le a n)
  have hle:=add_le_add_left (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℚ)≤1/2)) 1
  have hroot:1+(1/2:ℚ)*(∑ a∈I,cavityA a)=51:=by
    change rootTreeMean (Y.typ Y.root)=51
    rw [Y.root_type]
    exact base_table.2.2.2
  rw [hs]
  rw [←hroot]
  simpa only [add_comm] using hle

theorem avg_rootIndexGood_le {n : ℕ} (Y : CoverData n) (q : Σ _ : Arc,List BaseV) :
    avg (Finset.univ.erase Y.root)
      (fun S=>if rootIndexGood Y (insert Y.root S) q then 1 else 0)
      ≤ (1/2:ℚ)^(rootWord q).length := by
  classical
  let T:=traceSet Y Y.root (rootWord q)
  by_cases h : T.card=(rootWord q).length ∧ Y.root∉T
  · have hsub:T⊆(Finset.univ.erase Y.root):=by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun he=>h.2 (he ▸ hx),Finset.mem_univ _⟩
    have hh:∀ S:Finset (Fin n), rootIndexGood Y (insert Y.root S) q ↔ T⊆S:=by
      intro S
      change (T.card=(rootWord q).length ∧ Y.root∉T ∧ T⊆insert Y.root S) ↔ T⊆S
      constructor
      · intro hg x hx
        obtain he|hs:=Finset.mem_insert.mp (hg.2.2 hx)
        · exact (h.2 (he ▸ hx)).elim
        · exact hs
      · intro hs
        exact ⟨h.1,h.2,fun x hx=>Finset.mem_insert_of_mem (hs hx)⟩
    have he:avg (Finset.univ.erase Y.root)
        (fun S=>if rootIndexGood Y (insert Y.root S) q then 1 else 0)=
        (1/2:ℚ)^T.card:=by
      rw [←avg_subset_indicator hsub]
      apply avg_congr
      intro S _
      by_cases hs:T⊆S <;> simp [(hh S),hs]
    rw [he,h.1]
  · have hh:∀ S:Finset (Fin n), ¬rootIndexGood Y (insert Y.root S) q:=by
      intro S hg
      exact h ⟨hg.1,hg.2.1⟩
    have he:avg (Finset.univ.erase Y.root)
        (fun S=>if rootIndexGood Y (insert Y.root S) q then 1 else 0)=0:=by
      unfold avg
      simp [hh]
    rw [he]
    exact pow_nonneg (by norm_num) _

theorem rootMean_upper {n : ℕ} (Y : CoverData n) : rootMean Y≤51 := by
  classical
  let U:Finset (Fin n):=Finset.univ.erase Y.root
  have hle:avg U (fun S=>(compSize Y.G (insert Y.root S) Y.root:ℚ))≤
      avg U (fun S=>(1:ℚ)+(∑ q∈rootCandidates Y,
        if rootIndexGood Y (insert Y.root S) q then (1:ℚ) else 0)):=by
    apply rootAvg_le
    intro S _
    have hh:=compSize_le_rootGoodIndices Y (insert Y.root S)
    have hc:((rootGoodIndices Y (insert Y.root S)).card:ℚ)=
        ∑ q∈rootCandidates Y, if rootIndexGood Y (insert Y.root S) q then (1:ℚ) else 0:=by
      rw [←Finset.sum_filter]
      simp [rootGoodIndices]
    have hb:(compSize Y.G (insert Y.root S) Y.root:ℚ)≤
        1+((rootGoodIndices Y (insert Y.root S)).card:ℚ):=by exact_mod_cast hh
    rw [hc] at hb
    exact hb
  have hsum:avg U (fun S=>(1:ℚ)+(∑ q∈rootCandidates Y,
      if rootIndexGood Y (insert Y.root S) q then (1:ℚ) else 0))≤51:=by
    rw [rootAvg_add,avg_one,rootAvg_sum]
    have h:=Finset.sum_le_sum (s:=rootCandidates Y)
      (fun q _=>avg_rootIndexGood_le Y q)
    apply le_trans _ (rootCandidates_mass_le Y)
    simpa only [add_comm] using add_le_add_left h 1
  have hmean:rootMean Y=avg U (fun S=>(compSize Y.G (insert Y.root S) Y.root:ℚ)):=by
    unfold rootMean condAvg U
    have hu : (Finset.univ \ ({Y.root}:Finset (Fin n))) = Finset.univ.erase Y.root := by
      ext z
      simp
    simp [hu]
  rw [hmean]
  exact hle.trans hsum

theorem rootMean_lower {n : ℕ} (Y : CoverData n) : 25≤rootMean Y := by
  classical
  have hbase:base.Adj (Y.typ Y.root) 0:=by
    rw [Y.root_type]
    decide
  obtain ⟨y,⟨hxy,hy⟩,_⟩:=Y.lift_neigh Y.root 0 hbase
  let a:=arcOf Y hxy
  have hfree:(pathDomain a).image (liftEnd Y Y.root)⊆Finset.univ \ ({Y.root}∪∅):=by
    intro z hz
    have hh:z∈wordImage Y hxy:=hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro he
    have hzroot:z=Y.root:=by simpa using he
    exact root_not_wordImage Y hxy (hzroot ▸ hh)
  have hinj:Set.InjOn (liftEnd Y Y.root) (pathDomain a:Set (List BaseV)):=
    wordDomain_inj Y hxy
  have hmean:=condAvg_goodVia a (liftEnd Y Y.root) hinj {Y.root} ∅ hfree
  have hle:condAvg {Y.root} ∅ (goodVia a (liftEnd Y Y.root))≤rootMean Y:=by
    unfold rootMean
    unfold condAvg
    apply rootAvg_le
    intro S _
    rw [goodVia_word Y hxy]
    change (wordGoodCount Y hxy ({Y.root}∪S):ℚ)≤(compSize Y.G ({Y.root}∪S) Y.root:ℚ)
    exact_mod_cast wordGoodCount_le_compSize Y hxy Y.G (keepsAway_self Y y)
      ({Y.root}∪S) (by simp)
  rw [hmean] at hle
  exact (cavity_goal.2.2 a).trans hle

theorem root_mean : RootMeanGoal := by
  intro n Y
  exact ⟨rootMean_lower Y,rootMean_upper Y⟩

#print axioms rootCandidates_mass_le
#print axioms avg_rootIndexGood_le
#print axioms rootMean_upper
#print axioms rootMean_lower
#print axioms root_mean
end Q810.Counterexample
