import LovaszFourNineThreeUniqueChord

/- Original near-perfect matchings, actual forced edges and their
   endpoints. Uniqueness is not assumed for the other two deletions. -/
namespace LovaszMin.FourNineThreeUniqueResidual
open FourNineReduction FourNineCNF FourNineUnique FourNineThreeUniqueCount FourNineThreeUniqueSizes
open Classical
noncomputable section

def endpoints (S : Finset (Sym2 W9)) : Finset W9 := S.biUnion Sym2.toFinset

theorem mem_endpoints (S : Finset (Sym2 W9)) (v : W9) :
    v∈endpoints S ↔ ∃ w, s(v,w)∈S := by
  simp only [endpoints,Finset.mem_biUnion,Sym2.mem_toFinset,Sym2.mem_iff_exists]
  constructor
  · rintro ⟨e,he,w,rfl⟩
    exact ⟨w,he⟩
  · rintro ⟨w,hw⟩
    exact ⟨s(v,w),hw,w,rfl⟩

theorem forced_mate_eq {g : Graph 9} {ms : Test→W9→W9} {i : Test}
    (hm : Matching g (fixed9 i) (ms i)) {p : W9→W9} (hp : Matching g (fixed9 i) p)
    {v w : W9} (he : s(v,w)∈forceEdges g ms i) : p v=w ∧ v≠w ∧ v≠root9 i := by
  obtain ⟨u,hu,hedge⟩ := Finset.mem_image.mp he
  rcases (Finset.mem_filter.mp hu).2 with ⟨hl,hforce⟩
  have hpu := forced_orientation hforce hp
  have hi := BasisCatalog.mate_involution hp u
  have hpm : p (ms i u)=u := by rw [←hpu,hi]
  rcases Sym2.eq_iff.mp hedge with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨hpu,ne_of_lt hl,?_⟩
    intro hr
    have hfix := (hm.1 u) (congrArg some hr.symm)
    exact (lt_irrefl u) (by simpa [hfix] using hl)
  · refine ⟨hpm,(ne_of_lt hl).symm,?_⟩
    intro hr
    have hfix := hp.1 (ms i u) (congrArg some hr.symm)
    rw [hfix] at hpm
    exact (ne_of_lt hl).symm hpm

theorem endpoints_force_card_two {g : Graph 9} {ms : Test→W9→W9} {i : Test}
    (hm : Matching g (fixed9 i) (ms i)) (hc : (forceEdges g ms i).card=2) :
    (endpoints (forceEdges g ms i)).card=4 := by
  obtain ⟨e,f,hef,hF⟩ := Finset.card_eq_two.mp hc
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  have he : s(a,b)∈forceEdges g ms i := by rw [hF]; simp
  have hf : s(c,d)∈forceEdges g ms i := by rw [hF]; simp
  obtain ⟨hab,hab',_⟩ := forced_mate_eq hm hm he
  obtain ⟨hcd,hcd',_⟩ := forced_mate_eq hm hm hf
  have hba := BasisCatalog.mate_involution hm a
  have hdc := BasisCatalog.mate_involution hm c
  rw [hab] at hba
  rw [hcd] at hdc
  have hac : a≠c := by
    intro hh
    have hbd : b=d := hab.symm.trans ((congrArg (ms i) hh).trans hcd)
    exact hef (Sym2.eq_iff.mpr (Or.inl ⟨hh,hbd⟩))
  have had : a≠d := by
    intro hh
    have hbc : b=c := hab.symm.trans ((congrArg (ms i) hh).trans hdc)
    exact hef (Sym2.eq_iff.mpr (Or.inr ⟨hh,hbc⟩))
  have hbc : b≠c := by
    intro hh
    have had' : a=d := hba.symm.trans ((congrArg (ms i) hh).trans hcd)
    exact had had'
  have hbd : b≠d := by
    intro hh
    exact hac (hba.symm.trans ((congrArg (ms i) hh).trans hdc))
  rw [hF]
  have hset : endpoints ({s(a,b),s(c,d)} : Finset (Sym2 W9))={a,b,c,d} := by
    ext v
    simp [endpoints,Finset.biUnion_insert,Sym2.toFinset_mk_eq] <;> tauto
  rw [hset]
  simp [hab',hcd',hac,had,hbc,hbd]

def Diff (m n : W9→W9) : Finset W9 := Finset.univ.filter (fun v=>m v≠n v)

theorem diff_mem {m n : W9→W9} {x : W9} : x∈Diff m n ↔ m x≠n x := by
  simp [Diff]

theorem diff_closed_left {g : Graph 9} {r : W9} {m n : W9→W9}
    (hm : Matching g (some r) m) (hn : Matching g (some r) n)
    {x : W9} (hx : x∈Diff m n) : m x∈Diff m n := by
  rw [diff_mem] at hx ⊢
  intro he
  rw [BasisCatalog.mate_involution hm] at he
  have hh := congrArg n he
  rw [BasisCatalog.mate_involution hn] at hh
  exact hx hh.symm

theorem diff_closed_right {g : Graph 9} {r : W9} {m n : W9→W9}
    (hm : Matching g (some r) m) (hn : Matching g (some r) n)
    {x : W9} (hx : x∈Diff m n) : n x∈Diff m n := by
  have h := diff_closed_left hn hm (show x∈Diff n m from diff_mem.mpr (diff_mem.mp hx).symm)
  exact diff_mem.mpr (diff_mem.mp h).symm

theorem exact_residual_four {g : Graph 9} {ms : Test→W9→W9} {i : Test}
    (hm : Matching g (fixed9 i) (ms i)) {p : W9→W9} (hp : Matching g (fixed9 i) p)
    (hne : p≠ms i) (hc : (forceEdges g ms i).card=2) :
    let D := Diff (ms i) p
    D.card=4 ∧ endpoints (forceEdges g ms i) ∪ D = Finset.univ.erase (root9 i) := by
  let D := Diff (ms i) p
  let S := endpoints (forceEdges g ms i)
  have hs : S.card=4 := endpoints_force_card_two hm hc
  have hd : 4≤D.card := disagreement_four hm hp hne.symm
  have hS (v : W9) (hv : v∈S) : v≠root9 i ∧ ms i v=p v := by
    obtain ⟨w,hw⟩ := (mem_endpoints _ _).mp hv
    obtain ⟨h1,_,h2⟩ := forced_mate_eq hm hm hw
    exact ⟨h2,h1.trans (forced_mate_eq hm hp hw).1.symm⟩
  have hD (v : W9) (hv : v∈D) : v≠root9 i := by
    intro hr
    subst v
    exact (diff_mem.mp hv) ((hm.1 _ rfl).trans (hp.1 _ rfl).symm)
  have hdis : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro v hv hw
    exact (diff_mem.mp hw) (hS v hv).2
  have hsub : S∪D ⊆ Finset.univ.erase (root9 i) := by
    intro v hv
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hv with hv|hv
    · exact (hS v hv).1
    · exact hD v hv
  have h8 : (Finset.univ.erase (root9 i)).card=8 := by simp [Finset.card_erase_of_mem]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,hs,h8] at hle
  have hd4 : D.card=4 := by omega
  refine ⟨hd4,Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [Finset.card_union_of_disjoint hdis,hs,hd4,h8]

#print axioms forced_mate_eq
#print axioms endpoints_force_card_two
#print axioms exact_residual_four
end
end LovaszMin.FourNineThreeUniqueResidual
