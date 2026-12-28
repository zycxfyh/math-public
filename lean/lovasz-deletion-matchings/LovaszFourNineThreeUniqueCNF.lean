import LovaszFourNineThreeUniqueFinish
import LovaszFourNineUniqueCNF

/- The exact U>=3 cut extends the previously qualified U>=2 formula
   by the six positive binary clauses over the four root-uniqueness
   atoms. Existing variable numbering and all base gates unchanged.
   No UNSAT is asserted here and no solver has been run on this formula. -/
namespace LovaszMin.FourNineThreeUniqueCNF
open FourNineReduction FourNineCNF FourNineSorted FourNineUnique FourNineUniqueCNF
open FourNineThreeUniqueFinish
open Std.Sat
open Classical
noncomputable section

def pairTotal : List C :=
  allTests.flatMap fun i => (allTests.filter fun j=>decide (i<j)).map fun j =>
    [(.inr i,true),(.inr j,true)]

def typedPairTotal : CNF A := ⟨(pairTotal.map CNF.Clause.ofLiterals).toArray⟩
def unique3CNF : CNF Nat := strongerCNF ++ CNF.relabel extNumber typedPairTotal

theorem unique_pair_positive (g : Graph 9) (ms : Test→W9→W9)
    (h3 : 3≤(uniqueSet g ms).card) {i j : Test} (hne : i≠j) :
    UniqueRoot g ms i∨UniqueRoot g ms j := by
  by_contra! hn
  have hcomp : ((uniqueSet g ms)ᶜ).card≤1 := by
    have hsum := Finset.card_add_card_compl (uniqueSet g ms)
    simp only [Fintype.card_fin] at hsum
    omega
  have hi : i∈(uniqueSet g ms)ᶜ := by simpa [uniqueSet] using hn.1
  have hj : j∈(uniqueSet g ms)ᶜ := by simpa [uniqueSet] using hn.2
  have h2 := Finset.one_lt_card.mpr ⟨i,hi,j,hj,hne⟩
  omega

theorem typedPairTotal_eval (g : Graph 9) (ms : Test→W9→W9)
    (h3 : 3≤(uniqueSet g ms).card) :
    typedPairTotal.eval (extVal g ms)=true := by
  change CNF.Sat (extVal g ms) typedPairTotal
  apply CNF.sat_of_all_mem_sat
  intro c hc
  have hm : c∈(pairTotal.map CNF.Clause.ofLiterals).toArray := CNF.Internal.mem_iff.mp hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hm)
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  have hlt : i<j := by simpa using (List.mem_filter.mp hj).2
  rcases unique_pair_positive g ms h3 (ne_of_lt hlt) with h|h
  · exact CNF.Clause.sat_iff_exists_mem_eq.mpr
      ⟨(.inr i,true),by simp [←CNF.Clause.mem_literals_iff],by simp [extVal,h]⟩
  · exact CNF.Clause.sat_iff_exists_mem_eq.mpr
      ⟨(.inr j,true),by simp [←CNF.Clause.mem_literals_iff],by simp [extVal,h]⟩

theorem original_bad9_to_three_unique (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hh : 5≤(High9 g).card) :
    ∃ G : Graph 9, AdmissibleT G fixed9 ∧ MinimalT G fixed9 ∧
      5≤(High9 G).card ∧ ∃ ms : Test→W9→W9,
      (∀ i,Matching G (fixed9 i) (ms i)) ∧ 3≤(uniqueSet G ms).card := by
  obtain ⟨G,ha',hm',hh'⟩ := original_bad9_to_fixed g ds ha hm hh
  let ms := fun i=>Classical.choose (ha' i)
  have hs : ∀ i,Matching G (fixed9 i) (ms i) := fun i=>Classical.choose_spec (ha' i)
  exact ⟨G,ha',hm',hh',ms,hs,at_least_three_unique9_fixed hs hm' hh'⟩

theorem original_bad9_to_unique3SAT (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hh : 5≤(High9 g).card) :
    ∃ a : Nat→Bool,unique3CNF.eval a=true := by
  obtain ⟨G,ha',hm',hh'⟩ := original_bad9_to_fixed g ds ha hm hh
  obtain ⟨H,haH,hmH,hhH,hor⟩ := fixed9_to_ordered G ha' hm' hh'
  let ms := fun i=>Classical.choose (haH i)
  have hs : ∀ i,Matching H (fixed9 i) (ms i) := fun i=>Classical.choose_spec (haH i)
  have h3 := at_least_three_unique9_fixed hs hmH hhH
  refine ⟨extAssign H ms,?_⟩
  rw [unique3CNF,CNF.eval_append,strongerCNF,CNF.eval_append,sortedCNF,CNF.eval_append,cnf,
    CNF.eval_relabel,CNF.eval_relabel,CNF.eval_relabel,CNF.eval_relabel]
  rw [extAssign_base H ms,extAssign_all H ms,
    typed_eval_of_ok _ (actual_bad_fixed_ok H haH hmH hhH),
    typed_sym_eval _ (sym_ok H hor),typedExtra_eval H ms (by omega),typedPairTotal_eval H ms h3]
  rfl

theorem original9_of_unique3_unsat (h : unique3CNF.Unsat)
    (g : Graph 9) (ds : Test→Option W9) (ha : AdmissibleT g ds)
    (hm : MinimalT g ds) : (High9 g).card≤4 := by
  by_contra hn
  obtain ⟨a,ha'⟩ := original_bad9_to_unique3SAT g ds ha hm (by omega)
  rw [h a] at ha'
  contradiction

#print axioms unique_pair_positive
#print axioms typedPairTotal_eval
#print axioms original_bad9_to_three_unique
#print axioms original_bad9_to_unique3SAT
#print axioms original9_of_unique3_unsat
end
end LovaszMin.FourNineThreeUniqueCNF
