import LovaszFourNineUnique

/- UNCOMPILED candidate. Extend the actual previously kernel-qualified
sorted CNF with the two-unique-root theorem. No solver, no PM-index
injectivity assumption. Unique root i plus a feasible PM k forces each
of k's four undirected edges, using the EXISTING force variables. This
is stronger and smaller than pairwise at-most-one constraints between
105 PM indices or a prefix counter; duplicate enumerator indices would
be harmless. -/
namespace LovaszMin.FourNineUniqueCNF
open FourNineReduction FourNineCNF FourNineSorted FourNineUnique
open Std.Sat Std.Tactic.BVDecide
open Classical
noncomputable section

abbrev A := Sum Atom Test
abbrev L := A×Bool
abbrev C := List L
def extNumber : A→Nat
  | .inl a=>number a
  | .inr i=>834+i.val

theorem extNumber_bound (a : A) : extNumber a<838 := by
  cases a with
  | inl a => exact (number_bound a).trans (by decide)
  | inr i => have h:=i.isLt; simp [extNumber] <;> omega

theorem extNumber_injective : Function.Injective extNumber := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (number_injective h)
    | inr j => have hb:=number_bound a; simp [extNumber] at h; omega
  | inr i =>
    cases b with
    | inl b => have hb:=number_bound b; simp [extNumber] at h; omega
    | inr j => apply congrArg Sum.inr; apply Fin.ext; simp [extNumber] at h <;> omega

/-- If one singleton deletion has a unique perfect matching, every
edge of any feasible representative of that matching is forced. -/
theorem unique_forces_edge {g : Graph 9} {ms : Test→W9→W9} {i : Test} {k : Index}
    (huniq : UniqueRoot g ms i) (hm : Matching g (fixed9 i) (mateAt i k))
    {u : W9} (hu : u<mateAt i k u) :
    ¬Perfect (removeEdge g u (mateAt i k u)) (fixed9 i) := by
  rintro ⟨n,hn⟩
  have ho := matching_remove_original hn
  have hsame : n=mateAt i k := (huniq n ho).trans (huniq (mateAt i k) hm).symm
  have hr : fixed9 i≠some u := by
    intro h
    have hfix := hm.1 u h
    rw [hfix] at hu
    exact (lt_irrefl _) hu
  have he := (hn.2 u hr).2.2
  rw [hsame] at he
  simp [removeEdge] at he

def extVal (g : Graph 9) (ms : Test→W9→W9) : A→Bool
  | .inl a => valuation g a
  | .inr i => decide (UniqueRoot g ms i)

def extAssign (g : Graph 9) (ms : Test→W9→W9) (n : Nat) : Bool :=
  if n<834 then numberedAssign (valuation g) n else
  if h : n<838 then decide (UniqueRoot g ms ⟨n-834,by omega⟩) else false

theorem extAssign_base (g : Graph 9) (ms : Test→W9→W9) :
    extAssign g ms∘number=valuation g := by
  funext a
  change extAssign g ms (number a)=valuation g a
  simp [extAssign,number_bound,numberedAssign_roundtrip]

theorem extAssign_all (g : Graph 9) (ms : Test→W9→W9) :
    extAssign g ms∘extNumber=extVal g ms := by
  funext a
  cases a with
  | inl a => exact congrFun (extAssign_base g ms) a
  | inr i =>
    have h0 : ¬834+i.val<834 := by omega
    have h1 : 834+i.val<838 := by have h:=i.isLt;omega
    have he : (⟨834+i.val-834,by omega⟩:Test)=i := by apply Fin.ext; simp
    change extAssign g ms (834+i.val)=decide (UniqueRoot g ms i)
    simp only [extAssign,h0,if_false,h1,dif_pos,he]

def uniqueGate (i : Test) (k : Index) : List C :=
  (allVertices.filter fun u=> decide (u<mateAt i k u)).map fun u=>
    [(.inr i,false),(.inl (.pm i k),false),
      (.inl (.force i u (mateAt i k u)),true)]

def uniqueTotal : List C :=
  allTests.map fun excluded =>
    (allTests.filter fun j=> j != excluded).map (fun j=>(.inr j,true))

def extraClauses : List C :=
  (allTests.flatMap fun i=>allIndices.flatMap (uniqueGate i)) ++ uniqueTotal

def typedExtra : CNF A := ⟨(extraClauses.map CNF.Clause.ofLiterals).toArray⟩
def strongerCNF : CNF Nat := sortedCNF ++ CNF.relabel extNumber typedExtra

theorem uniqueGate_ok (g : Graph 9) (ms : Test→W9→W9) (i : Test) (k : Index)
    (c : C) (hc : c∈uniqueGate i k) :
    ∃ l∈c, extVal g ms l.1=l.2 := by
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
  have hlt : u<mateAt i k u := by simpa using (List.mem_filter.mp hu).2
  by_cases hU : UniqueRoot g ms i
  · by_cases hM : Matching g (fixed9 i) (mateAt i k)
    · refine ⟨(.inl (.force i u (mateAt i k u)),true),by simp,?_⟩
      exact (value_force _ _ _ _).mpr (unique_forces_edge hU hM hlt)
    · refine ⟨(.inl (.pm i k),false),by simp,?_⟩
      exact neg_of_not_true (fun h=>hM ((value_pm _ _ _).mp h))
  · exact ⟨(.inr i,false),by simp,by simp [extVal,hU]⟩

theorem extra_clause_ok (g : Graph 9) (ms : Test→W9→W9)
    (h2 : 2≤(uniqueSet g ms).card)
    (c : C) (hc : c∈extraClauses) :
    ∃ l∈c, extVal g ms l.1=l.2 := by
  rcases List.mem_append.mp hc with h|h
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hi
    exact uniqueGate_ok g ms i k c hk
  · obtain ⟨excluded,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1<(uniqueSet g ms).card by omega)
    have hx : ∃ k : Test,k≠excluded ∧ UniqueRoot g ms k := by
      by_cases he : i=excluded
      · exact ⟨j,fun h=>hij (he.trans h.symm),(Finset.mem_filter.mp hj).2⟩
      · exact ⟨i,he,(Finset.mem_filter.mp hi).2⟩
    obtain ⟨k,hne,hk⟩ := hx
    exact ⟨(.inr k,true),List.mem_map.mpr ⟨k,List.mem_filter.mpr
      ⟨List.mem_finRange k,by simp [hne]⟩,rfl⟩,by simp [extVal,hk]⟩

theorem typedExtra_eval (g : Graph 9) (ms : Test→W9→W9)
    (h2 : 2≤(uniqueSet g ms).card) : typedExtra.eval (extVal g ms)=true := by
  change CNF.Sat (extVal g ms) typedExtra
  apply CNF.sat_of_all_mem_sat
  intro c hc
  have hm : c∈(extraClauses.map CNF.Clause.ofLiterals).toArray := CNF.Internal.mem_iff.mp hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hm)
  obtain ⟨x,hx,hv⟩ := extra_clause_ok g ms h2 l hl
  exact CNF.Clause.sat_iff_exists_mem_eq.mpr ⟨x,by simpa [← CNF.Clause.mem_literals_iff] using hx,hv⟩

/-- Entire original input -> new exact CNF SAT, using qualified degree
sorting and the *new* at-least-two unique root bound. Does not claim UNSAT. -/
theorem original_bad9_to_strongerSAT (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hh : 5≤(High9 g).card) :
    ∃ a : Nat→Bool,strongerCNF.eval a=true := by
  obtain ⟨G,ha',hm',hh'⟩ := original_bad9_to_fixed g ds ha hm hh
  obtain ⟨H,haH,hmH,hhH,hor⟩ := fixed9_to_ordered G ha' hm' hh'
  let ms := fun i=>Classical.choose (haH i)
  have hs : ∀ i,Matching H (fixed9 i) (ms i) := fun i=>Classical.choose_spec (haH i)
  have h2 := at_least_two_unique9_fixed hs hmH hhH
  refine ⟨extAssign H ms,?_⟩
  rw [strongerCNF,CNF.eval_append,sortedCNF,CNF.eval_append,cnf,
    CNF.eval_relabel,CNF.eval_relabel,CNF.eval_relabel]
  rw [extAssign_base H ms,extAssign_all H ms,
    typed_eval_of_ok _ (actual_bad_fixed_ok H haH hmH hhH),
    typed_sym_eval _ (sym_ok H hor),typedExtra_eval H ms h2]
  rfl

theorem original9_of_stronger_unsat (h : strongerCNF.Unsat)
    (g : Graph 9) (ds : Test→Option W9) (ha : AdmissibleT g ds)
    (hm : MinimalT g ds) : (High9 g).card≤4 := by
  by_contra hn
  obtain ⟨a,ha'⟩ := original_bad9_to_strongerSAT g ds ha hm (by omega)
  rw [h a] at ha'
  contradiction

#print axioms unique_forces_edge
#print axioms typedExtra_eval
#print axioms original_bad9_to_strongerSAT
#print axioms original9_of_stronger_unsat
end
end LovaszMin.FourNineUniqueCNF
