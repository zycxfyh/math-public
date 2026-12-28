import LovaszFourNineThreeUniqueCNF

/- UNCOMPILED candidate. The original sorted-root condition may conflict
   with fixing the first three uniqueness bits. Sort high flags as before
   and then stably move the only possible nonunique root to position 3;
   keep nonroot ordering and the order of the other three roots unchanged.
   The resulting formula drops only the three comparisons with root 3
   and the ten total-uniqueness clauses now implied by three units.
   All matching, forcing, high-degree and original semantics unchanged.
   No SAT result or actual target digest is represented by this draft. -/
namespace LovaszMin.FourNineFirstThree
open FourNineReduction FourNineCNF FourNineSorted FourNineUnique FourNineUniqueCNF
open FourNineThreeUniqueCNF
open BasisCatalog
open Std.Sat
open Classical
noncomputable section

def moveLast (r : Test) (x : W9) : W9 :=
  if x.val<r.val then x
  else if h : x.val<3 then ⟨x.val+1,by omega⟩
  else if x.val=3 then root9 r else x

def keptGroup (x y : W9) : Prop :=
  (x.val<3 ∧ y.val<3) ∨ (4≤x.val ∧ 4≤y.val)

instance (x y : W9) : Decidable (keptGroup x y) := by unfold keptGroup;infer_instance

/-- Four possible stable rotations, on nine vertex labels only.
No graph, matching possibility or SAT formula is enumerated here. -/
theorem moveLast_inj : ∀ r : Test,Function.Injective (moveLast r) := by decide +kernel

theorem moveLast_root : ∀ r i : Test,∃ j : Test,moveLast r (root9 i)=root9 j := by decide +kernel

theorem moveLast_root_surj : ∀ r j : Test,∃ i : Test,moveLast r (root9 i)=root9 j := by decide +kernel

theorem moveLast_first : ∀ r i : Test,i.val<3→moveLast r (root9 i)≠root9 r := by decide +kernel

theorem moveLast_order : ∀ r : Test,∀ x y : W9,x<y→keptGroup x y→
    moveLast r x<moveLast r y ∧ sameGroup (moveLast r x) (moveLast r y) := by decide +kernel

def movePerm (r : Test) : Equiv.Perm W9 :=
  Equiv.ofBijective (moveLast r) ⟨moveLast_inj r,Finite.surjective_of_injective (moveLast_inj r)⟩

def FirstThreeOrdered (g : Graph 9) : Prop :=
  ∀ x y : W9,x<y→keptGroup x y→3≤degree g y→3≤degree g x

theorem exists_exception (g : Graph 9) (ms : Test→W9→W9)
    (h3 : 3≤(uniqueSet g ms).card) :
    ∃ r : Test,∀ i : Test,i≠r→UniqueRoot g ms i := by
  by_cases hex : ∃ r : Test,¬UniqueRoot g ms r
  · obtain ⟨r,hr⟩ := hex
    refine ⟨r,?_⟩
    intro i hi
    exact (unique_pair_positive g ms h3 hi).resolve_right hr
  · push_neg at hex
    exact ⟨3,fun i _=>hex i⟩

/-- General root-set-preserving relabeling of the original four tests.
The previous verified fixed9_to_ordered used exactly these native
matching/minimality transports with one particular permutation. -/
theorem relabel_fixed (g : Graph 9) (e : Equiv.Perm W9)
    (hr : ∀ i : Test,∃ j : Test,e (root9 i)=root9 j)
    (hs : ∀ j : Test,∃ i : Test,e (root9 i)=root9 j)
    (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9)
    (hv : 5≤(High9 g).card) :
    let G := encode e.symm (decode g)
    AdmissibleT G fixed9 ∧ MinimalT G fixed9 ∧ 5≤(High9 G).card := by
  let G := encode e.symm (decode g)
  have ha' : AdmissibleT G fixed9 := by
    intro i
    obtain ⟨j,hj⟩ := hr i
    obtain ⟨m,hm'⟩ := ha j
    have hroot : e.symm (root9 j)=root9 i := by rw [←hj];exact e.symm_apply_apply _
    exact ⟨labelMate e m,by simpa [G,fixed9,hroot] using relabel_matching e hm'⟩
  have hm' : MinimalT G fixed9 := by
    intro a b he
    obtain ⟨j,hj⟩ := hm (e a) (e b) ((encode_relabel_adj e g _ _).mp he)
    obtain ⟨i,hi⟩ := hs j
    have hroot : e.symm (root9 j)=root9 i := by rw [←hi];exact e.symm_apply_apply _
    refine ⟨i,?_⟩
    intro hp
    let H := nativeRemove (decode g) (e a) (e b)
    let Z : Finset W9 := {root9 j}
    have hN : NativePerfect H Z := by
      apply (pairing_transport e.symm H Z (some (e.symm (root9 j)))
        (by intro v; simp [Z,eq_comm])).mpr
      simpa [H,encode_remove,G,fixed9,hroot] using hp
    have h0 := (pairing_transport (Equiv.refl W9) H Z (some (root9 j))
      (by intro v; simp [Z,eq_comm])).mp hN
    exact hj (by simpa [H,encode_remove,encode_decode,fixed9] using h0)
  have hc := relabel_high9_card e g
  change (High9 G).card=(High9 g).card at hc
  exact ⟨ha',hm',hc.symm ▸ hv⟩

theorem original_bad9_to_first_three (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hv : 5≤(High9 g).card) :
    ∃ G : Graph 9,AdmissibleT G fixed9 ∧ MinimalT G fixed9 ∧
      5≤(High9 G).card ∧ FirstThreeOrdered G ∧
      ∃ ms : Test→W9→W9,(∀i,Matching G (fixed9 i) (ms i)) ∧
          ∀ i : Test,i.val<3→UniqueRoot G ms i := by
  obtain ⟨H,hah,hmh,hvh⟩ := original_bad9_to_fixed g ds ha hm hv
  obtain ⟨B,hab,hmb,hvb,hob⟩ := fixed9_to_ordered H hah hmh hvh
  let old := fun i=>Classical.choose (hab i)
  have hold : ∀i,Matching B (fixed9 i) (old i) := fun i=>Classical.choose_spec (hab i)
  have h3 := FourNineThreeUniqueFinish.at_least_three_unique9_fixed hold hmb hvb
  obtain ⟨r,hr⟩ := exists_exception B old h3
  let e := movePerm r
  let G := encode e.symm (decode B)
  have hroot (i : Test) : ∃ j : Test,e (root9 i)=root9 j := moveLast_root r i
  have hsurj (j : Test) : ∃ i : Test,e (root9 i)=root9 j := moveLast_root_surj r j
  obtain ⟨haG,hmG,hvG⟩ := relabel_fixed B e hroot hsurj hab hmb hvb
  let ms := fun i=>Classical.choose (haG i)
  have hs : ∀i,Matching G (fixed9 i) (ms i) := fun i=>Classical.choose_spec (haG i)
  refine ⟨G,haG,hmG,hvG,?_,ms,hs,?_⟩
  · intro x y hxy hg hy
    have he : e x<e y ∧ sameGroup (e x) (e y) := moveLast_order r x y hxy hg
    have hn := hob (e x) (e y) he.1 he.2
    have hy' : 3≤degree B (e y) := by simpa [G,relabel_degree9] using hy
    simpa [G,relabel_degree9] using hn hy'
  · intro i hi
    obtain ⟨j,hj⟩ := hroot i
    have hjr : j≠r := by
      intro h
      exact (moveLast_first r i hi) ((show e (root9 i)=root9 j from hj).trans (congrArg root9 h))
    have hu := hr j hjr
    have hroot' : e.symm (root9 j)=root9 i := by rw [←hj];exact e.symm_apply_apply _
    have hunique : ∀ m,Matching G (fixed9 i) m→m=labelMate e (old j) := by
      simpa [fixed9,G,hroot'] using (relabel_unique_general e hu)
    intro m hp
    exact (hunique m hp).trans (hunique _ (hs i)).symm

def keptSymClauses : Form :=
  (canonicalEdges.filter fun p=>decide (keptGroup p.1 p.2)).map
    fun (u,v)=>[neg (.high v),pos (.high u)]

def typedKeptSym : CNF Atom := ⟨(keptSymClauses.map CNF.Clause.ofLiterals).toArray⟩

theorem kept_sym_ok (g : Graph 9) (ho : FirstThreeOrdered g) :
    ok (valuation g) keptSymClauses := by
  intro c hc
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := List.mem_map.mp hc
  have hg : keptGroup u v := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp huv).2
  have hlt : u<v := by
    have h := (List.mem_filter.mp (List.mem_filter.mp huv).1).2
    simpa only [decide_eq_true_eq] using h
  by_cases h : 3≤degree g v
  · exact ⟨pos (.high u),by simp,(value_high _ _).mpr (ho u v hlt hg h)⟩
  · exact ⟨neg (.high v),by simp,neg_of_not_true (fun hh=>h ((value_high _ _).mp hh))⟩

theorem typedKeptSym_eval (g : Graph 9) (ho : FirstThreeOrdered g) :
    typedKeptSym.eval (valuation g)=true := by
  change CNF.Sat (valuation g) typedKeptSym
  apply CNF.sat_of_all_mem_sat
  intro c hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (Array.mem_toArray.mp (CNF.Internal.mem_iff.mp hc))
  obtain ⟨l,hl,hl'⟩ := kept_sym_ok g ho p hp
  exact CNF.Clause.sat_iff_exists_mem_eq.mpr ⟨l,by simpa [←CNF.Clause.mem_literals_iff] using hl,hl'⟩

def gateOnly : List C := allTests.flatMap fun i=>allIndices.flatMap (uniqueGate i)
def firstThreeUnits : List C := [[(.inr 0,true)],[ (.inr 1,true) ],[ (.inr 2,true) ]]
def typedFirstExtra : CNF A := ⟨((gateOnly++firstThreeUnits).map CNF.Clause.ofLiterals).toArray⟩

theorem typedFirstExtra_eval (g : Graph 9) (ms : Test→W9→W9)
    (hu : ∀ i : Test,i.val<3→UniqueRoot g ms i) :
    typedFirstExtra.eval (extVal g ms)=true := by
  change CNF.Sat (extVal g ms) typedFirstExtra
  apply CNF.sat_of_all_mem_sat
  intro c hc
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp (CNF.Internal.mem_iff.mp hc))
  have hh : ∃ x∈l,extVal g ms x.1=x.2 := by
    rcases List.mem_append.mp hl with h|h
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
      obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hi
      exact uniqueGate_ok g ms i k l hk
    · simp [firstThreeUnits] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨(.inr 0,true),by simp,by simp [extVal,hu 0 (by decide)]⟩
      · exact ⟨(.inr 1,true),by simp,by simp [extVal,hu 1 (by decide)]⟩
      · exact ⟨(.inr 2,true),by simp,by simp [extVal,hu 2 (by decide)]⟩
  obtain ⟨x,hx,hval⟩ := hh
  exact CNF.Clause.sat_iff_exists_mem_eq.mpr ⟨x,by simpa [←CNF.Clause.mem_literals_iff] using hx,hval⟩

def firstThreeCNF : CNF Nat :=
  cnf ++ CNF.relabel number typedKeptSym ++ CNF.relabel extNumber typedFirstExtra

theorem original_bad9_to_first_threeSAT (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hv : 5≤(High9 g).card) :
    ∃ a : Nat→Bool,firstThreeCNF.eval a=true := by
  obtain ⟨G,haG,hmG,hvG,ho,ms,hs,hu⟩ := original_bad9_to_first_three g ds ha hm hv
  refine ⟨extAssign G ms,?_⟩
  rw [firstThreeCNF,CNF.eval_append,CNF.eval_append,cnf,
    CNF.eval_relabel,CNF.eval_relabel,CNF.eval_relabel,
    extAssign_base G ms,extAssign_all G ms,
    typed_eval_of_ok _ (actual_bad_fixed_ok G haG hmG hvG),
    typedKeptSym_eval G ho,typedFirstExtra_eval G ms hu]
  rfl

theorem original9_of_first_three_unsat (h : firstThreeCNF.Unsat)
    (g : Graph 9) (ds : Test→Option W9) (ha : AdmissibleT g ds)
    (hm : MinimalT g ds) : (High9 g).card≤4 := by
  by_contra hn
  obtain ⟨a,ha'⟩ := original_bad9_to_first_threeSAT g ds ha hm (by omega)
  rw [h a] at ha'
  contradiction

/-- This is a FLAG-ONLY negative control, not a graph witness.
There is no permutation that moves the sole nonunique high root to
last while leaving every high root ahead of every low root. -/
def mockHigh (i : Test) : Bool := decide (i.val<2)
def mockUnique (i : Test) : Bool := decide (i.val≠0)

theorem mockFlagConflict :
    ¬ ∃ p : Test→Test,Function.Injective p ∧
      (∀ i : Test,i.val<3→mockUnique (p i)=true) ∧
      (∀ i j : Test,i<j→mockHigh (p j)=true→mockHigh (p i)=true) := by
  rintro ⟨p,hp,hu,hh⟩
  have hsurj : Function.Surjective p := Finite.surjective_of_injective hp
  obtain ⟨i,hi⟩ := hsurj 0
  have h3 : i=3 := by
    by_contra hn
    have hlt : i.val<3 := by have hb:=i.isLt;have he: i.val≠3:=fun h=>hn (Fin.ext h);omega
    have h := hu i hlt
    simp [hi,mockUnique] at h
  have hp3 : p 3=0 := h3 ▸ hi
  have hhigh : mockHigh (p 3)=true := by simp [hp3,mockHigh]
  obtain ⟨j,hj⟩ := hsurj 2
  have hne : j≠3 := fun he=>by
    rw [he] at hj
    exact (by decide : (0:Test)≠2) (hp3.symm.trans hj)
  have hlt : j<3 := by
    change j.val<3
    have hb:=j.isLt
    have hval : j.val≠3 := fun he=>hne (Fin.ext he)
    omega
  have h := hh j 3 hlt hhigh
  simp [hj,mockHigh] at h

#print axioms moveLast_inj
#print axioms moveLast_order
#print axioms original_bad9_to_first_three
#print axioms original_bad9_to_first_threeSAT
#print axioms original9_of_first_three_unsat
#print axioms mockFlagConflict
end
end LovaszMin.FourNineFirstThree