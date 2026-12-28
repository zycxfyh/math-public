import LovaszFourNineFirstThree

/- UNCOMPILED candidate: instead of high-flag ordering, fix the
   actual near-perfect matching at unique deletion root 0. The 105
   matching maps come from the already complete native enumerator.
   In the remaining labels 1,2,3 there are either no root-root pair,
   a root1-root2 pair, or a pair with the exceptional root3. The
   latter may be normalized to 2-3 by swapping the two known unique
   roots 1,2. Nonroots are ordered constructively by matched pairs.
   All three profile cubes preserve original graph/matching semantics;
   no general graph enumeration or SAT result is claimed. -/
namespace LovaszMin.FourNinePairProfiles
open FourNineReduction FourNineCNF FourNineSorted FourNineUnique FourNineUniqueCNF
open FourNineFirstThree
open BasisCatalog
open Std.Sat
open Classical
noncomputable section

/-- Actual existing enumerator indices: no root-root pair; 1-2; 2-3.
Checked by kernel against the same mateAt below, never trusted as
external data. -/
def profileIndex (p : Fin 3) : Index :=
  if p=0 then 33 else if p=1 then 0 else 30

def namedProfile (p : Fin 3) (v : W9) : W9 :=
  if p=0 then (![0,4,5,6,1,2,3,8,7] : Fin 9→W9) v
  else if p=1 then (![0,2,1,4,3,6,5,8,7] : Fin 9→W9) v
  else (![0,4,3,2,1,6,5,8,7] : Fin 9→W9) v

theorem profileIndex_exact : ∀ p : Fin 3,∀ v : W9,
    mateAt 0 (profileIndex p) v=namedProfile p v := by decide +kernel

def kind (m : W9→W9) : Fin 3 :=
  if m 1=2 then 1 else if m 1=3 ∨ m 2=3 then 2 else 0

def avail (used : List W9) : List W9 :=
  otherLabels.filter (fun v=> !used.contains v)

def canonicalLabels (m : W9→W9) : List W9 :=
  let a : W9 := if m 1=3 then 2 else 1
  let b : W9 := if m 1=3 then 1 else 2
  let p := kind m
  let used := if p=0 then [m a,m b,m 3] else if p=1 then [m 3] else [m a]
  let x := (avail used).headD 0
  let y := m x
  let z := (avail (used++[x,y])).headD 0
  [0,a,b,3] ++ used ++ [x,y] ++ (if p=0 then [] else [z,m z])

def labels (k : Index) : List W9 := canonicalLabels (mateAt 0 k)
def normCode (k : Index) (v : W9) : W9 := ((labels k)[v.val]?).getD 0
def normKind (k : Index) : Fin 3 := kind (mateAt 0 k)

def NormProperty (k : Index) : Prop :=
  (labels k).length=9 ∧ (labels k).Nodup ∧
  (∀ i : Test,∃ j : Test,normCode k (root9 i)=root9 j ∧ (i.val<3→j.val<3)) ∧
  (∀ j : Test,∃ i : Test,normCode k (root9 i)=root9 j) ∧
  normCode k 0=0 ∧
  ∀ v : W9,mateAt 0 k (normCode k v)=normCode k (mateAt 0 (profileIndex (normKind k)) v)

instance (k : Index) : Decidable (NormProperty k) := by unfold NormProperty; infer_instance

/-- Seven finite blocks of fifteen matching maps, not 2^36 graphs.
The computation is a checked relabeling of each existing native map,
not an assertion that all matchings or graphs have a property based
upon a sampled experiment. -/
def block (b : Fin 7) : Prop :=
  ∀ t : Fin 15,NormProperty ⟨15*b.val+t.val,by have hb:=b.isLt;have ht:=t.isLt;omega⟩
instance (b : Fin 7) : Decidable (block b) := by unfold block; infer_instance
theorem block0 : block 0 := by decide +kernel
theorem block1 : block 1 := by decide +kernel
theorem block2 : block 2 := by decide +kernel
theorem block3 : block 3 := by decide +kernel
theorem block4 : block 4 := by decide +kernel
theorem block5 : block 5 := by decide +kernel
theorem block6 : block 6 := by decide +kernel

theorem normProperty (k : Index) : NormProperty k := by
  let b : Fin 7 := ⟨k.val/15,by have hk:=k.isLt;omega⟩
  let t : Fin 15 := ⟨k.val%15,Nat.mod_lt _ (by decide)⟩
  have he : (⟨15*b.val+t.val,by have hb:=b.isLt;have ht:=t.isLt;omega⟩:Index)=k := by
    apply Fin.ext
    change 15*(k.val/15)+(k.val%15)=k.val
    omega
  have hblock : ∀ b : Fin 7,block b := by
    intro b
    fin_cases b
    all_goals first | exact block0 | exact block1 | exact block2 | exact block3 | exact block4 | exact block5 | exact block6
  exact he ▸ (hblock b t)

theorem normCode_inj (k : Index) : Function.Injective (normCode k) := by
  have h := normProperty k
  have he (v : W9) : normCode k v=(labels k).get ⟨v.val,by rw [h.1];exact v.isLt⟩ := by
    unfold normCode
    rw [List.getElem?_eq_getElem (by rw [h.1];exact v.isLt)]
    rfl
  intro a b hab
  have hh := (he a).symm.trans (hab.trans (he b))
  have eq := h.2.1.get_inj_iff.mp hh
  exact Fin.ext (congrArg (fun v : Fin (labels k).length=>v.val) eq)

def normPerm (k : Index) : Equiv.Perm W9 :=
  Equiv.ofBijective (normCode k) ⟨normCode_inj k,Finite.surjective_of_injective (normCode_inj k)⟩

theorem normMate (k : Index) :
    labelMate (normPerm k) (mateAt 0 k)=mateAt 0 (profileIndex (normKind k)) := by
  funext v
  apply (normPerm k).injective
  simp [labelMate]
  exact (normProperty k).2.2.2.2.2 v

theorem original_bad9_to_pair_profile (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hv : 5≤(High9 g).card) :
    ∃ (p : Fin 3) (G : Graph 9),AdmissibleT G fixed9 ∧ MinimalT G fixed9 ∧
      5≤(High9 G).card ∧ (∃ ms : Test→W9→W9,
        (∀i,Matching G (fixed9 i) (ms i)) ∧
        (∀i : Test,i.val<3→UniqueRoot G ms i)) ∧
      Matching G (fixed9 0) (mateAt 0 (profileIndex p)) := by
  obtain ⟨B,haB,hmB,hvB,_,old,holds,hu⟩ := original_bad9_to_first_three g ds ha hm hv
  obtain ⟨k,hk⟩ := mateAt_complete (holds 0)
  let e := normPerm k
  let G := encode e.symm (decode B)
  have hprop := normProperty k
  have hroot (i : Test) : ∃ j : Test,e (root9 i)=root9 j ∧ (i.val<3→j.val<3) :=
    hprop.2.2.1 i
  have hsroot (j : Test) : ∃ i : Test,e (root9 i)=root9 j := hprop.2.2.2.1 j
  have hr (i : Test) : ∃j : Test,e (root9 i)=root9 j := by
    obtain ⟨j,hj,_⟩ := hroot i
    exact ⟨j,hj⟩
  obtain ⟨haG,hmG,hvG⟩ := relabel_fixed B e hr hsroot haB hmB hvB
  let ms := fun i=>Classical.choose (haG i)
  have hs : ∀i,Matching G (fixed9 i) (ms i) := fun i=>Classical.choose_spec (haG i)
  refine ⟨normKind k,G,haG,hmG,hvG,⟨ms,hs,?_⟩,?_⟩
  · intro i hi
    obtain ⟨j,hj,hlt⟩ := hroot i
    have hr' : e.symm (root9 j)=root9 i := by rw [←hj];exact e.symm_apply_apply _
    have htrans : ∀ m,Matching G (fixed9 i) m→m=labelMate e (old j) := by
      simpa [fixed9,G,hr'] using (relabel_unique_general e (hu j (hlt hi)))
    intro m hp
    exact (htrans m hp).trans (htrans _ (hs i)).symm
  · have hr0 : e 0=0 := hprop.2.2.2.2.1
    have hz : e.symm (root9 0)=root9 0 := by
      change e.symm 0=0
      rw [←hr0]
      exact e.symm_apply_apply _
    have hh : Matching B (fixed9 0) (mateAt 0 k) := by rw [hk];exact holds 0
    have hc := relabel_matching e hh
    have he : labelMate e (mateAt 0 k)=mateAt 0 (profileIndex (normKind k)) := normMate k
    simpa [G,fixed9,hz,he] using hc

/-- These cubes deliberately drop *all* high sorting. A fixed matched
   pair structure need not admit the previous degree-sorted order.
   The first-three uniqueness units and exact gates are reused. -/
def unitPM (p : Fin 3) : CNF Nat :=
  ⟨#[CNF.Clause.ofLiterals [(number (.pm 0 (profileIndex p)),true)]]⟩

def profileCNF (p : Fin 3) : CNF Nat :=
  cnf ++ CNF.relabel extNumber typedFirstExtra ++ unitPM p

theorem unitPM_ok (g : Graph 9) (ms : Test→W9→W9) (p : Fin 3)
    (hm : Matching g (fixed9 0) (mateAt 0 (profileIndex p))) :
    (unitPM p).eval (extAssign g ms)=true := by
  change CNF.Sat (extAssign g ms) (unitPM p)
  apply CNF.sat_of_all_mem_sat
  intro c hc
  have he : c=CNF.Clause.ofLiterals [(number (.pm 0 (profileIndex p)),true)] := by
    simpa [unitPM,CNF.Internal.mem_iff] using hc
  rw [he]
  apply CNF.Clause.sat_iff_exists_mem_eq.mpr
  refine ⟨(number (.pm 0 (profileIndex p)),true),by simp [←CNF.Clause.mem_literals_iff],?_⟩
  have h := congrFun (extAssign_base g ms) (.pm 0 (profileIndex p))
  change extAssign g ms (number (.pm 0 (profileIndex p)))=valuation g (.pm 0 (profileIndex p)) at h
  rw [h]
  exact (value_pm _ _ _).mpr hm

theorem original_bad9_to_profileSAT (g : Graph 9) (ds : Test→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hv : 5≤(High9 g).card) :
    ∃ (p : Fin 3) (a : Nat→Bool),(profileCNF p).eval a=true := by
  obtain ⟨p,G,haG,hmG,hvG,⟨ms,hs,hu⟩,hp⟩ := original_bad9_to_pair_profile g ds ha hm hv
  refine ⟨p,extAssign G ms,?_⟩
  rw [profileCNF,CNF.eval_append,CNF.eval_append,cnf,
    CNF.eval_relabel,CNF.eval_relabel,extAssign_base G ms,extAssign_all G ms,
    typed_eval_of_ok _ (actual_bad_fixed_ok G haG hmG hvG),
    typedFirstExtra_eval G ms hu,unitPM_ok G ms p hp]
  rfl

theorem original9_of_all_profiles_unsat (h : ∀ p : Fin 3,(profileCNF p).Unsat)
    (g : Graph 9) (ds : Test→Option W9) (ha : AdmissibleT g ds)
    (hm : MinimalT g ds) : (High9 g).card≤4 := by
  by_contra hn
  obtain ⟨p,a,ha'⟩ := original_bad9_to_profileSAT g ds ha hm (by omega)
  rw [h p a] at ha'
  contradiction

#print axioms profileIndex_exact
#print axioms normProperty
#print axioms original_bad9_to_pair_profile
#print axioms original_bad9_to_profileSAT
#print axioms original9_of_all_profiles_unsat
end
end LovaszMin.FourNinePairProfiles