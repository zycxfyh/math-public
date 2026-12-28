import LovaszFourNineNative
import Init.Data.List.Sort.Lemmas
import Init.Data.List.Nat.Pairwise

/- Optional safe symmetry breaking for the exact n9 proof target:
both root and nonroot groups may be relabeled independently, by
native stable mergeSort. We require only monotone high flags (not
unproved full degree sorting). This eliminates many relabelings at
16 binary clauses; it does not change the original existence question.
Uncompiled candidate; no solver output asserted. -/
namespace LovaszMin.FourNineSorted
open FourNineReduction FourNineCNF FourNineQualification
open BasisCatalog
open Std.Sat Std.Tactic.BVDecide
open Classical
noncomputable section

def rootLabels : List W9 := [0,1,2,3]
def otherLabels : List W9 := [4,5,6,7,8]
def cmp (g : Graph 9) (a b : W9) : Bool := decide (degree g b≤degree g a)
def sortedRoots (g : Graph 9) : List W9 := rootLabels.mergeSort (cmp g)
def sortedOthers (g : Graph 9) : List W9 := otherLabels.mergeSort (cmp g)
def allLabels (g : Graph 9) : List W9 := sortedRoots g++sortedOthers g

theorem roots_len (g : Graph 9) : (sortedRoots g).length=4 := by simp [sortedRoots,rootLabels]
theorem others_len (g : Graph 9) : (sortedOthers g).length=5 := by simp [sortedOthers,otherLabels]
theorem labels_len (g : Graph 9) : (allLabels g).length=9 := by simp [allLabels,roots_len,others_len]

theorem sorted_labels_nodup (g : Graph 9) : (allLabels g).Nodup := by
  have hp : (allLabels g).Perm (rootLabels++otherLabels) :=
    (List.mergeSort_perm rootLabels (cmp g)).append (List.mergeSort_perm otherLabels (cmp g))
  exact (by decide : (rootLabels++otherLabels).Nodup).perm hp.symm

def coord (g : Graph 9) (v : W9) : W9 :=
  (allLabels g).get ⟨v.val,by simpa [labels_len] using v.isLt⟩

theorem coord_inj (g : Graph 9) : Function.Injective (coord g) := by
  intro a b h
  have hh := (sorted_labels_nodup g).get_inj_iff.mp h
  exact Fin.ext (congrArg (fun v : Fin (allLabels g).length=>v.val) hh)

def permutation (g : Graph 9) : W9≃W9 :=
  Equiv.ofBijective (coord g) ⟨coord_inj g,Finite.surjective_of_injective (coord_inj g)⟩

theorem root_coord (g : Graph 9) (v : W9) (hv : v.val<4) :
    permutation g v=(sortedRoots g)[v.val]'(by simpa [roots_len] using hv) := by
  change (sortedRoots g ++ sortedOthers g)[v.val]'(by simp only [List.length_append,roots_len,others_len]; exact v.isLt) = _
  rw [List.getElem_append_left (by simpa [roots_len] using hv)]

theorem other_coord (g : Graph 9) (v : W9) (hv : 4≤v.val) :
    permutation g v=(sortedOthers g)[v.val-4]'(by rw [others_len];omega) := by
  change (sortedRoots g ++ sortedOthers g)[v.val]'(by simp only [List.length_append,roots_len,others_len]; exact v.isLt) = _
  rw [List.getElem_append_right (by simpa [roots_len] using hv)]
  simp only [roots_len]

theorem root_list_mem_iff : ∀ v : W9,
    v∈rootLabels ↔ ∃ i : Fin 4,root9 i=v := by decide +kernel

theorem root_preserving (g : Graph 9) (i : Fin 4) :
    ∃ j : Fin 4,permutation g (root9 i)=root9 j := by
  have hv : (root9 i).val<4 := i.isLt
  have hm : permutation g (root9 i)∈sortedRoots g := by
    rw [root_coord g _ hv]
    exact List.getElem_mem _
  have h := (root_list_mem_iff _).mp (by simpa [sortedRoots] using hm)
  obtain ⟨j,hj⟩ := h
  exact ⟨j,hj.symm⟩

theorem root_surjective (g : Graph 9) (j : Fin 4) :
    ∃ i : Fin 4,permutation g (root9 i)=root9 j := by
  have hm : root9 j∈sortedRoots g := by
    simpa [sortedRoots] using (root_list_mem_iff _).mpr ⟨j,rfl⟩
  obtain ⟨k,hk,hval⟩ := List.mem_iff_getElem.mp hm
  let i : Fin 4 := ⟨k,by simpa [roots_len] using hk⟩
  refine ⟨i,?_⟩
  rw [root_coord g _ i.isLt]
  exact hval

theorem cmp_trans (g : Graph 9) : ∀ a b c, cmp g a b=true→cmp g b c=true→cmp g a c=true := by
  intro a b c hab hbc
  have hh : degree g b≤degree g a := by simpa [cmp] using hab
  have hh' : degree g c≤degree g b := by simpa [cmp] using hbc
  simpa [cmp] using hh'.trans hh
theorem cmp_total (g : Graph 9) : ∀ a b, (cmp g a b||cmp g b a)=true := by
  intro a b
  simpa [cmp,Bool.or_eq_true] using le_total (degree g b) (degree g a)

/-- Same-group ordering for all vertex pairs, not a presumed
unverified degree sort. -/
def sameGroup (u v : W9) : Prop := (u.val<4 ↔ v.val<4)
instance (u v : W9) : Decidable (sameGroup u v) := by unfold sameGroup;infer_instance
def HighOrdered (g : Graph 9) : Prop :=
  ∀ u v : W9,u<v→sameGroup u v→3≤degree g v→3≤degree g u

theorem sorted_desc (g : Graph 9) (u v : W9) (h : u<v) (hs : sameGroup u v) :
    degree g (permutation g v)≤degree g (permutation g u) := by
  have hlt : u.val<v.val := h
  by_cases hu : u.val<4
  · have hv := hs.mp hu
    have hR := List.pairwise_mergeSort (cmp_trans g) (cmp_total g) rootLabels
    have hp := List.pairwise_iff_getElem.mp hR u.val v.val
      (by simpa [rootLabels] using hu)
      (by simpa [rootLabels] using hv) hlt
    rw [root_coord g v hv,root_coord g u hu]
    simpa [cmp,sortedRoots] using hp
  · have hv : ¬v.val<4 := fun hh=>hu (hs.mpr hh)
    have hu' : 4≤u.val := by omega
    have hv' : 4≤v.val := by omega
    have hS := List.pairwise_mergeSort (cmp_trans g) (cmp_total g) otherLabels
    have hp := List.pairwise_iff_getElem.mp hS (u.val-4) (v.val-4)
      (by simp [otherLabels];omega) (by simp [otherLabels];omega) (by omega)
    rw [other_coord g v hv',other_coord g u hu']
    simpa [cmp,sortedOthers] using hp

theorem relabel_degree9 (e : W9≃W9) (g : Graph 9) (v : W9) :
    degree (encode e.symm (decode g)) v=degree g (e v) := by
  have h := degree_transport e.symm (decode g) (e v)
  have h' := degree_transport (Equiv.refl W9) (decode g) (e v)
  simp only [e.symm_apply_apply] at h
  simpa [encode_decode] using h.trans (by simpa [encode_decode] using h'.symm)

/-- Fixed-root instance has an isomorphic instance whose high flags
are ordered within the root and nonroot groups, preserving all
four original tests as a set. -/
theorem fixed9_to_ordered (g : Graph 9) (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hv : 5≤(High9 g).card) :
    ∃ G : Graph 9,AdmissibleT G fixed9 ∧ MinimalT G fixed9 ∧
      5≤(High9 G).card ∧ HighOrdered G := by
  let e := permutation g
  let G := encode e.symm (decode g)
  have ha' : AdmissibleT G fixed9 := by
    intro i
    obtain ⟨j,hj⟩ := root_preserving g i
    obtain ⟨m,hm'⟩ := ha j
    have hroot : e.symm (root9 j)=root9 i := by rw [←hj];exact e.symm_apply_apply _
    exact ⟨labelMate e m,by simpa [G,fixed9,hroot] using relabel_matching e hm'⟩
  have hm' : MinimalT G fixed9 := by
    intro a b he
    obtain ⟨j,hj⟩ := hm (e a) (e b) ((encode_relabel_adj e g _ _).mp he)
    obtain ⟨i,hi⟩ := root_surjective g j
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
  refine ⟨G,ha',hm',hc.symm ▸ hv,?_⟩
  intro u v h hs hv
  have hdesc := sorted_desc g u v h hs
  have hrel : degree G v≤degree G u := by simpa [G,relabel_degree9,e] using hdesc
  exact hv.trans hrel

def symClauses : Form :=
  (canonicalEdges.filter fun p=>decide (sameGroup p.1 p.2)).map
    fun (u,v)=>[neg (.high v),pos (.high u)]

theorem sym_ok (g : Graph 9) (ho : HighOrdered g) : ok (valuation g) symClauses := by
  intro c hc
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := List.mem_map.mp hc
  have hs : sameGroup u v := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp huv).2
  have hlt : u<v := by
    have h := (List.mem_filter.mp (List.mem_filter.mp huv).1).2
    simpa only [decide_eq_true_eq] using h
  by_cases h : 3≤degree g v
  · exact ⟨pos (.high u),by simp,(value_high _ _).mpr (ho u v hlt hs h)⟩
  · exact ⟨neg (.high v),by simp,neg_of_not_true (fun hh=>h ((value_high _ _).mp hh))⟩

def typedSym : CNF Atom := ⟨(symClauses.map CNF.Clause.ofLiterals).toArray⟩
def sortedCNF : CNF Nat := cnf ++ CNF.relabel number typedSym
def sortedDimacs : String := CNF.dimacs sortedCNF

theorem typed_sym_eval (a : Atom→Bool) (h : ok a symClauses) :
    typedSym.eval a=true := by
  change CNF.Sat a typedSym
  apply CNF.sat_of_all_mem_sat
  intro c hc
  have hmem : c∈(symClauses.map CNF.Clause.ofLiterals).toArray := CNF.Internal.mem_iff.mp hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (Array.mem_toArray.mp hmem)
  obtain ⟨l,hl,hl'⟩ := h p hp
  exact CNF.Clause.sat_iff_exists_mem_eq.mpr ⟨l,by simpa [← CNF.Clause.mem_literals_iff] using hl,hl'⟩

theorem original_bad9_to_sortedSAT (g : Graph 9) (ds : Fin 4→Option W9)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hv : 5≤(High9 g).card) :
    ∃ a : Nat→Bool,sortedCNF.eval a=true := by
  obtain ⟨G,hag,hmg,hvg⟩ := original_bad9_to_fixed g ds ha hm hv
  obtain ⟨H,hah,hmh,hvh,hor⟩ := fixed9_to_ordered G hag hmg hvg
  let a := valuation H
  refine ⟨numberedAssign a,?_⟩
  rw [sortedCNF,CNF.eval_append,CNF.eval_relabel]
  have he : numberedAssign a∘number=a := funext (numberedAssign_roundtrip a)
  rw [he,native_eval_of_ok _ (actual_bad_fixed_ok H hah hmh hvh),
    typed_sym_eval a (sym_ok H hor)]
  rfl

theorem original9_of_sorted_unsat (h : sortedCNF.Unsat)
    (g : Graph 9) (ds : Fin 4→Option W9) (ha : AdmissibleT g ds) (hm : MinimalT g ds) :
    (High9 g).card≤4 := by
  by_contra hn
  obtain ⟨a,ha'⟩ := original_bad9_to_sortedSAT g ds ha hm (by omega)
  rw [h a] at ha'
  contradiction

/-- Original Mathlib graph consequence of a certificate for the
EXACT sortedCNF (or a completely checked cube decomposition). -/
theorem original_t4_excludes_through_ten_sorted
    (h : sortedCNF.Unsat)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (Z : Fin 4→Finset V)
    (hn : Fintype.card V≤10) (hZ : ∀ i,(Z i).card≤1)
    (ha : ∀ i,∃ M : G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
       M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v=>3≤G.degree v)).card≤4 :=
  original_t4_excludes_through_ten_of_nine (original9_of_sorted_unsat h) G Z hn hZ ha hm

theorem original_t4_excludes_through_ten_sorted_lrat
    (cert : Array LRAT.IntAction) (checked : LRAT.check cert sortedCNF)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (Z : Fin 4→Finset V)
    (hn : Fintype.card V≤10) (hZ : ∀ i,(Z i).card≤1)
    (ha : ∀ i,∃ M : G.Subgraph,M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching)
    (hm : ∀ a b,G.Adj a b→∃ i,¬∃ M : (nativeRemove G a b).Subgraph,
       M.verts=(↑(Z i):Set V)ᶜ ∧ M.IsMatching) :
    (Finset.univ.filter (fun v=>3≤G.degree v)).card≤4 :=
  original_t4_excludes_through_ten_sorted (LRAT.check_sound cert _ checked) G Z hn hZ ha hm

#print axioms original_t4_excludes_through_ten_sorted_lrat
#print axioms sorted_labels_nodup
#print axioms root_preserving
#print axioms root_surjective
#print axioms sorted_desc
#print axioms fixed9_to_ordered
#print axioms original_bad9_to_sortedSAT
#print axioms original9_of_sorted_unsat
end
end LovaszMin.FourNineSorted
