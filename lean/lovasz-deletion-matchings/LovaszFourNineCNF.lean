import LovaszFourNineReduction
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Sublists
import Std.Sat.CNF.Relabel
import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT.Checker

/- Compact, concrete n9 LRAT target following FourNineReduction.
This is a NEW exact native formula; prior Z3 output certifies nothing
about its UNSAT status. No solver has been run. Every graph witness
is mapped to this exact formula; arithmetic labels are globally
injective, without repeated dynamic universe scans or huge sparse IDs.
Clause families are necessary conditions/definitions; F is one-way
because only existence of a forced edge test is needed. -/
namespace LovaszMin.FourNineCNF
open FourNineReduction
open Std.Sat Std.Tactic.BVDecide
open Classical
abbrev W := W9
abbrev Test := Fin 4
abbrev Index := Fin 105

inductive Atom
  | edge (u v : W)
  | pm (i : Test) (k : Index)
  | force (i : Test) (u v : W)
  | high (u : W)
  deriving DecidableEq, BEq, Repr

/-- Dense slots 0...833; no identifier depends on graph contents
or the order of hash-map iteration. Force slots for unused loops
and reversed pairs are harmless holes in the dense range. -/
def number : Atom→Nat
  | .edge u v => 9*u.val+v.val
  | .pm i k => 81+105*i.val+k.val
  | .force i u v => 501+81*i.val+9*u.val+v.val
  | .high u => 825+u.val

theorem number_bound (a : Atom) : number a<834 := by
  cases a <;> simp only [number] <;> omega

theorem number_injective : Function.Injective number := by
  intro a b h
  cases a <;> cases b <;> simp only [number] at h
  all_goals try omega
  all_goals congr 1 <;> apply Fin.ext <;> omega

def maps (i : Test) : List (W→W) := allMatchingMaps (fixed9 i)

/-- 8 retained vertices have 7·5·3·1=105 pairings. This finite
evaluation concerns the length of the existing COMPLETE matching
enumerator, not graph existence. -/
theorem map_count : ∀ i : Test,(maps i).length=105 := by decide +kernel

def mateAt (i : Test) (k : Index) : W→W :=
  (maps i).get ⟨k.val,by rw [map_count];exact k.isLt⟩

theorem mateAt_complete {g : Graph 9} {i : Test} {m : W→W}
    (hm : Matching g (fixed9 i) m) : ∃ k : Index,mateAt i k=m := by
  have h := allMatchingMaps_complete hm
  change m∈maps i at h
  obtain ⟨k,hk,hval⟩ := List.mem_iff_getElem.mp h
  let j : Index := ⟨k,by simpa [map_count] using hk⟩
  exact ⟨j,hval⟩

abbrev Lit := Atom×Bool
abbrev Cl := List Lit
abbrev Form := List Cl
def pos (a : Atom) : Lit := (a,true)
def neg (a : Atom) : Lit := (a,false)
def holds (a : Atom→Bool) (l : Lit) : Prop := a l.1=l.2
def ok (a : Atom→Bool) (f : Form) : Prop := ∀ c∈f,∃ l∈c,holds a l

theorem ok_append (a : Atom→Bool) (f g : Form) :
    ok a (f++g) ↔ ok a f ∧ ok a g := by
  unfold ok
  simp only [List.mem_append]
  constructor
  · intro h
    exact ⟨fun c hc=>h c (Or.inl hc),fun c hc=>h c (Or.inr hc)⟩
  · rintro ⟨hf,hg⟩ c (h|h)
    · exact hf c h
    · exact hg c h

theorem ok_flatMap {α : Type} (a : Atom→Bool) (xs : List α) (f : α→Form) :
    ok a (xs.flatMap f) ↔ ∀ x∈xs,ok a (f x) := by
  induction xs with
  | nil => simp [ok]
  | cons x xs ih =>
    rw [List.flatMap_cons,ok_append,ih]
    simp

theorem neg_of_not_true {a : Atom→Bool} {v : Atom} (h : ¬holds a (pos v)) :
    holds a (neg v) := by
  cases e : a v <;> simp_all [holds,pos,neg]

/-- Computable shape conditions, independent of graph adjacency.
Use exact matching semantics rather than trusting every enumerated
map by its name. -/
def shape (i : Test) (k : Index) : Bool :=
  (List.finRange 9).all fun v =>
    if fixed9 i=some v then decide (mateAt i k v=v)
    else decide (fixed9 i≠some (mateAt i k v) ∧ mateAt i k (mateAt i k v)=v)

theorem match_iff_shape (g : Graph 9) (i : Test) (k : Index) :
    Matching g (fixed9 i) (mateAt i k) ↔
      shape i k=true ∧ ∀ v∈remaining (fixed9 i),g.adj v (mateAt i k v)=true := by
  constructor
  · intro h
    constructor
    · unfold shape
      apply List.all_eq_true.mpr
      intro v _
      by_cases hd : fixed9 i=some v
      · simp [hd,h.1 v hd]
      · simp [hd,(h.2 v hd).1,(h.2 v hd).2.1]
    · intro v hv
      exact (h.2 v ((mem_remaining _ _).mp hv)).2.2
  · rintro ⟨hs,he⟩
    unfold shape at hs
    have h := List.all_eq_true.mp hs
    constructor
    · intro v hd
      simpa [hd] using h v (List.mem_finRange v)
    · intro v hd
      have hh : fixed9 i≠some (mateAt i k v) ∧ mateAt i k (mateAt i k v)=v := by
        simpa [hd] using h v (List.mem_finRange v)
      exact ⟨hh.1,hh.2,he v ((mem_remaining _ _).mpr hd)⟩

noncomputable def valuation (g : Graph 9) : Atom→Bool
  | .edge u v => g.adj u v
  | .pm i k => decide (Matching g (fixed9 i) (mateAt i k))
  | .force i u v => decide (¬Perfect (removeEdge g u v) (fixed9 i))
  | .high v => decide (3≤degree g v)

theorem value_edge (g : Graph 9) (u v : W) :
    holds (valuation g) (pos (.edge u v)) ↔ g.adj u v=true := Iff.rfl
theorem value_pm (g : Graph 9) (i : Test) (k : Index) :
    holds (valuation g) (pos (.pm i k)) ↔ Matching g (fixed9 i) (mateAt i k) := by
  simp [holds,pos,valuation]
theorem value_force (g : Graph 9) (i : Test) (u v : W) :
    holds (valuation g) (pos (.force i u v)) ↔ ¬Perfect (removeEdge g u v) (fixed9 i) := by
  simp [holds,pos,valuation]
theorem value_high (g : Graph 9) (v : W) :
    holds (valuation g) (pos (.high v)) ↔ 3≤degree g v := by
  simp [holds,pos,valuation]

/-- The PM atom is an iff: if the map has valid shape, all retained
edge literals must hold and conversely imply the PM. This is essential
to exclude underreported feasible matchings in forcing obligations. -/
def pmBlock (i : Test) (k : Index) : Form :=
  if shape i k then
    let es := (remaining (fixed9 i)).map (fun v=>Atom.edge v (mateAt i k v))
    (es.map fun e=>[neg (.pm i k),pos e]) ++ [pos (.pm i k)::es.map neg]
  else [[neg (.pm i k)]]

theorem pmBlock_ok (g : Graph 9) (i : Test) (k : Index) :
    ok (valuation g) (pmBlock i k) := by
  unfold pmBlock
  split
  · rename_i hs
    let es := (remaining (fixed9 i)).map (fun v=>Atom.edge v (mateAt i k v))
    change ok (valuation g) ((es.map fun e=>[neg (.pm i k),pos e])++[pos (.pm i k)::es.map neg])
    apply (ok_append _ _ _).mpr
    constructor
    · intro c hc
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
      by_cases h : Matching g (fixed9 i) (mateAt i k)
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
        exact ⟨pos (.edge v (mateAt i k v)),by simp,
          (value_edge _ _ _).mpr (((match_iff_shape _ _ _).mp h).2 v hv)⟩
      · exact ⟨neg (.pm i k),by simp,neg_of_not_true (fun hh=>h ((value_pm _ _ _).mp hh))⟩
    · intro c hc
      have h : c=pos (.pm i k)::es.map neg := by simpa using hc
      subst c
      by_cases hp : Matching g (fixed9 i) (mateAt i k)
      · exact ⟨pos (.pm i k),by simp,(value_pm _ _ _).mpr hp⟩
      · have hn : ¬∀ v∈remaining (fixed9 i),g.adj v (mateAt i k v)=true :=
          fun hh=>hp ((match_iff_shape _ _ _).mpr ⟨hs,hh⟩)
        push_neg at hn
        obtain ⟨v,hv,hno⟩ := hn
        refine ⟨neg (.edge v (mateAt i k v)),List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,rfl⟩),?_⟩
        exact neg_of_not_true (fun hh=>hno ((value_edge _ _ _).mp hh))
  · rename_i hs
    intro c hc
    have h : c=[neg (.pm i k)] := by simpa using hc
    subst c
    exact ⟨neg (.pm i k),by simp,neg_of_not_true
      (fun hh=>hs ((match_iff_shape _ _ _).mp ((value_pm _ _ _).mp hh)).1)⟩

def allVertices : List W := List.finRange 9
def allTests : List Test := List.finRange 4
def allIndices : List Index := List.finRange 105
def orientedEdges : List (W×W) :=
  allVertices.flatMap fun u=>allVertices.map fun v=>(u,v)
def canonicalEdges : List (W×W) := orientedEdges.filter (fun e=>decide (e.1<e.2))
def avoid (i : Test) (k : Index) (u v : W) : Bool :=
  decide (mateAt i k u≠v ∧ mateAt i k v≠u)

def choicePM (i : Test) : Cl := allIndices.map fun k=>pos (.pm i k)

theorem choicePM_ok (g : Graph 9) (ha : AdmissibleT g fixed9) (i : Test) :
    ∃ l∈choicePM i,holds (valuation g) l := by
  obtain ⟨m,hm⟩ := ha i
  obtain ⟨k,hk⟩ := mateAt_complete hm
  refine ⟨pos (.pm i k),List.mem_map.mpr ⟨k,List.mem_finRange k,rfl⟩,(value_pm _ _ _).mpr ?_⟩
  rwa [hk]

/-- F -> no avoiding candidate PM. The reverse implication is not
needed by the sound UNSAT proof. A separate edge clause requires
at least one F for every present undirected edge. -/
def forceBlock (u v : W) : Form :=
  (allTests.flatMap fun i=>
    (allIndices.filter fun k=>avoid i k u v).map fun k=>
      [neg (.force i u v),neg (.pm i k)]) ++
    [neg (.edge u v)::allTests.map (fun i=>pos (.force i u v))]

theorem forceBlock_ok (g : Graph 9) (hm : MinimalT g fixed9) (u v : W) :
    ok (valuation g) (forceBlock u v) := by
  apply (ok_append _ _ _).mpr
  constructor
  · apply (ok_flatMap _ _ _).mpr
    intro i _
    intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    have havo : mateAt i k u≠v ∧ mateAt i k v≠u := by
      simpa only [avoid,decide_eq_true_eq] using (List.mem_filter.mp hk).2
    by_cases hf : ¬Perfect (removeEdge g u v) (fixed9 i)
    · refine ⟨neg (.pm i k),by simp,neg_of_not_true ?_⟩
      intro hp
      exact hf ⟨mateAt i k,matching_survives ((value_pm _ _ _).mp hp) havo.1 havo.2⟩
    · exact ⟨neg (.force i u v),by simp,neg_of_not_true (fun hh=>hf ((value_force _ _ _ _).mp hh))⟩
  · intro c hc
    have h : c=neg (.edge u v)::allTests.map (fun i=>pos (.force i u v)) := by simpa using hc
    subst c
    by_cases he : g.adj u v=true
    · obtain ⟨i,hi⟩ := hm u v he
      exact ⟨pos (.force i u v),List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩),(value_force _ _ _ _).mpr hi⟩
    · exact ⟨neg (.edge u v),by simp,neg_of_not_true (fun hh=>he ((value_edge _ _ _).mp hh))⟩

/-- H(v) -> degree>=3, using every two-label exclusion rather than
a 2^9 full Boolean truth table. If true H had only two neighbors,
one of these clauses could not be met. For our necessary direction,
the graph's actual high flag satisfies every such clause. -/
def highBlock (v : W) : Form :=
  canonicalEdges.map fun (a,b)=>
    neg (.high v)::((allVertices.filter fun x=>decide (x≠a ∧ x≠b)).map
      fun x=>pos (.edge v x))

theorem highBlock_ok (g : Graph 9) (v : W) :
    ok (valuation g) (highBlock v) := by
  intro c hc
  obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp hc
  by_cases h : 3≤degree g v
  · have hex : ∃ x : W, x≠a ∧ x≠b ∧ g.adj v x=true := by
      by_contra hn
      have hsub : Finset.univ.filter (fun x=>g.adj v x=true) ⊆ ({a,b}:Finset W) := by
        intro x hx
        by_contra hno
        have hn' : x≠a ∧ x≠b := by simpa using hno
        exact hn ⟨x,hn'.1,hn'.2,(Finset.mem_filter.mp hx).2⟩
      have hh := (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [←FourSmall.degree_eq_filter_card] at hh
      omega
    obtain ⟨x,hxa,hxb,he⟩ := hex
    exact ⟨pos (.edge v x),List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨List.mem_finRange x,by simp [hxa,hxb]⟩,rfl⟩),(value_edge _ _ _).mpr he⟩
  · exact ⟨neg (.high v),by simp,neg_of_not_true (fun hh=>h ((value_high _ _).mp hh))⟩

/-- At least five high flags: each size-four set excludes at least
one actual high vertex. This has C(9,4)=126 fixed clauses. -/
def highTotal : Form :=
  (allVertices.sublistsLen 4).map fun S=>
    ((allVertices.filter fun x=>decide (x∉S)).map fun x=>pos (.high x))

theorem highTotal_ok (g : Graph 9) (hh : 5≤(High9 g).card) :
    ok (valuation g) highTotal := by
  intro c hc
  obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hc
  have hsub := List.mem_sublistsLen.mp hS
  have hnod : S.Nodup := hsub.1.nodup (List.nodup_finRange 9)
  have h4 : S.toFinset.card=4 := (List.toFinset_card_of_nodup hnod).trans hsub.2
  have hnot : ∃ x : W,3≤degree g x ∧ x∉S := by
    by_contra hn
    have hs : High9 g⊆S.toFinset := by
      intro v hv
      by_contra hno
      exact hn ⟨v,(Finset.mem_filter.mp hv).2,fun hm=>hno (List.mem_toFinset.mpr hm)⟩
    have hc := Finset.card_le_card hs
    omega
  obtain ⟨x,hx,hxs⟩ := hnot
  exact ⟨pos (.high x),List.mem_map.mpr
    ⟨x,List.mem_filter.mpr ⟨List.mem_finRange x,by simp [hxs]⟩,rfl⟩,(value_high _ _).mpr hx⟩

def cap (v : W) : Nat := if v.val<4 then 3 else 4

theorem degree_cap (g : Graph 9) (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9) (v : W) :
    degree g v≤cap v := by
  unfold cap
  split
  · rename_i hv
    let i : Test := ⟨v.val,hv⟩
    have h : fixed9 i=some v := by
      congr 1
    exact deleted_degree_le_tests_pred ha hm v i h
  · exact neighbors_le_tests ha hm v

/-- Redundant but proved degree caps aid the SAT search: at most
three incident edges for a root, four for a nonroot. -/
def capBlock (v : W) : Form :=
  (allVertices.sublistsLen (cap v+1)).map fun S=>
    S.map fun x=>neg (.edge v x)

theorem capBlock_ok (g : Graph 9) (ha : AdmissibleT g fixed9) (hm : MinimalT g fixed9)
    (v : W) : ok (valuation g) (capBlock v) := by
  intro c hc
  obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hc
  have hsub := List.mem_sublistsLen.mp hS
  have hnod : S.Nodup := hsub.1.nodup (List.nodup_finRange 9)
  have hcard : S.toFinset.card=cap v+1 := (List.toFinset_card_of_nodup hnod).trans hsub.2
  have hex : ∃ x∈S,g.adj v x≠true := by
    by_contra hn
    have hs : S.toFinset ⊆ Finset.univ.filter (fun x=>g.adj v x=true) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      by_contra hno
      exact hn ⟨x,List.mem_toFinset.mp hx,hno⟩
    have h := Finset.card_le_card hs
    rw [←FourSmall.degree_eq_filter_card] at h
    have hh := degree_cap g ha hm v
    omega
  obtain ⟨x,hx,hno⟩ := hex
  exact ⟨neg (.edge v x),List.mem_map.mpr ⟨x,by simpa using hx,rfl⟩,
    neg_of_not_true (fun hh=>hno ((value_edge _ _ _).mp hh))⟩

def clauses : Form :=
  (allVertices.map fun v=>[neg (.edge v v)]) ++
  (orientedEdges.map fun (u,v)=>[neg (.edge u v),pos (.edge v u)]) ++
  (allTests.flatMap fun i=>allIndices.flatMap (pmBlock i)) ++
  (allTests.map choicePM) ++
  (canonicalEdges.flatMap fun (u,v)=>forceBlock u v) ++
  (allVertices.flatMap highBlock) ++
  highTotal ++
  (allVertices.flatMap capBlock)

theorem actual_bad_fixed_ok (g : Graph 9) (ha : AdmissibleT g fixed9)
    (hm : MinimalT g fixed9) (hv : 5≤(High9 g).card) :
    ok (valuation g) clauses := by
  unfold clauses
  simp only [ok_append]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · intro c hc
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨neg (.edge v v),by simp,by simp [holds,neg,valuation,g.loopless]⟩
  · intro c hc
    obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hc
    by_cases h : g.adj u v=true
    · exact ⟨pos (.edge v u),by simp,(value_edge _ _ _).mpr (by rwa [g.symm])⟩
    · exact ⟨neg (.edge u v),by simp,neg_of_not_true (fun hh=>h ((value_edge _ _ _).mp hh))⟩
  · apply (ok_flatMap _ _ _).mpr
    intro i _
    exact (ok_flatMap _ _ _).mpr (fun k _=>pmBlock_ok g i k)
  · intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact choicePM_ok g ha i
  · exact (ok_flatMap _ _ _).mpr (fun p _=>forceBlock_ok g hm p.1 p.2)
  · exact (ok_flatMap _ _ _).mpr (fun v _=>highBlock_ok g v)
  · exact highTotal_ok g hv
  · exact (ok_flatMap _ _ _).mpr (fun v _=>capBlock_ok g ha hm v)

def typedCNF : CNF Atom := ⟨(clauses.map CNF.Clause.ofLiterals).toArray⟩
def cnf : CNF Nat := CNF.relabel number typedCNF
def dimacs : String := CNF.dimacs cnf

theorem typed_eval_of_ok (a : Atom→Bool) (h : ok a clauses) :
    typedCNF.eval a=true := by
  change CNF.Sat a typedCNF
  apply CNF.sat_of_all_mem_sat
  intro c hc
  have hmem : c∈(clauses.map CNF.Clause.ofLiterals).toArray := CNF.Internal.mem_iff.mp hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (Array.mem_toArray.mp hmem)
  obtain ⟨l,hl,hl'⟩ := h p hp
  exact CNF.Clause.sat_iff_exists_mem_eq.mpr ⟨l,by simpa [← CNF.Clause.mem_literals_iff] using hl,hl'⟩

noncomputable def numberedAssign (a : Atom→Bool) (n : Nat) : Bool :=
  if h : ∃ x,number x=n then a (Classical.choose h) else false

theorem numberedAssign_roundtrip (a : Atom→Bool) (x : Atom) :
    numberedAssign a (number x)=a x := by
  let h : ∃ y, number y=number x := ⟨x,rfl⟩
  unfold numberedAssign
  rw [dif_pos h]
  exact congrArg a (number_injective (Classical.choose_spec h))

/-- Direct use of the upstream native CNF.relabel theorem, not a
home-built numeric CNF semantics or external DIMACS trust boundary. -/
theorem native_eval_of_ok (a : Atom→Bool) (h : ok a clauses) :
    cnf.eval (numberedAssign a)=true := by
  rw [cnf,CNF.eval_relabel]
  have he : numberedAssign a∘number=a := funext (numberedAssign_roundtrip a)
  rw [he]
  exact typed_eval_of_ok a h

theorem original_bad9_to_SAT (g : Graph 9) (ds : Fin 4→Option W)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) (hv : 5≤(High9 g).card) :
    ∃ a : Nat→Bool, cnf.eval a=true := by
  obtain ⟨G,ha',hm',hv'⟩ := original_bad9_to_fixed g ds ha hm hv
  exact ⟨numberedAssign (valuation G),native_eval_of_ok _ (actual_bad_fixed_ok G ha' hm' hv')⟩

/-- ONLY a proof-producing SAT result checked against the same
concrete CNF can discharge this theorem. No certificate is supplied
here and no previously observed solver outcome is claimed. -/
theorem original9_exclusion_by_lrat (cert : Array LRAT.IntAction)
    (checked : LRAT.check cert cnf) (g : Graph 9) (ds : Fin 4→Option W)
    (ha : AdmissibleT g ds) (hm : MinimalT g ds) :
    (High9 g).card≤4 := by
  by_contra hn
  obtain ⟨a,ha'⟩ := original_bad9_to_SAT g ds ha hm (by omega)
  have hu : cnf.Unsat := LRAT.check_sound cert _ checked
  rw [hu a] at ha'
  contradiction

#print axioms number_injective
#print axioms map_count
#print axioms mateAt_complete
#print axioms pmBlock_ok
#print axioms forceBlock_ok
#print axioms actual_bad_fixed_ok
#print axioms native_eval_of_ok
#print axioms original_bad9_to_SAT
#print axioms original9_exclusion_by_lrat
end LovaszMin.FourNineCNF
