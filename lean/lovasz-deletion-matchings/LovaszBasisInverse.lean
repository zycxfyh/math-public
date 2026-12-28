/-
UNCOMPILED candidate: original one-step predecessors in the Lovasz
generation relation (He, arXiv:2612.41226v1, §1 and Lemma 4.1).
Operations are edge addition, odd-path extension by two unmarked
vertices, and addition of an unmarked K2 component. We use actual
induced SimpleGraph on the surviving subtype, not arbitrary reduced
data. NativePerfect is the previously checked Mathlib bridge.
-/
import LovaszBasisDecompose
import LovaszBasisAlternation

namespace LovaszMin.BasisCatalog

open Classical
noncomputable section

abbrev CutV {n : ℕ} (u v : Fin n) := {x : Fin n // x≠u ∧ x≠v}

def cutRoot {n : ℕ} {r : I→Fin n} {u v : Fin n}
    (hu : NonRoot r u) (hv : NonRoot r v) (i : I) : CutV u v :=
  ⟨r i, (hu i).symm, (hv i).symm⟩

def cutGraph {n : ℕ} (g : Graph n) (u v : Fin n) : SimpleGraph (CutV u v) where
  Adj x y := g.adj x.val y.val=true
  symm := ⟨fun _ _ h => adj_symm h⟩
  loopless := ⟨fun _ h => adj_ne h rfl⟩

def suppressedGraph {n : ℕ} (g : Graph n) (u v a b : Fin n)
    (hne : a≠b) : SimpleGraph (CutV u v) where
  Adj x y := g.adj x.val y.val=true ∨
    (x.val=a ∧ y.val=b) ∨ (x.val=b ∧ y.val=a)
  symm := by
    constructor
    intro x y h
    rcases h with h|⟨hx,hy⟩|⟨hx,hy⟩
    · exact Or.inl (adj_symm h)
    · exact Or.inr (Or.inr ⟨hy,hx⟩)
    · exact Or.inr (Or.inl ⟨hy,hx⟩)
  loopless := by
    constructor
    intro x h
    rcases h with h|⟨hx,hy⟩|⟨hx,hy⟩
    · exact adj_ne h rfl
    · exact hne (hx.symm.trans hy)
    · exact hne (hy.symm.trans hx)

/-- The precise proposed inverse of operation (2): a simple path with
two internal vertices outside X, each having no other neighbors; the
ends are retained, distinct, and the shortcut did not already exist.
The suppressed graph literally has that shortcut in place of the path. -/
structure SubdivisionCut {n : ℕ} (g : Graph n) (r : I→Fin n)
    (u v a b : Fin n) : Prop where
  hu : NonRoot r u
  hv : NonRoot r v
  uv : u≠v
  au : a≠u
  av : a≠v
  bu : b≠u
  bv : b≠v
  ab : a≠b
  uMid : Mid g u a v
  vMid : Mid g v u b
  absent : g.adj a b≠true

/-- Local last-operation formulation of the original generation order.
Not a shortcut definition in terms of the desired reduced properties:
each inadmissibility is about an explicitly reconstructed smaller
graph after a legal original reverse operation. NoEdgePredecessor is
the existing Minimal definition. A proof connecting this formulation
to the transitive rooted generation relation is still needed, including
forward preservation of admissibility and invariance under root-fixing
isomorphisms. -/
structure NoAdmissibleLastStep {n : ℕ} (g : Graph n) (r : I→Fin n) : Prop where
  admissible : ∀ i, Perfect g (some (r i))
  roots_inj : Function.Injective r
  noEdgePredecessor : Minimal g (marks r)
  noK2Predecessor : ∀ (u v : Fin n) (hu : NonRoot r u) (hv : NonRoot r v),
      Leaf g u v → Leaf g v u →
      ¬NativeAdmissible (cutGraph g u v) (fun i => {cutRoot hu hv i})
  noSubdivisionPredecessor : ∀ (u v a b : Fin n) (P : SubdivisionCut g r u v a b),
      ¬NativeAdmissible (suppressedGraph g u v a b P.ab)
        (fun i => {cutRoot P.hu P.hv i})

/-- The old mate function restricted/repaired on the smaller graph
yields the actual native pairing.  This is a generic proof adapter
between the two already-checked matching interfaces. -/
theorem native_perfect_of_mate {V : Type*} (G : SimpleGraph V) (q : V)
    (m : V→V) (hn : ∀ x, x≠q → m x≠q)
    (hi : ∀ x, x≠q → m (m x)=x)
    (he : ∀ x, x≠q → G.Adj x (m x)) :
    NativePerfect G {q} := by
  let R : V→V→Prop := fun x y => x≠q ∧ m x=y
  refine ⟨R,⟨?_,?_,?_⟩⟩
  · intro x y h
    obtain ⟨hx,rfl⟩ := h
    exact ⟨hn x hx,hi x hx⟩
  · intro x y h
    obtain ⟨hx,rfl⟩ := h
    exact ⟨by simpa using hx,by simpa using hn x hx,he x hx⟩
  · intro x hx
    have hx' : x≠q := by simpa using hx
    exact ⟨m x,⟨hx',rfl⟩,fun y hy=>hy.2.symm⟩

/-- Remove a pair that is already matched to itself as a two-vertex
block. The surviving matching is exactly the old matching restricted
to the subtype. Even when extra shortcut edges exist, it is valid. -/
theorem cut_matched_pair {n : ℕ} {g : Graph n} {q u v : Fin n}
    (hu : q≠u) (hv : q≠v) (hneq : u≠v)
    {m : Fin n→Fin n} (hm : Matching g (some q) m)
    (huv : m u=v) (hvu : m v=u)
    (K : SimpleGraph (CutV u v))
    (incl : ∀ x y : CutV u v, g.adj x.val y.val=true → K.Adj x y) :
    NativePerfect K {⟨q,hu,hv⟩} := by
  have image (x : CutV u v) : m x.val≠u ∧ m x.val≠v := by
    constructor
    · intro he
      have hs := mate_symm hm (fun hh=>x.property.1 hh) he
      rw [huv] at hs
      exact x.property.2 hs.symm
    · intro he
      have hs := mate_symm hm (fun hh=>x.property.2 hh) he
      rw [hvu] at hs
      exact x.property.1 hs.symm
  let f : CutV u v → CutV u v := fun x => ⟨m x.val,image x⟩
  refine native_perfect_of_mate K ⟨q,hu,hv⟩ f ?_ ?_ ?_
  all_goals
    intro x hx
    have hd : some q≠some x.val := by
      intro he
      exact hx (Subtype.ext (Option.some.inj he).symm)
  · intro he
    exact (hm.2 x.val hd).1 (congrArg some (congrArg Subtype.val he).symm)
  · apply Subtype.ext
    exact (hm.2 x.val hd).2.1
  · exact incl _ _ (hm.2 x.val hd).2.2

theorem free_K2_predecessor {n : ℕ} {g : Graph n} {r : I→Fin n}
    (hp : ∀ i, Perfect g (some (r i)))
    {u v : Fin n} (hu : NonRoot r u) (hv : NonRoot r v)
    (hlu : Leaf g u v) (hlv : Leaf g v u) :
    NativeAdmissible (cutGraph g u v) (fun i => {cutRoot hu hv i}) := by
  intro i
  obtain ⟨m,hm⟩ := hp i
  have hd : some (r i)≠some u := fun h=>hu i (Option.some.inj h).symm
  have hmuv := (hlu _).mp (hm.2 u hd).2.2
  have hmvu := mate_symm hm (adj_ne ((hlu v).mpr rfl)) hmuv
  exact cut_matched_pair (hu i).symm (hv i).symm
    (adj_ne ((hlu v).mpr rfl)) hm hmuv hmvu (cutGraph g u v) (fun _ _ h=>h)

theorem basis_noFreeK2 {n : ℕ} {g : Graph n} {r : I→Fin n}
    (B : NoAdmissibleLastStep g r) : NoFreeK2 g r := by
  intro u v hu hv hlu hlv
  exact B.noK2Predecessor u v hu hv hlu hlv
    (free_K2_predecessor B.admissible hu hv hlu hlv)

/-- Pair-switch for four distinct vertices. The old matching contains
a-b and u-v, and a-u / b-v are edges. Its support is precisely these
four old-matched vertices. The original deletion remains unchanged.
This invokes actual coord_patch, no abstract cycling oracle. -/
theorem four_switch {n : ℕ} {g : Graph n} {q a b u v : Fin n}
    {m : Fin n→Fin n} (hm : Matching g (some q) m)
    (ab:a≠b) (au:a≠u) (av:a≠v) (bu:b≠u) (bv:b≠v) (uv:u≠v)
    (hab:m a=b) (huv:m u=v)
    (eau:g.adj a u=true) (ebv:g.adj b v=true) :
    ∃ m', Matching g (some q) m' ∧ m' a=u := by
  have hba := mate_symm hm ab hab
  have hvu := mate_symm hm uv huv
  have aB : a.val≠b.val := fun h=>ab (Fin.ext h)
  have aU : a.val≠u.val := fun h=>au (Fin.ext h)
  have aV : a.val≠v.val := fun h=>av (Fin.ext h)
  have bU : b.val≠u.val := fun h=>bu (Fin.ext h)
  have bV : b.val≠v.val := fun h=>bv (Fin.ext h)
  have uV : u.val≠v.val := fun h=>uv (Fin.ext h)
  let S := fun x => x=a.val ∨ x=b.val ∨ x=u.val ∨ x=v.val
  let f := fun x => if x=a.val then u.val else if x=u.val then a.val
       else if x=b.val then v.val else b.val
  have hS (x) (hx:S x) : x < n := by
    rcases hx with rfl|rfl|rfl|rfl <;> exact Fin.isLt _
  have closed (x) (hx:S x) : S (coord m x) ∧ coord m x≠x := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp [S,coord_fin,hab,hba,huv,hvu,aB,aB.symm,uV,uV.symm]
  have hq : ¬S q.val := by
    intro h
    exact (closed _ h).2 ((coord_fixed hm q.val q.isLt).mpr rfl)
  have e1 : AdjN g a.val u.val := ⟨a.isLt,u.isLt,eau⟩
  have e2 : AdjN g b.val v.val := ⟨b.isLt,v.isLt,ebv⟩
  have laws (x) (hx:S x) : S (f x) ∧ f (f x)=x ∧ AdjN g x (f x) := by
    rcases hx with rfl|rfl|rfl|rfl <;>
      simp [S,f,aB,aU,aV,bU,bV,uV,aB.symm,aU.symm,aV.symm,bU.symm,bV.symm,uV.symm,
        e1,e2,adjN_symm e1,adjN_symm e2]
  obtain ⟨m',hm',he⟩ := coord_patch hm S f hS hq
    (fun x hx=>(closed x hx).1) (fun x hx=>(laws x hx).1)
    (fun x hx=>(laws x hx).2.1) (fun x hx=>(laws x hx).2.2)
  exact ⟨m',hm',Fin.ext (by simpa [coord_fin,S,f] using he a.val a.isLt)⟩

/-- Adjacent unmarked degree-two vertices in an edge-minimal graph
necessarily form a clean bisubdivision, with different neighbors and
no shortcut. Forced edges establish both conditions. -/
theorem adjacent_U_is_clean {n : ℕ} {g : Graph n} {r : I→Fin n}
    (hmin : Minimal g (marks r))
    (hp : ∀ i,Perfect g (some (r i)))
    {u v : Fin n} (hu : U g r u) (hv : U g r v)
    (euv:g.adj u v=true) :
    ∃ a b, SubdivisionCut g r u v a b := by
  obtain ⟨hu,aa,cc,hmid⟩ := hu
  obtain ⟨hv,bb,dd,hmiv⟩ := hv
  have hexA : ∃ a, Mid g u a v := by
    rcases (hmid.2 v).mp euv with h|h
    · subst aa
      exact ⟨cc,hmid.1.symm,fun w=>(hmid.2 w).trans (or_comm)⟩
    · subst cc
      exact ⟨aa,hmid⟩
  have hexB : ∃ b, Mid g v u b := by
    rcases (hmiv.2 u).mp (adj_symm euv) with h|h
    · subst bb
      exact ⟨dd,hmiv⟩
    · subst dd
      exact ⟨bb,hmiv.1.symm,fun w=>(hmiv.2 w).trans (or_comm)⟩
  obtain ⟨a,hmida⟩ := hexA
  obtain ⟨b,hmidb⟩ := hexB
  have ea : g.adj a u=true := adj_symm ((hmida.2 a).mpr (Or.inl rfl))
  have eb : g.adj b v=true := adj_symm ((hmidb.2 b).mpr (Or.inr rfl))
  have au : a≠u := adj_ne ea
  have bv : b≠v := adj_ne eb
  have av : a≠v := hmida.1
  have bu : b≠u := hmidb.1.symm
  have uv : u≠v := adj_ne euv
  obtain ⟨i,hi⟩ := edge_forced hmin ea
  obtain ⟨m,hm⟩ := hp i
  have hua : m u=a := (hi m hm).2
  have hva : m v=b := by
    have hd : some (r i)≠some v := fun h=>hv i (Option.some.inj h).symm
    rcases (hmidb.2 _).mp (hm.2 v hd).2.2 with h|h
    · have hh := mate_symm hm uv.symm h
      rw [hua] at hh
      exact False.elim (av hh)
    · exact h
  have hab : a≠b := by
    intro he
    have h1 := mate_symm hm au.symm hua
    have h2 := mate_symm hm bv.symm hva
    rw [he,h2] at h1
    exact uv h1.symm
  have hmissing : g.adj a b≠true := by
    intro eab
    obtain ⟨j,hj⟩ := edge_forced hmin eab
    obtain ⟨m,hm⟩ := hp j
    have hab' := (hj m hm).1
    have huv : m u=v := by
      have hd : some (r j)≠some u := fun h=>hu j (Option.some.inj h).symm
      rcases (hmida.2 _).mp (hm.2 u hd).2.2 with h|h
      · have hh := mate_symm hm au.symm h
        rw [hab'] at hh
        exact False.elim (bu hh)
      · exact h
    obtain ⟨m',hm',hnew⟩ := four_switch hm hab au av bu bv uv hab' huv ea eb
    have hf := (hj m' hm').1
    rw [hnew] at hf
    exact bu hf.symm
  exact ⟨a,b,hu,hv,uv,au,av,bu,bv,hab,hmida,hmidb,hmissing⟩

/-- If the original matching does not pair the two internal vertices
together, it uses both end-edges of their path. Replace those by the
new shortcut in the surviving graph. This handles every matching,
not only a pre-selected witness. -/
theorem suppress_outer_pairs {n : ℕ} {g : Graph n} {r : I→Fin n}
    {u v a b : Fin n} (P : SubdivisionCut g r u v a b) (i:I)
    {m : Fin n→Fin n} (hm : Matching g (some (r i)) m)
    (hua:m u=a) (hvb:m v=b) :
    NativePerfect (suppressedGraph g u v a b P.ab) {cutRoot P.hu P.hv i} := by
  have hau := mate_symm hm P.au.symm hua
  have hbv := mate_symm hm P.bv.symm hvb
  have har : a≠r i := by
    intro he
    have hn := (hm.2 u (fun h=>P.hu i (Option.some.inj h).symm)).1
    rw [hua,he] at hn
    exact hn rfl
  have hbr : b≠r i := by
    intro he
    have hn := (hm.2 v (fun h=>P.hv i (Option.some.inj h).symm)).1
    rw [hvb,he] at hn
    exact hn rfl
  let f0 := fun x : Fin n => if x=a then b else if x=b then a else m x
  have kept (x : CutV u v) : f0 x.val≠u ∧ f0 x.val≠v := by
    by_cases ha:x.val=a
    · simp [f0,ha,P.bu,P.bv]
    by_cases hb:x.val=b
    · simp [f0,ha,hb,P.ab.symm,P.au,P.av]
    have hnu : m x.val≠u := by
      intro h
      have he := mate_symm hm x.property.1 h
      rw [hua] at he
      exact ha he.symm
    have hnv : m x.val≠v := by
      intro h
      have he := mate_symm hm x.property.2 h
      rw [hvb] at he
      exact hb he.symm
    simp [f0,ha,hb,hnu,hnv]
  let f : CutV u v → CutV u v := fun x=>⟨f0 x.val,kept x⟩
  have laws (x : CutV u v) (hx : x≠cutRoot P.hu P.hv i) :
      f x≠cutRoot P.hu P.hv i ∧ f (f x)=x ∧ (suppressedGraph g u v a b P.ab).Adj x (f x) := by
    have hd : some (r i)≠some x.val := by
      intro hh
      exact hx (Subtype.ext (Option.some.inj hh).symm)
    by_cases ha:x.val=a
    · have hval : (f x).val=b := by simp [f,f0,ha]
      refine ⟨?_,?_,?_⟩
      · intro he
        exact hbr (hval.symm.trans (congrArg Subtype.val he))
      · apply Subtype.ext
        change f0 (f x).val=x.val
        rw [hval,ha]
        simp [f0,P.ab.symm]
      · exact Or.inr (Or.inl ⟨ha,hval⟩)
    by_cases hb:x.val=b
    · have hval : (f x).val=a := by simp [f,f0,hb,P.ab.symm]
      refine ⟨?_,?_,?_⟩
      · intro he
        exact har (hval.symm.trans (congrArg Subtype.val he))
      · apply Subtype.ext
        change f0 (f x).val=x.val
        rw [hval,hb]
        simp [f0]
      · exact Or.inr (Or.inr ⟨hb,hval⟩)
    have hma : m x.val≠a := by
      intro hh
      have he := mate_symm hm ha hh
      rw [hau] at he
      exact x.property.1 he.symm
    have hmb : m x.val≠b := by
      intro hh
      have he := mate_symm hm hb hh
      rw [hbv] at he
      exact x.property.2 he.symm
    have hval : (f x).val=m x.val := by simp [f,f0,ha,hb]
    refine ⟨?_,?_,?_⟩
    · intro he
      apply (hm.2 x.val hd).1
      exact congrArg some ((hval.symm.trans (congrArg Subtype.val he)).symm)
    · apply Subtype.ext
      change f0 (f x).val=x.val
      rw [hval]
      simpa [f0,hma,hmb] using (hm.2 x.val hd).2.1
    · left
      rw [hval]
      exact (hm.2 x.val hd).2.2
  exact native_perfect_of_mate _ _ f (fun x hx=>(laws x hx).1)
    (fun x hx=>(laws x hx).2.1) (fun x hx=>(laws x hx).2.2)

/-- Full inverse of two-subdivision on the original class: either
drop the matched internal edge or replace the forced end pairs. -/
theorem subdivision_predecessor_admissible {n : ℕ} {g : Graph n} {r : I→Fin n}
    (hp : ∀ i,Perfect g (some (r i)))
    {u v a b : Fin n} (P : SubdivisionCut g r u v a b) :
    NativeAdmissible (suppressedGraph g u v a b P.ab)
      (fun i => {cutRoot P.hu P.hv i}) := by
  intro i
  obtain ⟨m,hm⟩ := hp i
  have hdu : some (r i)≠some u := fun h=>P.hu i (Option.some.inj h).symm
  have hdv : some (r i)≠some v := fun h=>P.hv i (Option.some.inj h).symm
  rcases (P.uMid.2 _).mp (hm.2 u hdu).2.2 with hua|huv
  · have hvb : m v=b := by
      rcases (P.vMid.2 _).mp (hm.2 v hdv).2.2 with hvu|hvb
      · have he := mate_symm hm P.uv.symm hvu
        rw [hua] at he
        exact False.elim (P.av he)
      · exact hvb
    exact suppress_outer_pairs P i hm hua hvb
  · exact cut_matched_pair (P.hu i).symm (P.hv i).symm P.uv hm huv
      (mate_symm hm P.uv huv) _ (fun _ _ h=>Or.inl h)

theorem basis_independentU {n : ℕ} {g : Graph n} {r : I→Fin n}
    (B : NoAdmissibleLastStep g r) : IndependentU g r := by
  intro u v hu hv he
  obtain ⟨a,b,P⟩ := adjacent_U_is_clean B.noEdgePredecessor B.admissible hu hv he
  exact B.noSubdivisionPredecessor u v a b P
    (subdivision_predecessor_admissible B.admissible P)

noncomputable def basis_reducedInput {n : ℕ} {g : Graph n} {r : I→Fin n}
    (B : NoAdmissibleLastStep g r) : ReducedInput g r where
  roots_inj := B.roots_inj
  minimal := B.noEdgePredecessor
  selected i := Classical.choose (B.admissible i)
  valid i := Classical.choose_spec (B.admissible i)
  noFree := basis_noFreeK2 B
  independent := basis_independentU B

#print axioms cut_matched_pair
#print axioms free_K2_predecessor
#print axioms four_switch
#print axioms adjacent_U_is_clean
#print axioms subdivision_predecessor_admissible
#print axioms basis_reducedInput

end
end LovaszMin.BasisCatalog
