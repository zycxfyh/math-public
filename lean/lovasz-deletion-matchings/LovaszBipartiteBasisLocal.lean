import LovaszBipartiteBasisRelation

namespace LovaszMin.BipartiteBasis
open Classical
noncomputable section

def Unmarked {V I : Type*} (roots : I→V) (u : V) : Prop := ∀ i,roots i≠u

def Leaf {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∀ x, G.Adj u x ↔ x=v

def Mid {V : Type*} (G : SimpleGraph V) (u a v : V) : Prop :=
  a≠v ∧ ∀ x,G.Adj u x ↔ x=a ∨ x=v

abbrev Cut {V : Type*} (u v : V) := {x : V // x≠u ∧ x≠v}

def cutRoot {V I : Type*} {roots : I→V} {u v : V}
    (hu : Unmarked roots u) (hv : Unmarked roots v) (i : I) : Cut u v :=
  ⟨roots i,hu i,hv i⟩

def cutGraph {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph (Cut u v) :=
  G.comap Subtype.val

def insertEquiv {V : Type*} {u v : V} (hne : u≠v) : Cut u v ⊕ Bool ≃ V := by
  let f : Cut u v ⊕ Bool→V := fun x=>match x with
    | .inl w=>w.val
    | .inr c=>if c then v else u
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · cases y
      · exact False.elim (x.property.1 h)
      · exact False.elim (x.property.2 h)
    · cases x
      · exact False.elim (y.property.1 h.symm)
      · exact False.elim (y.property.2 h.symm)
    · cases x <;> cases y <;> simp_all [f,hne,hne.symm]
  · intro x
    by_cases hu:x=u
    · exact ⟨.inr false,by simpa [f,hu]⟩
    by_cases hv:x=v
    · exact ⟨.inr true,by simpa [f,hv]⟩
    exact ⟨.inl ⟨x,hu,hv⟩,rfl⟩

theorem insert_inl {V : Type*} {u v : V} (hne : u≠v) (x : Cut u v) :
    insertEquiv hne (.inl x)=x.val := rfl

def pairIso {V : Type*} {G : SimpleGraph V} {u v : V}
    (hlu : Leaf G u v) (hlv : Leaf G v u) : addPair (cutGraph G u v) ≃g G where
  toEquiv := insertEquiv (G.ne_of_adj ((hlu v).mpr rfl))
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · rfl
    · change G.Adj x.val (if y then v else u) ↔ False
      cases y
      · rw [ite_eq_right (by decide : ¬false=true),G.adj_comm,hlu]; simp [x.property.2]
      · rw [ite_eq_left rfl,G.adj_comm,hlv]; simp [x.property.1]
    · change G.Adj (if x then v else u) y.val ↔ False
      cases x
      · change G.Adj u y.val ↔ False; rw [hlu]; simp [y.property.2]
      · change G.Adj v y.val ↔ False; rw [hlv]; simp [y.property.1]
    · cases x <;> cases y
      · change G.Adj u u ↔ false≠false; simp
      · change G.Adj u v ↔ false≠true; simp [(hlu v).mpr rfl]
      · change G.Adj v u ↔ true≠false; simp [(hlv u).mpr rfl]
      · change G.Adj v v ↔ true≠true; simp

theorem basis_no_pair {I V : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V}
    (h : Basis (mark G roots)) {u v : V} (hu : Unmarked roots u) (hv : Unmarked roots v)
    (hlu : Leaf G u v) (hlv : Leaf G v u) : False := by
  have hn := ((basis_iff_last _).mp h).2
  let e := pairIso hlu hlv
  let A := mark (cutGraph G u v) (cutRoot hu hv)
  have hr : ∀ i,e (.inl (A.roots i))=roots i := by intro i; rfl
  have ha : Admissible A := by
    intro i
    apply (addPair_perfect _ _).mp
    apply (perfect_iso e _).mpr
    change NativePerfect G {roots i}
    exact h.1 i
  exact hn ⟨A,ha,Step.pair e hr⟩

/-- A genuine potential inverse of operation (2): an induced length-three
path with unmarked internal vertices, exact degree two there, and no
already present shortcut. -/
structure Clean {V : Type*} (G : SimpleGraph V) (u v a b : V) : Prop where
  uv : u≠v
  au : a≠u
  av : a≠v
  bu : b≠u
  bv : b≠v
  ab : a≠b
  umid : Mid G u a v
  vmid : Mid G v u b
  noshort : ¬G.Adj a b

def suppressed {V : Type*} (G : SimpleGraph V) {u v a b : V}
    (h : Clean G u v a b) : SimpleGraph (Cut u v) where
  Adj x y := G.Adj x.val y.val ∨ (x.val=a ∧ y.val=b) ∨ (x.val=b ∧ y.val=a)
  symm := by
    constructor
    intro x y hh
    rcases hh with hh|⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl hh.symm
    · exact Or.inr (Or.inr ⟨h2,h1⟩)
    · exact Or.inr (Or.inl ⟨h2,h1⟩)
  loopless := by
    constructor
    intro x hh
    rcases hh with hh|⟨h1,h2⟩|⟨h1,h2⟩
    · exact G.loopless.irrefl _ hh
    · exact h.ab (h1.symm.trans h2)
    · exact h.ab (h2.symm.trans h1)

def cutA {V : Type*} {G : SimpleGraph V} {u v a b : V} (h : Clean G u v a b) :
    Cut u v := ⟨a,h.au,h.av⟩

def cutB {V : Type*} {G : SimpleGraph V} {u v a b : V} (h : Clean G u v a b) :
    Cut u v := ⟨b,h.bu,h.bv⟩

theorem shortcut_adj {V : Type*} {G : SimpleGraph V} {u v a b : V} (h : Clean G u v a b) :
    (suppressed G h).Adj (cutA h) (cutB h) := Or.inr (Or.inl ⟨rfl,rfl⟩)

def subIso {V : Type*} {G : SimpleGraph V} {u v a b : V} (h : Clean G u v a b) :
    subdivide (suppressed G h) (cutA h) (cutB h) ≃g G where
  toEquiv := insertEquiv h.uv
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · change G.Adj x.val y.val ↔ ((G.Adj x.val y.val ∨
        (x.val=a ∧ y.val=b) ∨ (x.val=b ∧ y.val=a)) ∧
        ¬((x=cutA h ∧ y=cutB h) ∨ (x=cutB h ∧ y=cutA h)))
      simp only [Subtype.ext_iff,cutA,cutB]
      constructor
      · intro he
        refine ⟨Or.inl he,?_⟩
        rintro (⟨hx,hy⟩|⟨hx,hy⟩)
        · exact h.noshort (by simpa [hx,hy] using he)
        · exact h.noshort (by simpa [hx,hy] using he.symm)
      · rintro ⟨he,hn⟩
        rcases he with he|he|he
        · exact he
        · exact False.elim (hn (Or.inl he))
        · exact False.elim (hn (Or.inr he))
    · change G.Adj x.val (if y then v else u) ↔ x=(if y then cutB h else cutA h)
      cases y
      · rw [ite_eq_right (by decide : ¬false=true),ite_eq_right (by decide : ¬false=true),G.adj_comm,h.umid.2]
        simp [Subtype.ext_iff,cutA,x.property.2]
      · rw [ite_eq_left rfl,ite_eq_left rfl,G.adj_comm,h.vmid.2]
        simp [Subtype.ext_iff,cutB,x.property.1]
    · change G.Adj (if x then v else u) y.val ↔ y=(if x then cutB h else cutA h)
      cases x
      · simp [Subtype.ext_iff,cutA,h.umid.2,y.property.2]
      · simp [Subtype.ext_iff,cutB,h.vmid.2,y.property.1]
    · cases x <;> cases y
      · change G.Adj u u ↔ false≠false; simp
      · change G.Adj u v ↔ false≠true; simp [(h.umid.2 v).mpr (Or.inr rfl)]
      · change G.Adj v u ↔ true≠false; simp [(h.vmid.2 u).mpr (Or.inl rfl)]
      · change G.Adj v v ↔ true≠true; simp

theorem basis_no_clean {I V : Type*} [Fintype V] {G : SimpleGraph V} {roots : I→V}
    (hb : Basis (mark G roots)) {u v a b : V}
    (hu : Unmarked roots u) (hv : Unmarked roots v) (h : Clean G u v a b) : False := by
  have hn := ((basis_iff_last _).mp hb).2
  let e := subIso h
  let A := mark (suppressed G h) (cutRoot hu hv)
  have hr : ∀ i,e (.inl (A.roots i))=roots i := by intro i; rfl
  have ha : Admissible A := by
    intro i
    apply (sub_perfect (shortcut_adj h)).mp
    apply (perfect_iso e _).mpr
    change NativePerfect G {roots i}
    exact hb.1 i
  exact hn ⟨A,ha,Step.subdivision (cutA h) (cutB h) (shortcut_adj h) e hr⟩

/-- Sufficient local condition for the ORIGINAL generation-order basis:
no edge predecessor, no unmarked isolated edge, no adjacent unmarked
degree-two vertices (this last condition is slightly stronger than
no clean inverse, but is equivalent in the bipartite minimal class). -/
theorem basis_of_reduced {I V : Type*} [Fintype V] (G : SimpleGraph V) (roots : I→V)
    (ha : Admissible (mark G roots)) (hm : EdgeMinimal (mark G roots))
    (hp : ∀ u v, Unmarked roots u → Unmarked roots v → Leaf G u v → Leaf G v u → False)
    (hs : ∀ u v a b, Unmarked roots u → Unmarked roots v →
      Mid G u a v → Mid G v u b → False) : Basis (mark G roots) := by
  apply (basis_iff_last _).mpr
  refine ⟨ha,?_⟩
  rintro ⟨A,hA,hstep⟩
  cases hstep with
  | edge a b he e hr =>
    obtain ⟨i,hi⟩ := hm a b he
    apply hi
    rw [← hr i]
    exact (perfect_iso e _).mp (hA i)
  | pair e hr =>
    let u := e (Sum.inr false)
    let v := e (Sum.inr true)
    have hu : Unmarked roots u := by intro i he; have hh := e.injective ((hr i).trans he); contradiction
    have hv : Unmarked roots v := by intro i he; have hh := e.injective ((hr i).trans he); contradiction
    apply hp u v hu hv
    · intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      change (mark G roots).G.Adj (e (Sum.inr false)) (e y) ↔ e y=e (Sum.inr true)
      rw [e.map_adj_iff,e.injective.eq_iff]
      cases y with
      | inl y => simp [addPair]
      | inr y => cases y <;> simp [addPair]
    · intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      change (mark G roots).G.Adj (e (Sum.inr true)) (e y) ↔ e y=e (Sum.inr false)
      rw [e.map_adj_iff,e.injective.eq_iff]
      cases y with
      | inl y => simp [addPair]
      | inr y => cases y <;> simp [addPair]
  | subdivision a b he e hr =>
    let u := e (Sum.inr false)
    let v := e (Sum.inr true)
    have hu : Unmarked roots u := by intro i he; have hh := e.injective ((hr i).trans he); contradiction
    have hv : Unmarked roots v := by intro i he; have hh := e.injective ((hr i).trans he); contradiction
    apply hs u v (e (Sum.inl a)) (e (Sum.inl b)) hu hv
    · refine ⟨by intro he; have hh:=e.injective he; contradiction,?_⟩
      intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      change (mark G roots).G.Adj (e (Sum.inr false)) (e y) ↔ e y=e (Sum.inl a) ∨ e y=e (Sum.inr true)
      rw [e.map_adj_iff,e.injective.eq_iff,e.injective.eq_iff]
      cases y with
      | inl y => simp [subdivide]
      | inr y => cases y <;> simp [subdivide]
    · refine ⟨by intro he; have hh:=e.injective he; contradiction,?_⟩
      intro x
      obtain ⟨y,rfl⟩ := e.surjective x
      change (mark G roots).G.Adj (e (Sum.inr true)) (e y) ↔ e y=e (Sum.inr false) ∨ e y=e (Sum.inl b)
      rw [e.map_adj_iff,e.injective.eq_iff,e.injective.eq_iff]
      cases y with
      | inl y => simp [subdivide]
      | inr y => cases y <;> simp [subdivide]

#print axioms basis_no_pair
#print axioms basis_no_clean
#print axioms basis_of_reduced
end
end LovaszMin.BipartiteBasis
