/- Original Sands–Sauer–Woodrow mono reachability semantics, Apache 2.0:
   Formal Conjectures authors, immutable b6fe7d859c0423d83266ac31f855021101e0bb55
   FormalConjectures/Other/SandsSauerWoodrow.lean L56–77.
   Standard asymmetric closure method: Galeana-Sanchez & O'Reilly-Regueiro,
   Tournaments with kernels by monochromatic paths, CDM 7(2), 2012.
   New independent local proof, neither global SSW nor a priority claim. -/
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card

namespace FCSSWStrictCycle
variable {V C : Type*} {G : Digraph V} {c : V → V → C}

-- Same tournament predicate used in exact FC original: no loops and one direction.
def TournamentLiteral (G : Digraph V) : Prop :=
  (∀ x, ¬ G.Adj x x) ∧ ∀ x y, x≠y → (G.Adj x y ↔ ¬ G.Adj y x)

/-- Literal FC definitions, preserving arbitrary finite monochromatic walks. -/
def MonoReachable (G : Digraph V) (c : V → V → C) (v w : V) : Prop :=
  ∃ i, Relation.ReflTransGen (fun a b => G.Adj a b ∧ c a b = i) v w

def HasRainbowTriangle (G : Digraph V) (c : V → V → C) : Prop :=
  ∃ x y z, x≠y ∧ y≠z ∧ z≠x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧
    c x y≠c y z ∧ c y z≠c z x ∧ c z x≠c x y

def AsymmetricMono (G : Digraph V) (c : V → V → C) (u v : V) : Prop :=
  MonoReachable G c u v ∧ ¬ MonoReachable G c v u

def StrictArc (G : Digraph V) (c : V → V → C) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ MonoReachable G c v u

theorem arc_mono {u v : V} (h : G.Adj u v) : MonoReachable G c u v :=
  ⟨c u v,Relation.ReflTransGen.refl.tail ⟨h,rfl⟩⟩

theorem asymmetric_iff_strict (hT : TournamentLiteral G) {u v : V} :
    AsymmetricMono G c u v ↔ StrictArc G c u v := by
  constructor
  · intro h
    have hne : u≠v := by
      intro he
      subst v
      exact h.2 h.1
    exact ⟨(hT.2 u v hne).mpr (fun ha => h.2 (arc_mono ha)),h.2⟩
  · intro h
    exact ⟨arc_mono h.1,h.2⟩

theorem strict_asymmetric {u v : V} (h : StrictArc G c u v) :
    ¬ StrictArc G c v u := fun h' => h.2 (arc_mono h'.1)

theorem mono2 {a b d : V} (h1 : G.Adj a b) (h2 : G.Adj b d)
    (e1 : c a b=c b d) : MonoReachable G c a d :=
  ⟨c a b,(Relation.ReflTransGen.refl.tail ⟨h1,rfl⟩).tail ⟨h2,e1.symm⟩⟩

theorem mono3 {a b d e : V} (h1 : G.Adj a b) (h2 : G.Adj b d) (h3 : G.Adj d e)
    (e1 : c a b=c b d) (e2 : c b d=c d e) : MonoReachable G c a e :=
  ⟨c a b,((Relation.ReflTransGen.refl.tail ⟨h1,rfl⟩).tail ⟨h2,e1.symm⟩).tail
    ⟨h3,(e1.trans e2).symm⟩⟩

theorem mono4 {a b d e z : V} (h1 : G.Adj a b) (h2 : G.Adj b d)
    (h3 : G.Adj d e) (h4 : G.Adj e z)
    (e1 : c a b=c b d) (e2 : c b d=c d e) (e3 : c d e=c e z) :
    MonoReachable G c a z :=
  ⟨c a b,(((Relation.ReflTransGen.refl.tail ⟨h1,rfl⟩).tail ⟨h2,e1.symm⟩).tail
    ⟨h3,(e1.trans e2).symm⟩).tail ⟨h4,((e1.trans e2).trans e3).symm⟩⟩

theorem triangle_colors (hNR : ¬ HasRainbowTriangle G c)
    {a b d : V} (hab : a≠b) (hbd : b≠d) (hda : d≠a)
    (ha : G.Adj a b) (hb : G.Adj b d) (hd : G.Adj d a) :
    c a b=c b d ∨ c b d=c d a ∨ c a b=c d a := by
  classical
  by_cases e1 : c a b=c b d
  · exact Or.inl e1
  by_cases e2 : c b d=c d a
  · exact Or.inr (Or.inl e2)
  by_cases e3 : c a b=c d a
  · exact Or.inr (Or.inr e3)
  exact False.elim (hNR ⟨a,b,d,hab,hbd,hda,ha,hb,hd,e1,e2,Ne.symm e3⟩)

/-- In a directed triangle with two consecutive strict arcs, those two have the
    same colour. The third arc need not itself be strict. -/
theorem two_strict_triangle (hNR : ¬ HasRainbowTriangle G c)
    {a b d : V} (hab : a≠b) (hbd : b≠d) (hda : d≠a)
    (h1 : StrictArc G c a b) (h2 : StrictArc G c b d) (ha : G.Adj d a) :
    c a b=c b d := by
  rcases triangle_colors hNR hab hbd hda h1.1 h2.1 ha with h|h|h
  · exact h
  · exact False.elim (h1.2 (mono2 h2.1 ha h))
  · exact False.elim (h2.2 (mono2 ha h1.1 h.symm))

theorem no_three_cycle (hNR : ¬ HasRainbowTriangle G c)
    {x y z : V} (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (h1 : StrictArc G c x y) (h2 : StrictArc G c y z)
    (h3 : StrictArc G c z x) : False :=
  h3.2 (mono2 h1.1 h2.1 (two_strict_triangle hNR hxy hyz hzx h1 h2 h3.1))

/-- One forward diagonal in a strict directed 4-cycle. The other diagonal
    forces three consecutive same-colour cycle arcs, reversing a strict arc. -/
theorem no_four_forward_diagonal (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c) (x y z w : V)
    (hne : x≠y ∧ y≠z ∧ z≠w ∧ w≠x ∧ x≠z ∧ y≠w)
    (h1 : StrictArc G c x y) (h2 : StrictArc G c y z)
    (h3 : StrictArc G c z w) (h4 : StrictArc G c w x)
    (hd : G.Adj x z) : False := by
  obtain ⟨hxy,hyz,hzw,hwx,hxz,hyw⟩ := hne
  have ec := two_strict_triangle hNR hzw hwx hxz h3 h4 hd
  by_cases he : G.Adj y w
  · have ed := two_strict_triangle hNR hwx hxy hyw h4 h1 he
    exact h2.2 (mono3 h3.1 h4.1 h1.1 ec ed)
  · have hed := (hT.2 w y (Ne.symm hyw)).mpr he
    have eb := two_strict_triangle hNR hyz hzw (Ne.symm hyw) h2 h3 hed
    exact h1.2 (mono3 h2.1 h3.1 h4.1 eb ec)

theorem no_four_cycle (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c) (x y z w : V)
    (hne : x≠y ∧ y≠z ∧ z≠w ∧ w≠x ∧ x≠z ∧ y≠w)
    (h1 : StrictArc G c x y) (h2 : StrictArc G c y z)
    (h3 : StrictArc G c z w) (h4 : StrictArc G c w x) : False := by
  by_cases hd : G.Adj x z
  · exact no_four_forward_diagonal hT hNR x y z w hne h1 h2 h3 h4 hd
  · obtain ⟨hxy,hyz,hzw,hwx,hxz,hyw⟩ := hne
    exact no_four_forward_diagonal hT hNR z w x y
      ⟨hzw,hwx,hxy,hyz,Ne.symm hxz,Ne.symm hyw⟩ h3 h4 h1 h2
      ((hT.2 z x (Ne.symm hxz)).mpr hd)

/-- Global asymmetric mono-reach, not merely an asymmetric adjacency test. -/
theorem no_asym_three_cycle (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c)
    (x y z : V) (hxy : x≠y) (hyz : y≠z) (hzx : z≠x)
    (h1 : AsymmetricMono G c x y) (h2 : AsymmetricMono G c y z)
    (h3 : AsymmetricMono G c z x) : False :=
  no_three_cycle hNR hxy hyz hzx ((asymmetric_iff_strict hT).mp h1)
    ((asymmetric_iff_strict hT).mp h2) ((asymmetric_iff_strict hT).mp h3)

theorem no_asym_four_cycle (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c) (x y z w : V)
    (hne : x≠y ∧ y≠z ∧ z≠w ∧ w≠x ∧ x≠z ∧ y≠w)
    (h1 : AsymmetricMono G c x y) (h2 : AsymmetricMono G c y z)
    (h3 : AsymmetricMono G c z w) (h4 : AsymmetricMono G c w x) : False :=
  no_four_cycle hT hNR x y z w hne ((asymmetric_iff_strict hT).mp h1)
    ((asymmetric_iff_strict hT).mp h2) ((asymmetric_iff_strict hT).mp h3)
    ((asymmetric_iff_strict hT).mp h4)

end FCSSWStrictCycle
