import LovaszMatching
import LovaszBipartiteReach

namespace LovaszMin.BipartitePairing
open Classical
noncomputable section

abbrev Left {V : Type*} (c : V → Bool) := {v : V // c v = true}
abbrev Right {V : Type*} (c : V → Bool) := {v : V // c v = false}
abbrev Ret {V : Type*} (Z : Finset V) := {v : V // v ∉ Z}
abbrev LeftRet {V : Type*} (c : V → Bool) (Z : Finset V) := {v : V // c v = true ∧ v ∉ Z}
abbrev RightRet {V : Type*} (c : V → Bool) (Z : Finset V) := {v : V // c v = false ∧ v ∉ Z}

def mate {V : Type*} {G : SimpleGraph V} {Z : Finset V} {P : V → V → Prop}
    (h : NativePairing G Z P) (u : Ret Z) : Ret Z :=
  let w := Classical.choose (h.2.2 u.val u.property)
  ⟨w, (h.2.1 _ _ (Classical.choose_spec (h.2.2 u.val u.property)).1).2.1⟩

theorem mate_edge {V : Type*} {G : SimpleGraph V} {Z : Finset V} {P : V → V → Prop}
    (h : NativePairing G Z P) (u : Ret Z) : P u.val (mate h u).val :=
  (Classical.choose_spec (h.2.2 u.val u.property)).1

theorem mate_unique {V : Type*} {G : SimpleGraph V} {Z : Finset V} {P : V → V → Prop}
    (h : NativePairing G Z P) (u : Ret Z) (w : V) (hw : P u.val w) :
    w = (mate h u).val :=
  (Classical.choose_spec (h.2.2 u.val u.property)).2 w hw

theorem mate_involutive {V : Type*} {G : SimpleGraph V} {Z : Finset V} {P : V → V → Prop}
    (h : NativePairing G Z P) : Function.Involutive (mate h) := by
  intro u
  apply Subtype.ext
  exact (mate_unique h (mate h u) u.val (h.1 _ _ (mate_edge h u))).symm

theorem mate_adj {V : Type*} {G : SimpleGraph V} {Z : Finset V} {P : V → V → Prop}
    (h : NativePairing G Z P) (u : Ret Z) : G.Adj u.val (mate h u).val :=
  (h.2.1 _ _ (mate_edge h u)).2.2

theorem mate_color {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {Z : Finset V} {P : V → V → Prop} (h : NativePairing G Z P) (u : Ret Z) :
    c (mate h u).val = !(c u.val) := by
  have hn := hc _ _ (mate_adj h u)
  cases h1 : c u.val <;> cases h2 : c (mate h u).val <;> simp_all

def matchedEquiv {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {Z : Finset V} {P : V → V → Prop} (h : NativePairing G Z P) :
    LeftRet c Z ≃ RightRet c Z where
  toFun u := ⟨(mate h ⟨u.val,u.property.2⟩).val,
    by have hh := mate_color hc h (⟨u.val,u.property.2⟩ : Ret Z)
       simpa [u.property.1] using hh,
    (mate h ⟨u.val,u.property.2⟩).property⟩
  invFun v := ⟨(mate h ⟨v.val,v.property.2⟩).val,
    by have hh := mate_color hc h (⟨v.val,v.property.2⟩ : Ret Z)
       simpa [v.property.1] using hh,
    (mate h ⟨v.val,v.property.2⟩).property⟩
  left_inv u := by
    apply Subtype.ext
    exact congrArg (fun v : Ret Z => v.val) (mate_involutive h (⟨u.val,u.property.2⟩ : Ret Z))
  right_inv v := by
    apply Subtype.ext
    exact congrArg (fun v : Ret Z => v.val) (mate_involutive h (⟨v.val,v.property.2⟩ : Ret Z))

theorem matchedEquiv_adj {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    {Z : Finset V} {P : V → V → Prop} (h : NativePairing G Z P) (u : LeftRet c Z) :
    G.Adj u.val (matchedEquiv hc h u).val :=
  mate_adj h ⟨u.val,u.property.2⟩

/-- Restrict the left side to all but the singleton deletion root. -/
def leftRootEquiv {V : Type*} (c : V → Bool) (r : Left c) :
    {u : Left c // u ≠ r} ≃ LeftRet c {r.val} where
  toFun u := ⟨u.val.val, u.val.property, by
    simpa only [Finset.mem_singleton] using (fun e : u.val.val = r.val => u.property (Subtype.ext e))⟩
  invFun u := ⟨⟨u.val,u.property.1⟩, by
    intro he
    apply u.property.2
    exact Finset.mem_singleton.mpr (congrArg Subtype.val he)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rightRootEquiv {V : Type*} (c : V → Bool) (r : Left c) :
    RightRet c {r.val} ≃ Right c where
  toFun u := ⟨u.val,u.property.1⟩
  invFun u := ⟨u.val,u.property, by
    intro hm
    have he := Finset.mem_singleton.mp hm
    have hn := u.property
    rw [he,r.property] at hn
    contradiction⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rootEquiv {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (r : Left c) {P : V → V → Prop} (h : NativePairing G {r.val} P) :
    {u : Left c // u ≠ r} ≃ Right c :=
  (leftRootEquiv c r).trans ((matchedEquiv hc h).trans (rightRootEquiv c r))

theorem rootEquiv_adj {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (r : Left c) {P : V → V → Prop} (h : NativePairing G {r.val} P)
    (u : {u : Left c // u ≠ r}) :
    G.Adj u.val.val (rootEquiv hc r h u).val :=
  matchedEquiv_adj hc h (leftRootEquiv c r u)

/-- Two singleton deletion tests cannot delete vertices on opposite sides.
Compose the opposite-deletion pairing and the reference pairing to obtain
an injection from the whole left class into itself omitting r. -/
theorem roots_same_color {V : Type*} [Finite V] {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (r : Left c) (s : V) {P Q : V → V → Prop}
    (h : NativePairing G {r.val} P) (hs : NativePairing G {s} Q) :
    c s = true := by
  classical
  by_contra hn
  have hsfalse : c s = false := by cases he : c s <;> simp_all
  let f (u : Left c) : LeftRet c {s} := ⟨u.val,u.property, by
    intro hm
    have he := Finset.mem_singleton.mp hm
    have huc := u.property
    rw [he,hsfalse] at huc
    contradiction⟩
  let e : LeftRet c {s} ≃ RightRet c {s} := matchedEquiv hc hs
  let g (u : Left c) : Right c := ⟨(e (f u)).val,(e (f u)).property.1⟩
  have hg : Function.Injective g := by
    intro a b hab
    have he : e (f a) = e (f b) := Subtype.ext (congrArg (fun v : Right c => v.val) hab)
    exact Subtype.ext (congrArg (fun v : LeftRet c {s} => v.val) (e.injective he))
  let k (u : Left c) : Left c := ((rootEquiv hc r h).symm (g u)).val
  have hk : Function.Injective k := by
    intro a b hab
    apply hg
    apply (rootEquiv hc r h).symm.injective
    exact Subtype.ext hab
  let : Finite (Left c) := Finite.of_injective (fun u : Left c => u.val) Subtype.val_injective
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective hk r
  exact ((rootEquiv hc r h).symm (g u)).property hu

/-- Reference-pair compression. Each nonmatching edge gives an actual arc. -/
def Arc {V : Type*} (G : SimpleGraph V) {c : V → Bool} (r : Left c)
    (e0 : {u : Left c // u ≠ r} ≃ Right c) (u v : Left c) : Prop :=
  u ≠ v ∧ ∃ hv : v ≠ r, G.Adj u.val (e0 ⟨v,hv⟩).val

theorem arc_no_root {V : Type*} {G : SimpleGraph V} {c : V → Bool} {r : Left c}
    {e0 : {u : Left c // u ≠ r} ≃ Right c} (u : Left c) : ¬ Arc G r e0 u r := by
  rintro ⟨_,hr,_⟩
  exact hr rfl

theorem root_reachable {V : Type*} [Finite V] {G : SimpleGraph V} {c : V → Bool}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (r s : Left c) {P Q : V → V → Prop}
    (h0 : NativePairing G {r.val} P) (hs : NativePairing G {s.val} Q) :
    Relation.ReflTransGen (Arc G r (rootEquiv hc r h0)) r s := by
  let e0 := rootEquiv hc r h0
  let es := rootEquiv hc s hs
  let f := es.trans e0.symm
  let : Finite (Left c) := Finite.of_injective (fun u : Left c => u.val) Subtype.val_injective
  apply BipartiteReach.reach_of_complement_injection (Arc G r e0) r s f f.injective
  intro u
  by_cases he : (f u).val = u.val
  · exact Or.inl he
  · refine Or.inr ⟨Ne.symm he, (f u).property, ?_⟩
    have h : e0 (f u) = es u := by simp [f]
    rw [show (⟨(f u).val,(f u).property⟩ : {u : Left c // u ≠ r}) = f u from rfl,h]
    exact rootEquiv_adj hc s hs u

#print axioms matchedEquiv_adj
#print axioms rootEquiv_adj
#print axioms roots_same_color
#print axioms root_reachable
end
end LovaszMin.BipartitePairing
