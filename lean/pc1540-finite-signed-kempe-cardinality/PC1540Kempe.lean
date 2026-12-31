/- STATIC candidate, uncompiled: finite proper four-colorings, literal
   graph Kempe-component switch. Classical WSK operation, no novelty claim. -/
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Prod
namespace PC1540
abbrev Colour := Bool × Bool
variable {V : Type*}

def Proper (r : V → V → Prop) (f : V → Colour) : Prop :=
  ∀ a b, r a b → f a ≠ f b

def first (f : V → Colour) : V → Bool := fun v => (f v).1

def InComponent (r : V → V → Prop) (s : V → Bool) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => r a b ∧ s a = s b) u v

theorem component_refl (r : V → V → Prop) (s : V → Bool) (u : V) :
    InComponent r s u u := Relation.ReflTransGen.refl

theorem component_first_const {r : V → V → Prop} {s : V → Bool} {u v : V}
    (h : InComponent r s u v) : s u = s v := by
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans he.2

theorem edge_component_iff {r : V → V → Prop} (hs : ∀ a b, r a b → r b a)
    (s : V → Bool) (u a b : V) (he : r a b) (hc : s a = s b) :
    InComponent r s u a ↔ InComponent r s u b :=
  ⟨fun h => h.tail ⟨he,hc⟩, fun h => h.tail ⟨hs a b he,hc.symm⟩⟩

noncomputable def componentFlip (r : V → V → Prop) (u : V) (f : V → Colour) :
    V → Colour := by
  classical
  exact fun v => ((f v).1, if InComponent r (first f) u v then !((f v).2) else (f v).2)

theorem flip_first (r : V → V → Prop) (u : V) (f : V → Colour) :
    first (componentFlip r u f) = first f := rfl

theorem flip_involutive (r : V → V → Prop) (u : V) (f : V → Colour) :
    componentFlip r u (componentFlip r u f) = f := by
  classical
  funext v
  apply Prod.ext
  · rfl
  · change (if InComponent r (first (componentFlip r u f)) u v then
        !((componentFlip r u f v).2) else (componentFlip r u f v).2) = (f v).2
    rw [flip_first]
    by_cases h : InComponent r (first f) u v
    · simp [componentFlip,h]
    · simp [componentFlip,h]

theorem flip_proper {r : V → V → Prop} (hs : ∀ a b, r a b → r b a)
    (u : V) {f : V → Colour} (hf : Proper r f) :
    Proper r (componentFlip r u f) := by
  classical
  intro a b he heq
  apply hf a b he
  have hfirst := congrArg Prod.fst heq
  change first f a = first f b at hfirst
  have hm := edge_component_iff hs (first f) u a b he hfirst
  apply Prod.ext hfirst
  have hsecond := congrArg Prod.snd heq
  by_cases ha : InComponent r (first f) u a
  · have hb := hm.mp ha
    have hn : Bool.not (f a).2 = Bool.not (f b).2 := by
      simpa only [componentFlip,if_pos ha,if_pos hb] using hsecond
    cases hA : (f a).2 <;> cases hB : (f b).2 <;> simp_all
  · have hb : ¬ InComponent r (first f) u b := fun h => ha (hm.mpr h)
    simpa only [componentFlip,if_neg ha,if_neg hb] using hsecond

theorem flip_proper_iff {r : V → V → Prop} (hs : ∀ a b, r a b → r b a)
    (u : V) (f : V → Colour) :
    Proper r (componentFlip r u f) ↔ Proper r f := by
  constructor
  · intro h
    have hh := flip_proper hs u h
    rw [flip_involutive] at hh
    exact hh
  · exact flip_proper hs u

noncomputable def flipPerm (r : V → V → Prop) (u : V) : Equiv.Perm (V → Colour) where
  toFun := componentFlip r u
  invFun := componentFlip r u
  left_inv := flip_involutive r u
  right_inv := flip_involutive r u

def relabel (e : Equiv.Perm Colour) : Equiv.Perm (V → Colour) where
  toFun := fun f v => e (f v)
  invFun := fun f v => e.symm (f v)
  left_inv := fun f => funext (fun v => e.symm_apply_apply (f v))
  right_inv := fun f => funext (fun v => e.apply_symm_apply (f v))

theorem relabel_proper_iff (r : V → V → Prop) (e : Equiv.Perm Colour)
    (f : V → Colour) : Proper r (relabel e f) ↔ Proper r f := by
  constructor
  · intro hf a b he h
    exact hf a b he (congrArg e h)
  · intro hf a b he h
    exact hf a b he (e.injective h)

def bitXor (a b : Bool) : Bool := if a then !b else b

def swapColour : Equiv.Perm Colour where
  toFun := fun c => (c.2,c.1)
  invFun := fun c => (c.2,c.1)
  left_inv := by rintro ⟨a,b⟩; rfl
  right_inv := by rintro ⟨a,b⟩; rfl

def shearColour : Equiv.Perm Colour where
  toFun := fun c => (c.1,bitXor c.1 c.2)
  invFun := fun c => (c.1,bitXor c.1 c.2)
  left_inv := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl

def sign (a b : Bool) : Int := if a = b then 1 else -1

theorem sign_flip_left (a b : Bool) : sign (!a) b = -(sign a b) := by
  cases a <;> cases b <;> decide

def centered (a b : Colour) : Int := if a = b then 3 else -1

theorem three_characters (a b : Colour) :
    centered a b =
      sign a.1 b.1 + sign a.2 b.2 + sign (bitXor a.1 a.2) (bitXor b.1 b.2) := by
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

end PC1540
