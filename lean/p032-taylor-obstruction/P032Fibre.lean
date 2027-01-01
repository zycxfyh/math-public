/-
  Explicit linear resolution by weights for a fibre with ab = u = -ba,
  all other products of positive basis elements zero. Every weight is
  covered by induction, not by a bound on word length.
-/
module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Pi

@[expose] public section
noncomputable section

namespace P032Taylor.Strands
variable (k : Type) [Field k] {I : Type} (a b : I)

/-- The intersection of the kernels of all adjacent alternating pair contractions.
A tensor is represented by its coefficients on words of fixed length. -/
def C (n : ℕ) : Submodule k (List I → k) where
  carrier := {f | (∀ w : List I, w.length ≠ n → f w = 0) ∧
    (∀ l r : List I, f (l ++ a::b::r) = f (l ++ b::a::r))}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun w hw => by simp only [Pi.add_apply,hf.1 w hw,hg.1 w hw,add_zero],
           fun l r => by rw [Pi.add_apply,Pi.add_apply,hf.2 l r,hg.2 l r]⟩
  smul_mem' := by
    intro c f hf
    exact ⟨fun w hw => by simp only [Pi.smul_apply,hf.1 w hw,smul_zero],
           fun l r => by rw [Pi.smul_apply,Pi.smul_apply,hf.2 l r]⟩

/-- Read the coefficient tensor with fixed initial letter. -/
def headMap (n : ℕ) (i : I) : C k a b (n+1) →ₗ[k] C k a b n where
  toFun f := ⟨fun w => f.val (i::w),
    fun w hw => f.property.1 _ (by simpa using hw),
    fun l r => f.property.2 (i::l) r⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def row (n : ℕ) : C k a b (n+1) →ₗ[k] (I → C k a b n) where
  toFun f i := headMap k a b n i f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem row_injective (n : ℕ) : Function.Injective (row k a b n) := by
  intro f g eq
  apply Subtype.ext
  funext w
  cases w with
  | nil => rw [f.property.1 [] (by simp),g.property.1 [] (by simp)]
  | cons i w => exact congrArg (fun z : C k a b n => z.val w) (congrFun eq i)

/-- Multiplying the first two letters into the one-dimensional weight-two piece.
With left letter a and second letter b the coefficient is +1. -/
def contract (n : ℕ) : (I → C k a b (n+1)) →ₗ[k] C k a b n where
  toFun g := headMap k a b n b (g a) - headMap k a b n a (g b)
  map_add' := by
    intro f g
    simp only [Pi.add_apply, map_add]
    exact add_sub_add_comm _ _ _ _
  map_smul' := by
    intro r g
    simp only [Pi.smul_apply,map_smul,smul_sub,RingHom.id_apply]

def glued {n : ℕ} (g : I → C k a b n) (w : List I) : k :=
  match w with
  | [] => 0
  | i::t => (g i).val t

def pack {n : ℕ} (g : I → C k a b n)
    (eq : ∀ r, (g a).val (b::r) = (g b).val (a::r)) : C k a b (n+1) := by
  refine ⟨glued k a b g,?_,?_⟩
  · rintro (_|⟨i,w⟩) hw
    · rfl
    · exact (g i).property.1 w (by simpa using hw)
  · rintro (_|⟨i,l⟩) r
    · exact eq r
    · exact (g i).property.2 l r

theorem pack_row {n : ℕ} (g : I → C k a b n) (eq) :
    row k a b n (pack k a b g eq) = g := rfl

theorem row_exact (n : ℕ) :
    Function.Exact (row k a b (n+1)) (contract k a b n) := by
  intro g
  constructor
  · intro h
    have he : headMap k a b n b (g a) = headMap k a b n a (g b) := sub_eq_zero.mp h
    have hs : ∀ r, (g a).val (b::r) = (g b).val (a::r) :=
      fun r => congrArg (fun z : C k a b n => z.val r) he
    exact ⟨pack k a b g hs,pack_row k a b g hs⟩
  · rintro ⟨f,rfl⟩
    apply sub_eq_zero.mpr
    apply Subtype.ext
    funext r
    exact f.property.2 [] r

theorem head_surjective (hab : a ≠ b) (n : ℕ) :
    Function.Surjective (headMap k a b n b) := by
  classical
  induction n with
  | zero =>
    intro v
    let g : I → C k a b 0 := fun _ => v
    have hs : ∀ r, (g a).val (b::r) = (g b).val (a::r) := by
      intro r
      rw [(g a).property.1 _ (by simp),(g b).property.1 _ (by simp)]
    exact ⟨pack k a b g hs,rfl⟩
  | succ n ih =>
    intro v
    obtain ⟨u,hu⟩ := ih (headMap k a b n a v)
    let g : I → C k a b (n+1) := fun i => if i=a then u else v
    have ha : g a=u := by simp [g]
    have hb : g b=v := by simp [g, Ne.symm hab]
    have hs : ∀ r, (g a).val (b::r) = (g b).val (a::r) := by
      intro r
      rw [ha,hb]
      exact congrArg (fun z : C k a b n => z.val r) hu
    exact ⟨pack k a b g hs,hb⟩

theorem contract_surjective (hab : a ≠ b) (n : ℕ) :
    Function.Surjective (contract k a b n) := by
  classical
  intro v
  obtain ⟨u,hu⟩ := head_surjective k a b hab n v
  let g : I → C k a b (n+1) := fun i => if i=a then u else 0
  exact ⟨g,by
    change headMap k a b n b (g a) - headMap k a b n a (g b) = v
    simp [g, Ne.symm hab,hu]⟩

/-- Short exact sequence in every total weight n+2. -/
theorem all_weights (hab : a ≠ b) (n : ℕ) :
    Function.Injective (row k a b (n+1)) ∧
    Function.Exact (row k a b (n+1)) (contract k a b n) ∧
    Function.Surjective (contract k a b n) :=
  ⟨row_injective k a b _,row_exact k a b n,contract_surjective k a b hab n⟩

theorem six_letters (n : ℕ) :
    Function.Injective (row k (0:Fin 6) 1 (n+1)) ∧
    Function.Exact (row k (0:Fin 6) 1 (n+1)) (contract k (0:Fin 6) 1 n) ∧
    Function.Surjective (contract k (0:Fin 6) 1 n) :=
  all_weights k _ _ (by decide) n

end P032Taylor.Strands
