/- Independently exposed original definitions:
   Amarilli, Monet, Suciu arXiv:2401.16210v1 Defs 3.1/3.2 and §7;
   Wilhelm arXiv:2608.19414v1 Def 3.1 and §3.1.
   The set universe is the represented finite bounded poset; top is excluded.
   Each witness is a finite binary syntax tree, sufficient for the original
   dot-algebra whose disjoint union can also be n-ary. -/
import Height3WinningDraft
set_option autoImplicit false

namespace NCIHeight3.Poset

variable {α : Type}

inductive DaTree (α : Type) where
  | empty
  | principal (v : α)
  | plus (left right : DaTree α)
  | minus (left right : DaTree α)

def IsDaLeaf : DaTree α → Prop
  | .empty | .principal _ => True
  | _ => False

def LeftLinearDa : DaTree α → Prop
  | .empty | .principal _ => True
  | .plus l r | .minus l r => LeftLinearDa l ∧ IsDaLeaf r

/-- The independent full binary tree evaluation relation, with actual
    disjoint-union and subset-complement guards at every internal node. -/
inductive DaEvaluates (P : FiniteBoundedPoset α) (mu : α → Int) :
    DaTree α → (α → Bool) → Prop
  | empty : DaEvaluates P mu .empty (fun _ => false)
  | principal (v : α) (allowed : LeafAllowed P mu v) :
      DaEvaluates P mu (.principal v) (fun x => P.leB x v)
  | plus {l r : DaTree α} {s t : α → Bool}
      (left : DaEvaluates P mu l s) (right : DaEvaluates P mu r t)
      (disjoint : ∀ x, t x = true → s x = false) :
      DaEvaluates P mu (.plus l r) (fun x => s x || t x)
  | minus {l r : DaTree α} {s t : α → Bool}
      (left : DaEvaluates P mu l s) (right : DaEvaluates P mu r t)
      (contained : ∀ x, t x = true → s x = true) :
      DaEvaluates P mu (.minus l r) (fun x => s x && !t x)

theorem legalTreeToDa (P : FiniteBoundedPoset α) (mu : α → Int)
    {s : α → Bool} (tree : LegalTree P mu s) :
    ∃ d : DaTree α, LeftLinearDa d ∧ DaEvaluates P mu d s := by
  induction tree with
  | empty => exact ⟨.empty, trivial, .empty⟩
  | add left v allowed disjoint ih =>
    obtain ⟨d, hd, he⟩ := ih
    exact ⟨.plus d (.principal v), ⟨hd, trivial⟩,
      .plus he (.principal v allowed) disjoint⟩
  | sub left v allowed contained ih =>
    obtain ⟨d, hd, he⟩ := ih
    exact ⟨.minus d (.principal v), ⟨hd, trivial⟩,
      .minus he (.principal v allowed) contained⟩

/-- Literal parity from the paper's ordered list of picked vertices. -/
def toggleParity (P : FiniteBoundedPoset α) (vs : List α) (x : α) : Bool :=
  decide ((vs.countP (fun v => P.leB x v)) % 2 = 1)

/-- Reference condition: non-top nonzero-Möbius picks, all principal downset
    points share the current parity with the selected vertex itself. -/
inductive OriginalToggle (P : FiniteBoundedPoset α) (mu : α → Int) : List α → Prop
  | empty : OriginalToggle P mu []
  | step {vs : List α} (prev : OriginalToggle P mu vs) (v : α)
      (allowed : LeafAllowed P mu v)
      (uniform : ∀ x, P.leB x v = true →
        toggleParity P vs x = toggleParity P vs v) :
      OriginalToggle P mu (vs ++ [v])

theorem parityAppend (P : FiniteBoundedPoset α) (vs : List α) (v x : α) :
    toggleParity P (vs ++ [v]) x =
      (if P.leB x v then !toggleParity P vs x else toggleParity P vs x) := by
  unfold toggleParity
  rw [List.countP_append, List.countP_cons]
  simp only [List.countP_nil, Nat.zero_add]
  cases hv : P.leB x v
  · simp [hv]
  · simp only [hv, Bool.true_eq, ↓reduceIte]
    have h := Nat.mod_lt (vs.countP (fun w => P.leB x w)) (by decide : 0 < 2)
    by_cases hp : (vs.countP (fun w => P.leB x w)) % 2 = 1
    · have h0 : (vs.countP (fun w => P.leB x w) + 1) % 2 ≠ 1 := by omega
      simp [hp, h0]
    · have h1 : (vs.countP (fun w => P.leB x w) + 1) % 2 = 1 := by omega
      simp [hp, h1]

theorem legalTreeToToggle (P : FiniteBoundedPoset α) (mu : α → Int)
    {s : α → Bool} (tree : LegalTree P mu s) :
    ∃ vs : List α, OriginalToggle P mu vs ∧ toggleParity P vs = s := by
  induction tree with
  | empty =>
    exact ⟨[], .empty, by funext x; rfl⟩
  | @add s left v allowed disjoint ih =>
    obtain ⟨vs, hv, he⟩ := ih
    have uniform : ∀ x, P.leB x v = true →
        toggleParity P vs x = toggleParity P vs v := by
      intro x hx
      rw [he, disjoint x hx, disjoint v (P.refl v)]
    refine ⟨vs ++ [v], .step hv v allowed uniform, ?_⟩
    funext x
    rw [parityAppend, he]
    cases hx : P.leB x v
    · simp [hx]
    · simp [hx, disjoint x hx]
  | @sub s left v allowed contained ih =>
    obtain ⟨vs, hv, he⟩ := ih
    have uniform : ∀ x, P.leB x v = true →
        toggleParity P vs x = toggleParity P vs v := by
      intro x hx
      rw [he, contained x hx, contained v (P.refl v)]
    refine ⟨vs ++ [v], .step hv v allowed uniform, ?_⟩
    funext x
    rw [parityAppend, he]
    cases hx : P.leB x v
    · simp [hx]
    · simp [hx, contained x hx]

/-- Full quantified original statement in both independently defined interfaces. -/
theorem height3OriginalDaAndToggle [DecidableEq α]
    (P : FiniteBoundedPoset α) (height : HeightThree P) :
    ∃ mu : α → Int, Mobius P mu ∧
      (∀ nu : α → Int, Mobius P nu → nu = mu) ∧
      (∃ d : DaTree α, LeftLinearDa d ∧ DaEvaluates P mu d (target P)) ∧
      (∃ vs : List α, OriginalToggle P mu vs ∧
        ∀ x, toggleParity P vs x = decide (x ≠ P.top)) := by
  obtain ⟨mu, hm, huni, ⟨tree⟩⟩ := height3Original P height
  obtain ⟨vs, hv, he⟩ := legalTreeToToggle P mu tree
  exact ⟨mu, hm, huni, legalTreeToDa P mu tree, vs, hv,
    fun x => congrFun he x⟩

#print axioms legalTreeToDa
#print axioms parityAppend
#print axioms legalTreeToToggle
#print axioms height3OriginalDaAndToggle

end NCIHeight3.Poset

