/- STATIC, not compiled. Eight-position local detour certificate for
   Du–Zhan revised ST problem (arXiv:2612.21926v1, Conjecture 4).
   No global conjecture claim. Only actual word labels and selected
   external hubs, pairwise no aliasing, genuine adjacent path edges. -/
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Basic
namespace FCSTFour

abbrev Token := Sum (Fin 8) (Fin 8)

/-- Left token names a path position; right token names the hub of
    that position. Right-token indices themselves are not hub identities. -/
def key (w : Fin 8 → Fin 4) : Token → Sum (Fin 8) (Fin 4)
  | .inl i => .inl i
  | .inr i => .inr (w i)

def tokenAdj (w : Fin 8 → Fin 4) : Token → Token → Prop
  | .inl i,.inl j => i.val+1=j.val ∨ j.val+1=i.val
  | .inl i,.inr j => w i=w j
  | .inr i,.inl j => w i=w j
  | .inr _,.inr _ => False

instance (w : Fin 8 → Fin 4) : DecidableRel (tokenAdj w) := fun a b => by
  cases a <;> cases b <;> unfold tokenAdj <;> infer_instance

def RouteOK (w : Fin 8 → Fin 4) (p : List Token) : Prop :=
  p.head?=some (.inl 0) ∧ p.getLast?=some (.inl 7) ∧ 8 < p.length ∧
    p.Pairwise (fun a b => key w a ≠ key w b) ∧ p.IsChain (tokenAdj w)

instance (w : Fin 8 → Fin 4) (p : List Token) : Decidable (RouteOK w p) := by
  unfold RouteOK
  infer_instance

def AdjacentNE (w : Fin 8 → Fin 4) : Prop :=
  ∀ i : Fin 7, w i.castSucc ≠ w i.succ
instance (w : Fin 8 → Fin 4) : Decidable (AdjacentNE w) := by
  unfold AdjacentNE
  infer_instance

def word8 (a b c d e f : Fin 4) (i : Fin 8) : Fin 4 :=
  if i.val=0 then 0 else if i.val=1 then 1 else if i.val=2 then a
  else if i.val=3 then b else if i.val=4 then c else if i.val=5 then d
  else if i.val=6 then e else f

def labelRename (a b c d : Fin 4) (i : Fin 4) : Fin 4 :=
  if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d

/-- The finite relabeling needed to fix the first two unequal letters.
    The witness is a genuine injective map, not a coloring collapse. -/
theorem normalize_pair : ∀ x y : Fin 4, x≠y →
    ∃ a b c d : Fin 4,
      (∀ i j, labelRename a b c d i=labelRename a b c d j → i=j) ∧
      labelRename a b c d x=0 ∧ labelRename a b c d y=1 := by decide +kernel

theorem word8_represent (w : Fin 8 → Fin 4) (h0 : w 0=0) (h1 : w 1=1) :
    word8 (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) = w := by
  funext i
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by
    revert i
    decide +kernel
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [word8,h0,h1]

theorem key_comp (w : Fin 8 → Fin 4) (f : Fin 4 → Fin 4) (a : Token) :
    key (f ∘ w) a = Sum.map id f (key w a) := by
  cases a <;> rfl

theorem token_adj_pull (w : Fin 8 → Fin 4) (f : Fin 4 → Fin 4)
    (hf : Function.Injective f) (a b : Token)
    (h : tokenAdj (f ∘ w) a b) : tokenAdj w a b := by
  cases a <;> cases b
  · exact h
  · exact hf h
  · exact hf h
  · exact h

theorem route_pull (w : Fin 8 → Fin 4) (f : Fin 4 → Fin 4)
    (hf : Function.Injective f) (p : List Token)
    (h : RouteOK (f ∘ w) p) : RouteOK w p := by
  obtain ⟨h0,h7,hl,hn,hc⟩ := h
  refine ⟨h0,h7,hl,?_,hc.imp (token_adj_pull w f hf)⟩
  apply hn.imp
  intro a b hab heq
  apply hab
  rw [key_comp,key_comp,heq]

end FCSTFour
