import FCSTParityHubClosure
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Expand a labelled step by its actual hub, when any. Disjoint
summands preserve vertex identity even with arbitrary underlying types. -/
namespace FCSTParity
universe u v w
variable {S : Type u} {T : Type v} {V : Type w}

def expandTail : List (Option T × S) → List (S ⊕ T)
  | [] => []
  | (none,a)::p => Sum.inl a :: expandTail p
  | (some t,a)::p => Sum.inr t :: Sum.inl a :: expandTail p

theorem expand_append (p q : List (Option T × S)) :
    expandTail (p ++ q) = expandTail p ++ expandTail q := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨k,a⟩
    cases k <;> simp [expandTail,ih]

theorem expand_left_mem (p : List (Option T × S)) (a : S) :
    Sum.inl a ∈ expandTail p ↔ a ∈ p.map Prod.snd := by
  induction p with
  | nil => simp [expandTail]
  | cons e p ih =>
    rcases e with ⟨k,b⟩
    cases k <;> simp [expandTail,ih]

theorem expand_right_mem (p : List (Option T × S)) (t : T) :
    Sum.inr t ∈ expandTail p ↔ t ∈ usedHubs p := by
  induction p with
  | nil => simp [expandTail,usedHubs]
  | cons e p ih =>
    rcases e with ⟨k,b⟩
    cases k <;> simp [expandTail,used_cons,tagList,ih]

theorem expand_length (p : List (Option T × S)) :
    (expandTail p).length = p.length + (usedHubs p).length := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rcases e with ⟨k,a⟩
    cases k <;> simp [expandTail,used_cons,tagList,ih] <;> omega

theorem expand_nodup (p : List (Option T × S))
    (hs : (p.map Prod.snd).Nodup) (ht : (usedHubs p).Nodup) :
    (expandTail p).Nodup := by
  induction p with
  | nil => simp [expandTail]
  | cons e p ih =>
    rcases e with ⟨k,a⟩
    have hs' := List.nodup_cons.mp (show (a :: p.map Prod.snd).Nodup from hs)
    cases k with
    | none =>
      have hd := ih hs'.2 (by simpa [used_cons,tagList] using ht)
      exact List.nodup_cons.mpr ⟨fun hm => hs'.1 ((expand_left_mem p a).mp hm),hd⟩
    | some t =>
      have ht' : (t :: usedHubs p).Nodup := by simpa [used_cons,tagList] using ht
      have hh := List.nodup_cons.mp ht'
      have hd := ih hs'.2 hh.2
      change (Sum.inr t :: Sum.inl a :: expandTail p).Nodup
      apply List.nodup_cons.mpr
      refine ⟨?_,List.nodup_cons.mpr ⟨fun hm => hs'.1 ((expand_left_mem p a).mp hm),hd⟩⟩
      intro hm
      rcases List.mem_cons.mp hm with h|h
      · cases h
      · exact hh.1 ((expand_right_mem p t).mp h)

theorem expand_path_nodup (a : S) (p : List (Option T × S))
    (hs : (vertices a p).Nodup) (ht : (usedHubs p).Nodup) :
    (Sum.inl a :: expandTail p).Nodup :=
  List.nodup_cons.mpr ⟨fun hm => (List.nodup_cons.mp hs).1
    ((expand_left_mem p a).mp hm),expand_nodup p (List.nodup_cons.mp hs).2 ht⟩

theorem expanded_actual_chain (G : SimpleGraph V) (e : S ⊕ T → V)
    (A : T → S → Prop)
    (hattach : ∀ t a, A t a → G.Adj (e (.inl a)) (e (.inr t)))
    (a : S) (p : List (Option T × S))
    (hl : Legs (attachmentLeg (fun a b => G.Adj (e (.inl a)) (e (.inl b))) A) a p) :
    ((Sum.inl a :: expandTail p).map e).IsChain G.Adj := by
  induction p generalizing a with
  | nil => exact List.IsChain.singleton _
  | cons step p ih =>
    rcases step with ⟨k,b⟩
    cases k with
    | none =>
      change G.Adj (e (.inl a)) (e (.inl b)) ∧
        Legs (attachmentLeg (fun a b => G.Adj (e (.inl a)) (e (.inl b))) A) b p at hl
      exact List.IsChain.cons_cons hl.1 (ih b hl.2)
    | some t =>
      change (a ≠ b ∧ A t a ∧ A t b) ∧
        Legs (attachmentLeg (fun a b => G.Adj (e (.inl a)) (e (.inl b))) A) b p at hl
      exact List.IsChain.cons_cons (hattach t a hl.1.2.1)
        (List.IsChain.cons_cons (hattach t b hl.1.2.2).symm (ih b hl.2))

theorem expand_close_last (y x : S) (r : List (Option T × S)) (k : Option T) :
    (Sum.inl y :: expandTail (r ++ [(k,x)])).getLast? = some (Sum.inl x) := by
  rw [expand_append]
  change ((Sum.inl y :: expandTail r) ++ expandTail [(k,x)]).getLast? = some (Sum.inl x)
  rw [List.getLast?_append]
  cases k <;> rfl

end FCSTParity
