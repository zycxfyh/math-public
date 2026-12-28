import MatchFullBlock

namespace MatchingCount.MemoTree

inductive Tree (A B : Type*) where
  | leaf : B → Tree A B
  | query : A → Tree A B → Tree A B → Tree A B

variable {Q E R : Type*} [DecidableEq E]

/-- True follows first child. Word is realized, not all syntactic queries. -/
def run {A B : Type*} (b : A → Bool) : Tree A B → B × List A
  | .leaf r => (r, [])
  | .query a yes no =>
      if b a then
        let p := run b yes
        (p.1, a :: p.2)
      else
        let p := run b no
        (p.1, a :: p.2)

def orient (flip b : Bool) : Bool := if flip then !b else b

/-- none denotes query answerable locally; some(e,flip) a canonical distinct
representative query with direction reversal bit. -/
def sourceOracle (localAnswer : Q → Bool) (encode : Q → Option (E × Bool))
    (b : E → Bool) (q : Q) : Bool :=
  match encode q with
  | none => localAnswer q
  | some (e,flip) => orient flip (b e)

def remember (a : E → Bool) (e : E) (z : Bool) : E → Bool :=
  fun f => if f = e then z else a f

def Valid (b : E → Bool) (seen : Finset E) (a : E → Bool) : Prop :=
  ∀ e ∈ seen, a e = b e

theorem valid_remember {b a : E → Bool} {seen : Finset E}
    (h : Valid b seen a) (e : E) :
    Valid b (insert e seen) (remember a e (b e)) := by
  intro f hf
  by_cases he : f = e
  · subst f
    simp [remember]
  · have hm : f ∈ seen := by
      rcases Finset.mem_insert.mp hf with hfe | hfs
      · exact False.elim (he hfe)
      · exact hfs
    simp [remember, he, h f hm]

/-- Constructor receives original tree, finite memo and known
orientation data. True oracle b is NOT an argument. -/
def compile (localAnswer : Q → Bool) (encode : Q → Option (E × Bool)) :
    Tree Q R → Finset E → (E → Bool) → Tree E R
  | .leaf r, _, _ => .leaf r
  | .query q yes no, seen, a =>
      match encode q with
      | none =>
          if localAnswer q then compile localAnswer encode yes seen a
          else compile localAnswer encode no seen a
      | some (e,flip) =>
          if e ∈ seen then
            if orient flip (a e) then compile localAnswer encode yes seen a
            else compile localAnswer encode no seen a
          else
            .query e
              (if orient flip true then
                 compile localAnswer encode yes (insert e seen) (remember a e true)
               else
                 compile localAnswer encode no (insert e seen) (remember a e true))
              (if orient flip false then
                 compile localAnswer encode yes (insert e seen) (remember a e false)
               else
                 compile localAnswer encode no (insert e seen) (remember a e false))

def freshWord : Finset E → List (Option E) → List E
  | _, [] => []
  | seen, none :: xs => freshWord seen xs
  | seen, some e :: xs =>
      if e ∈ seen then freshWord seen xs
      else e :: freshWord (insert e seen) xs

def normalize (encode : Q → Option (E × Bool)) (q : Q) : Option E :=
  (encode q).map Prod.fst

/-- Exact output and exact realized physical query word, per underlying oracle.
Candidate proof is intentionally explicit about both directions and memo state. -/
theorem compile_run (localAnswer : Q → Bool) (encode : Q → Option (E × Bool))
    (b : E → Bool) (s : Tree Q R) (seen : Finset E) (a : E → Bool)
    (h : Valid b seen a) :
    run b (compile localAnswer encode s seen a) =
      ((run (sourceOracle localAnswer encode b) s).1,
       freshWord seen ((run (sourceOracle localAnswer encode b) s).2.map
         (normalize encode))) := by
  induction s generalizing seen a with
  | leaf r => rfl
  | query q yes no ihY ihN =>
      cases hq : encode q with
      | none =>
          cases hb : localAnswer q with
          | false =>
              simpa [compile, hq, hb, run, sourceOracle, normalize, freshWord]
                using ihN seen a h
          | true =>
              simpa [compile, hq, hb, run, sourceOracle, normalize, freshWord]
                using ihY seen a h
      | some ef =>
          rcases ef with ⟨e, flip⟩
          by_cases hm : e ∈ seen
          · have ha : a e = b e := h e hm
            cases hb : orient flip (b e) with
            | false =>
                simpa [compile, hq, hm, ha, hb, run, sourceOracle,
                  normalize, freshWord] using ihN seen a h
            | true =>
                simpa [compile, hq, hm, ha, hb, run, sourceOracle,
                  normalize, freshWord] using ihY seen a h
          · have hn := valid_remember h e
            cases hb : b e
            · have hnf : Valid b (insert e seen) (remember a e false) := by
                simpa [hb] using hn
              cases hf : flip
              · have H := ihN (insert e seen) (remember a e false) hnf
                simp [compile, hq, hm, hb, hf, orient, run, sourceOracle,
                  normalize, freshWord, H]
              · have H := ihY (insert e seen) (remember a e false) hnf
                simp [compile, hq, hm, hb, hf, orient, run, sourceOracle,
                  normalize, freshWord, H]
            · have hnt : Valid b (insert e seen) (remember a e true) := by
                simpa [hb] using hn
              cases hf : flip
              · have H := ihY (insert e seen) (remember a e true) hnt
                simp [compile, hq, hm, hb, hf, orient, run, sourceOracle,
                  normalize, freshWord, H]
              · have H := ihN (insert e seen) (remember a e true) hnt
                simp [compile, hq, hm, hb, hf, orient, run, sourceOracle,
                  normalize, freshWord, H]

def edgeKeys : List (Option E) → Finset E
  | [] => ∅
  | none :: xs => edgeKeys xs
  | some e :: xs => insert e (edgeKeys xs)

theorem union_insert_reassoc (M K : Finset E) (e : E) :
    M ∪ insert e K = insert e M ∪ K := by
  ext x
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

/-- Exact increase of finite memo domain. No assumption on repeat positions,
direction, or transitive inference. -/
theorem fresh_budget (M : Finset E) (xs : List (Option E)) :
    (freshWord M xs).length + M.card = (M ∪ edgeKeys xs).card := by
  induction xs generalizing M with
  | nil => simp [freshWord, edgeKeys]
  | cons z xs ih =>
      cases z with
      | none => simpa [freshWord, edgeKeys] using ih M
      | some e =>
          by_cases h : e ∈ M
          · have hm : insert e M = M := Finset.insert_eq_of_mem h
            simpa only [freshWord, h, if_true, edgeKeys,
              union_insert_reassoc, hm] using ih M
          · have hc : (insert e M).card = M.card + 1 :=
              Finset.card_insert_of_notMem h
            have H := ih (insert e M)
            rw [hc] at H
            simp only [freshWord, h, if_false, List.length_cons, edgeKeys,
              union_insert_reassoc]
            omega

theorem fresh_empty (xs : List (Option E)) :
    (freshWord (∅ : Finset E) xs).length = (edgeKeys xs).card := by
  simpa using fresh_budget (∅ : Finset E) xs

theorem compile_empty_cost (localAnswer : Q → Bool)
    (encode : Q → Option (E × Bool)) (b : E → Bool) (s : Tree Q R) :
    (run b (compile localAnswer encode s ∅ (fun _ => false))).2.length =
      (edgeKeys ((run (sourceOracle localAnswer encode b) s).2.map
        (normalize encode))).card := by
  have h : Valid b ∅ (fun _ => false) := by
    intro e he
    simpa using he
  rw [compile_run localAnswer encode b s ∅ (fun _ => false) h]
  exact fresh_empty _

end MatchingCount.MemoTree
