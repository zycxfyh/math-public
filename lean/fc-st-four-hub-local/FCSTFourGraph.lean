/- STATIC, not compiled. Genuine SimpleGraph path interpretation;
   only a local eight-vertex path segment, with at most four distinct
   selected outside hubs. Path and hub representatives do not alias. -/
import FCSTFourCheck
import Mathlib.Combinatorics.SimpleGraph.Paths

namespace FCSTFour
variable {V : Type*}

def interp (p : Fin 8 → V) (hubs : Fin 4 → V) (w : Fin 8 → Fin 4) : Token → V
  | .inl i => p i
  | .inr i => hubs (w i)

theorem interp_key_reflect (p : Fin 8 → V) (hubs : Fin 4 → V)
    (w : Fin 8 → Fin 4) (hp : Function.Injective p)
    (hdisj : ∀ i j, p i ≠ hubs (w j))
    (hident : ∀ i j, hubs (w i)=hubs (w j) → w i=w j)
    (a b : Token) (h : interp p hubs w a=interp p hubs w b) :
    key w a=key w b := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      exact congrArg Sum.inl (hp h)
    | inr j =>
      exact False.elim (hdisj i j h)
  | inr i =>
    cases b with
    | inl j =>
      exact False.elim (hdisj j i h.symm)
    | inr j =>
      exact congrArg Sum.inr (hident i j h)

theorem consecutive_adj (G : SimpleGraph V) (p : Fin 8 → V)
    (hpath : ∀ i : Fin 7, G.Adj (p i.castSucc) (p i.succ))
    {i j : Fin 8} (h : i.val+1=j.val) : G.Adj (p i) (p j) := by
  let k : Fin 7 := ⟨i.val, by have hj := j.isLt; omega⟩
  have hi : k.castSucc=i := Fin.ext rfl
  have hj : k.succ=j := Fin.ext h
  rw [← hi,← hj]
  exact hpath k

theorem interp_adj (G : SimpleGraph V) (p : Fin 8 → V) (hubs : Fin 4 → V)
    (w : Fin 8 → Fin 4)
    (hpath : ∀ i : Fin 7, G.Adj (p i.castSucc) (p i.succ))
    (hattach : ∀ i, G.Adj (p i) (hubs (w i)))
    (a b : Token) (h : tokenAdj w a b) :
    G.Adj (interp p hubs w a) (interp p hubs w b) := by
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      change i.val+1=j.val ∨ j.val+1=i.val at h
      rcases h with h|h
      · exact consecutive_adj G p hpath h
      · exact (consecutive_adj G p hpath h).symm
    | inr j =>
      change w i=w j at h
      change G.Adj (p i) (hubs (w j))
      rw [← h]
      exact hattach i
  | inr i =>
    cases b with
    | inl j =>
      change w i=w j at h
      change G.Adj (hubs (w i)) (p j)
      rw [h]
      exact (hattach j).symm
    | inr j =>
      exact False.elim h

theorem four_hub_list_detour (G : SimpleGraph V)
    (p : Fin 8 → V) (hubs : Fin 4 → V) (w : Fin 8 → Fin 4)
    (hp : Function.Injective p)
    (hdisj : ∀ i j, p i ≠ hubs (w j))
    (hident : ∀ i j, hubs (w i)=hubs (w j) → w i=w j)
    (hpath : ∀ i : Fin 7, G.Adj (p i.castSucc) (p i.succ))
    (hattach : ∀ i, G.Adj (p i) (hubs (w i)))
    (hne : AdjacentNE w) :
    ∃ q : List V, q.head?=some (p 0) ∧ q.getLast?=some (p 7) ∧
      8 < q.length ∧ q.Nodup ∧ q.IsChain G.Adj ∧
      ∀ x ∈ q, (∃ i, x=p i) ∨ (∃ i, x=hubs (w i)) := by
  obtain ⟨t,h0,h7,hl,hn,hc⟩ := four_hub_word_detour w hne
  refine ⟨t.map (interp p hubs w),?_,?_,by simpa using hl,?_,?_,?_⟩
  · simp [h0,interp]
  · simp [h7,interp]
  · rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply hn.imp
    intro a b hab heq
    exact hab (interp_key_reflect p hubs w hp hdisj hident a b heq)
  · exact List.isChain_map_of_isChain (interp p hubs w)
      (interp_adj G p hubs w hpath hattach) hc
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    cases a with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr i => exact Or.inr ⟨i,rfl⟩

/-- Actual Mathlib simple path, not only a Boolean graph search.
    The detour uses only the listed path vertices and their selected
    hubs, and is strictly longer than the original seven-edge segment. -/
theorem four_hub_native_detour (G : SimpleGraph V)
    (p : Fin 8 → V) (hubs : Fin 4 → V) (w : Fin 8 → Fin 4)
    (hp : Function.Injective p)
    (hdisj : ∀ i j, p i ≠ hubs (w j))
    (hident : ∀ i j, hubs (w i)=hubs (w j) → w i=w j)
    (hpath : ∀ i : Fin 7, G.Adj (p i.castSucc) (p i.succ))
    (hattach : ∀ i, G.Adj (p i) (hubs (w i)))
    (hne : AdjacentNE w) :
    ∃ Q : G.Walk (p 0) (p 7), Q.IsPath ∧ 7 < Q.length ∧
      ∀ x ∈ Q.support, (∃ i, x=p i) ∨ (∃ i, x=hubs (w i)) := by
  obtain ⟨l,h0,h7,hl,hn,hc,hm⟩ :=
    four_hub_list_detour G p hubs w hp hdisj hident hpath hattach hne
  have hne' : l≠[] := by
    intro h
    simp [h] at hl
  have hhead : l.head hne'=p 0 := by
    apply Option.some.inj
    rw [← List.head?_eq_some_head hne',h0]
  have hlast : l.getLast hne'=p 7 := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast hne',h7]
  have hQ : ∃ Q : G.Walk (l.head hne') (l.getLast hne'), Q.IsPath ∧
      7 < Q.length ∧ ∀ x ∈ Q.support,
        (∃ i, x=p i) ∨ (∃ i, x=hubs (w i)) := by
    refine ⟨SimpleGraph.Walk.ofSupport l hne' hc,?_,?_,?_⟩
    · rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_ofSupport]
      exact hn
    · rw [SimpleGraph.Walk.length_ofSupport]
      omega
    · rw [SimpleGraph.Walk.support_ofSupport]
      exact hm
  rwa [hhead,hlast] at hQ

end FCSTFour
