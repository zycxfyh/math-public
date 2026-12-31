/- STATIC optional next scope. It imports the frozen local proof rather
   than rebuilding its finite certificate. Generic support splicing and
   a same-endpoint improvement of an arbitrary path with a supplied
   eight-position window. Not part of the original six-module batch. -/
import FCSTFourGraph

namespace FCSTFour
variable {V : Type*}

/-- A replacement list can be longer, and need not retain all old middle
    vertices. Both ends agree; it must avoid the prefix and suffix. -/
theorem splice_chain (R : V → V → Prop) (a b c q : List V)
    (hn : ((a ++ b) ++ c).Nodup)
    (hc : ((a ++ b) ++ c).IsChain R)
    (hqn : q.Nodup) (hqc : q.IsChain R)
    (hh : q.head?=b.head?) (ht : q.getLast?=b.getLast?)
    (hl : b.length < q.length)
    (havoid : ∀ x ∈ q, x∉a ∧ x∉c) :
    ((a ++ q) ++ c).Nodup ∧ ((a ++ q) ++ c).IsChain R ∧
      ((a ++ q) ++ c).head?=((a ++ b) ++ c).head? ∧
      ((a ++ q) ++ c).getLast?=((a ++ b) ++ c).getLast? ∧
      ((a ++ b) ++ c).length < ((a ++ q) ++ c).length := by
  obtain ⟨habn,hcn,hcross⟩ := List.nodup_append.mp hn
  obtain ⟨han,_,_⟩ := List.nodup_append.mp habn
  have hn' : ((a ++ q) ++ c).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨han,hqn,?_⟩,hcn,?_⟩
    · intro x hx y hy heq
      subst x
      exact (havoid y hy).1 hx
    · intro x hx y hy heq
      rcases List.mem_append.mp hx with hxa|hxq
      · exact hcross x (List.mem_append_left _ hxa) y hy heq
      · subst y
        exact (havoid x hxq).2 hy
  obtain ⟨habc,hcc,hbcross⟩ := List.isChain_append.mp hc
  obtain ⟨hac,_,hacross⟩ := List.isChain_append.mp habc
  have hqc' : (a ++ q).IsChain R := by
    apply List.isChain_append.mpr
    exact ⟨hac,hqc,by
      intro x hx y hy
      rw [hh] at hy
      exact hacross x hx y hy⟩
  have hc' : ((a ++ q) ++ c).IsChain R := by
    apply List.isChain_append.mpr
    refine ⟨hqc',hcc,?_⟩
    intro x hx y hy
    have he : (a ++ q).getLast?=(a ++ b).getLast? := by
      simp only [List.getLast?_append,ht]
    rw [he] at hx
    exact hbcross x hx y hy
  refine ⟨hn',hc',?_,?_,?_⟩
  · simp only [List.head?_append,hh]
  · simp only [List.getLast?_append,ht]
  · simp only [List.length_append]
    omega

/-- Actual strict improvement of P by a supplied consecutive window.
    Selected hubs avoid ALL of P, not merely the eight-window vertices. -/
theorem arbitrary_path_window_detour (G : SimpleGraph V)
    {x y : V} (P : G.Walk x y) (hP : P.IsPath)
    (a c : List V) (p : Fin 8 → V) (hubs : Fin 4 → V) (w : Fin 8 → Fin 4)
    (hdecomp : P.support=(a ++ List.ofFn p) ++ c)
    (hp : Function.Injective p)
    (hdisj : ∀ i, hubs (w i) ∉ P.support)
    (hident : ∀ i j, hubs (w i)=hubs (w j) → w i=w j)
    (hpath : ∀ i : Fin 7, G.Adj (p i.castSucc) (p i.succ))
    (hattach : ∀ i, G.Adj (p i) (hubs (w i)))
    (hne : AdjacentNE w) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length := by
  have hn := hP.support_nodup
  have hc := P.isChain_adj_support
  rw [hdecomp] at hn hc
  have hmemMid (i : Fin 8) : p i ∈ List.ofFn p :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  have hmemOld (i : Fin 8) : p i ∈ P.support := by
    rw [hdecomp]
    exact List.mem_append_left _ (List.mem_append_right _ (hmemMid i))
  have hdisj' : ∀ i j, p i≠hubs (w j) := by
    intro i j he
    exact hdisj j (he ▸ hmemOld i)
  obtain ⟨q,qh,qt,ql,qn,qc,qmem⟩ :=
    four_hub_list_detour G p hubs w hp hdisj' hident hpath hattach hne
  have hbne : List.ofFn p ≠ [] := by simp
  have qhead : q.head?=(List.ofFn p).head? := by
    rw [qh,List.head?_eq_some_head hbne,List.head_ofFn] <;> rfl
  have qlast : q.getLast?=(List.ofFn p).getLast? := by
    rw [qt,List.getLast?_eq_some_getLast hbne,List.getLast_ofFn] <;> rfl
  have qlong : (List.ofFn p).length < q.length := by simpa using ql
  have qavoid : ∀ z ∈ q, z∉a ∧ z∉c := by
    intro z hz
    obtain ⟨hab,_,houter⟩ := List.nodup_append.mp hn
    obtain ⟨_,_,hinner⟩ := List.nodup_append.mp hab
    rcases qmem z hz with ⟨i,he⟩|⟨i,he⟩
    · subst z
      exact ⟨fun ha => hinner _ ha _ (hmemMid i) rfl,
        fun hco => houter _ (List.mem_append_right _ (hmemMid i)) _ hco rfl⟩
    · subst z
      constructor
      · intro ha
        apply hdisj i
        rw [hdecomp]
        exact List.mem_append_left _ (List.mem_append_left _ ha)
      · intro hco
        apply hdisj i
        rw [hdecomp]
        exact List.mem_append_right _ hco
  obtain ⟨hn',hc',hh',ht',hl'⟩ :=
    splice_chain G.Adj a (List.ofFn p) c q hn hc qn qc qhead qlast qlong qavoid
  let L := (a ++ q) ++ c
  have hL : L ≠ [] := by
    intro he
    change ((a ++ q) ++ c)=[] at he
    simp [he] at hl'
  have hhead : L.head hL=x := by
    apply Option.some.inj
    rw [← List.head?_eq_some_head hL]
    change ((a ++ q) ++ c).head?=some x
    rw [hh',← hdecomp,List.head?_eq_some_head (by simp),P.head_support]
  have htail : L.getLast hL=y := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast hL]
    change ((a ++ q) ++ c).getLast?=some y
    rw [ht',← hdecomp,List.getLast?_eq_some_getLast (by simp),P.getLast_support]
  have hLen : P.length + 1 < L.length := by
    change ((a ++ q) ++ c).length > P.length+1
    rw [← P.length_support,hdecomp]
    exact hl'
  have hQ : ∃ Q : G.Walk (L.head hL) (L.getLast hL), Q.IsPath ∧ P.length<Q.length := by
    refine ⟨SimpleGraph.Walk.ofSupport L hL hc',?_,?_⟩
    · rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_ofSupport]
      exact hn'
    · rw [SimpleGraph.Walk.length_ofSupport]
      omega
  rwa [hhead,htail] at hQ

/-- A long local replacement that repeats an outside prefix vertex
    cannot be assumed globally simple. -/
theorem outside_alias_positive :
    ¬ ((([0] : List Nat) ++ [1,0,2]) ++ [3]).Nodup := by decide +kernel

#print axioms splice_chain
#print axioms arbitrary_path_window_detour
#print axioms outside_alias_positive

end FCSTFour
