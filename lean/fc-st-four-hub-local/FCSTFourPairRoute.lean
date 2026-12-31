/- STATIC. Actual path insertion and two-hub reverse-middle
   replacement, using the separate generic splice theorem. -/
import FCSTFourSplice
namespace FCSTFour
variable {V : Type*}

/-- Turn a compatible replacement into an actual longer walk/path. -/
theorem longer_from_splice (G : SimpleGraph V) {x y : V}
    (P : G.Walk x y) (hP : P.IsPath) (a b c q : List V)
    (hdecomp : P.support=(a++b)++c)
    (hqn : q.Nodup) (hqc : q.IsChain G.Adj)
    (hh : q.head?=b.head?) (ht : q.getLast?=b.getLast?)
    (hl : b.length<q.length) (havoid : ∀ z∈q, z∉a ∧ z∉c) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length<Q.length := by
  have hn := hP.support_nodup
  have hc := P.isChain_adj_support
  rw [hdecomp] at hn hc
  obtain ⟨hn',hc',hh',ht',hl'⟩ :=
    splice_chain G.Adj a b c q hn hc hqn hqc hh ht hl havoid
  have hne : ((a++q)++c)≠[] := by
    intro h
    simp [h] at hl'
  have hhead : ((a++q)++c).head hne=x := by
    apply Option.some.inj
    rw [← List.head?_eq_some_head hne,hh',← hdecomp,
      List.head?_eq_some_head (by simp),P.head_support]
  have htail : ((a++q)++c).getLast hne=y := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast hne,ht',← hdecomp,
      List.getLast?_eq_some_getLast (by simp),P.getLast_support]
  have hlen : P.length+1<((a++q)++c).length := by
    rw [← P.length_support,hdecomp]
    exact hl'
  have hQ : ∃ Q : G.Walk (((a++q)++c).head hne) (((a++q)++c).getLast hne),
      Q.IsPath ∧ P.length<Q.length := by
    refine ⟨SimpleGraph.Walk.ofSupport ((a++q)++c) hne hc',?_,?_⟩
    · rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_ofSupport]; exact hn'
    · rw [SimpleGraph.Walk.length_ofSupport]; omega
  rwa [hhead,htail] at hQ

/-- Any vertex outside the whole old path avoids both retained sides. -/
theorem outside_sides {a b c : List V} {z : V} (h : z∉(a++b)++c) :
    z∉a ∧ z∉c := by
  constructor
  · exact fun hz => h (List.mem_append_left _ (List.mem_append_left _ hz))
  · exact fun hz => h (List.mem_append_right _ hz)

/-- Any old middle vertex avoids both retained sides, by actual path
    simplicity. -/
theorem old_middle_avoids {a b c : List V} (hn : ((a++b)++c).Nodup)
    {z : V} (hz : z∈b) : z∉a ∧ z∉c := by
  obtain ⟨hab,_,houter⟩ := List.nodup_append.mp hn
  obtain ⟨_,_,hinner⟩ := List.nodup_append.mp hab
  exact ⟨fun ha => hinner _ ha _ hz rfl,
    fun hc => houter _ (List.mem_append_right _ hz) _ hc rfl⟩

def pairMiddle (u v A B : V) (m : List V) : List V :=
  u :: A :: (m.reverse ++ [B,v])

theorem pairMiddle_perm (u v A B : V) (m : List V) :
    (pairMiddle u v A B m).Perm (A::B::u::(m++[v])) := by
  have h₁ : (m.reverse ++ [B,v]).Perm (B::(m++[v])) :=
    ((List.reverse_perm m).append_right [B,v]).trans List.perm_middle
  have h₂ : (u::A::B::(m++[v])).Perm (A::u::B::(m++[v])) := by
    change ([u] ++ A::B::(m++[v])).Perm _
    exact List.perm_middle
  have h₃ : (A::u::B::(m++[v])).Perm (A::B::u::(m++[v])) := by
    apply List.Perm.cons
    change ([u] ++ B::(m++[v])).Perm _
    exact List.perm_middle
  exact ((h₁.cons A).cons u).trans (h₂.trans h₃)

theorem pairMiddle_chain (G : SimpleGraph V) (u v A B : V) (m : List V)
    (hm : m≠[]) (hc : m.IsChain G.Adj)
    (h₁ : G.Adj u A) (h₂ : G.Adj A (m.getLast hm))
    (h₃ : G.Adj (m.head hm) B) (h₄ : G.Adj B v) :
    (pairMiddle u v A B m).IsChain G.Adj := by
  have hr : m.reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (hc.imp (fun _ _ h => h.symm))
  have hrb : (m.reverse ++ [B,v]).IsChain G.Adj := by
    apply hr.append (List.isChain_pair.mpr h₄)
    intro z hz t ht
    rw [List.getLast?_reverse,List.head?_eq_some_head hm] at hz
    have hz' := Option.mem_some_iff.mp hz
    have ht' : B=t := by simpa using ht
    subst z
    subst t
    exact h₃
  have hhead : (m.reverse++[B,v]).head?=some (m.getLast hm) := by
    simp [List.head?_append,List.head?_reverse,List.getLast?_eq_some_getLast hm]
  have hArb : (A::(m.reverse++[B,v])).IsChain G.Adj := by
    apply hrb.cons
    intro z hz
    rw [hhead] at hz
    have he := Option.mem_some_iff.mp hz
    subst z
    exact h₂
  unfold pairMiddle
  apply hArb.cons
  intro z hz
  have he : A=z := by simpa using hz
  subst z
  exact h₁

theorem two_hub_reverse_detour (G : SimpleGraph V) {x y : V}
    (P : G.Walk x y) (hP : P.IsPath) (a m c : List V) (u v A B : V)
    (hm : m≠[]) (hdecomp : P.support=(a++(u::(m++[v])))++c)
    (hA : A∉P.support) (hB : B∉P.support) (hAB : A≠B)
    (h₁ : G.Adj u A) (h₂ : G.Adj A (m.getLast hm))
    (h₃ : G.Adj (m.head hm) B) (h₄ : G.Adj B v) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length<Q.length := by
  let b := u::(m++[v])
  let q := pairMiddle u v A B m
  have hn := hP.support_nodup
  have hc := P.isChain_adj_support
  change P.support=(a++b)++c at hdecomp
  rw [hdecomp] at hn hc hA hB
  have hb : b.Nodup := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1
  have hAb : A∉b := fun h => hA (List.mem_append_left _ (List.mem_append_right _ h))
  have hBb : B∉b := fun h => hB (List.mem_append_left _ (List.mem_append_right _ h))
  have hbase : (A::B::b).Nodup := by simp [hAB,hAb,hBb,hb]
  have hperm : q.Perm (A::B::b) := pairMiddle_perm u v A B m
  have hqn : q.Nodup := hperm.symm.nodup hbase
  have hcB : b.IsChain G.Adj := hc.left_of_append.right_of_append
  have hcm : m.IsChain G.Adj := by
    change (u::(m++[v])).IsChain G.Adj at hcB
    exact hcB.tail.left_of_append
  have hqc : q.IsChain G.Adj := pairMiddle_chain G u v A B m hm hcm h₁ h₂ h₃ h₄
  apply longer_from_splice G P hP a b c q hdecomp hqn hqc
  · rfl
  · have hqr : m.reverse ++ [B,v]≠[] := by simp
    have hbr : m ++ [v]≠[] := by simp
    change (u::A::(m.reverse++[B,v])).getLast?=(u::(m++[v])).getLast?
    rw [List.getLast?_cons_cons,List.getLast?_cons_of_ne_nil hqr,
      List.getLast?_cons_of_ne_nil hbr,List.getLast?_append,List.getLast?_append] <;> rfl
  · simp [q,pairMiddle,b]
  · intro z hz
    have he := hperm.mem_iff.mp hz
    rcases List.mem_cons.mp he with rfl|he
    · exact outside_sides hA
    rcases List.mem_cons.mp he with rfl|he
    · exact outside_sides hB
    · exact old_middle_avoids hn he

/-- Same selected hub at two consecutive vertices: insert it. -/
theorem one_hub_insert (G : SimpleGraph V) {x y : V}
    (P : G.Walk x y) (hP : P.IsPath) (a c : List V) (u v A : V)
    (hdecomp : P.support=(a++[u,v])++c) (hA : A∉P.support)
    (h₁ : G.Adj u A) (h₂ : G.Adj A v) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length<Q.length := by
  have hn := hP.support_nodup
  rw [hdecomp] at hn hA
  have huv : u≠v := by
    have h := (List.nodup_append.mp (List.nodup_append.mp hn).1).2.1
    simpa using h
  have hAu : A≠u := by
    intro e
    exact hA (List.mem_append_left _ (List.mem_append_right _ (by simp [e])))
  have hAv : A≠v := by
    intro e
    exact hA (List.mem_append_left _ (List.mem_append_right _ (by simp [e])))
  have hqn : ([u,A,v] : List V).Nodup := by simp [hAu.symm,hAv,huv]
  have hqc : ([u,A,v] : List V).IsChain G.Adj :=
    .cons_cons h₁ (List.isChain_pair.mpr h₂)
  apply longer_from_splice G P hP a [u,v] c [u,A,v] hdecomp hqn hqc
  · rfl
  · rfl
  · change 2 < 3
    decide
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact old_middle_avoids hn (by simp)
    rcases List.mem_cons.mp hz with rfl|hz
    · exact outside_sides hA
    have he : z=v := by simpa using hz
    subst z
    exact old_middle_avoids hn (by simp)

#print axioms longer_from_splice
#print axioms pairMiddle_perm
#print axioms pairMiddle_chain
#print axioms two_hub_reverse_detour
#print axioms one_hub_insert

end FCSTFour
