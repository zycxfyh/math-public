/- STATIC. Explicit index-to-native-list decomposition and actual
   detours of any simple path. No enumeration. -/
import FCSTFourPairRoute
import Init.Data.List.Nat.TakeDrop

namespace FCSTFour
variable {V : Type*} {G : SimpleGraph V} {x y : V}

def vertexAt (P : G.Walk x y) (i : Fin (P.length+1)) : V :=
  P.support[i.val]'(by simpa using i.isLt)

theorem vertexAt_some (P : G.Walk x y) (i : Fin (P.length+1)) :
    P.support[i.val]?=some (vertexAt P i) := by
  unfold vertexAt
  exact List.getElem?_eq_getElem _

theorem vertexAt_mem (P : G.Walk x y) (i : Fin (P.length+1)) :
    vertexAt P i ∈ P.support := by
  unfold vertexAt
  exact List.getElem_mem _

theorem vertexAt_injective (P : G.Walk x y) (hP : P.IsPath) :
    Function.Injective (vertexAt P) := by
  intro i j hij
  apply Fin.ext
  exact (List.nodup_iff_eq_of_getElem_eq.mp hP.support_nodup)
    i.val j.val (by simpa using i.isLt) (by simpa using j.isLt) hij

theorem adjacent_decomp (P : G.Walk x y) (i : Fin P.length) :
    P.support=(P.support.take i.val ++
      [vertexAt P i.castSucc,vertexAt P i.succ]) ++ P.support.drop (i.val+2) := by
  have hi := i.isLt
  have h₁ : i.val<P.support.length := by simp
  have h₂ : i.val+1<P.support.length := by simp
  have he₁ : P.support.drop i.val =
      vertexAt P i.castSucc :: P.support.drop (i.val+1) :=
    List.drop_eq_getElem_cons h₁
  have he₂ : P.support.drop (i.val+1) =
      vertexAt P i.succ :: P.support.drop (i.val+2) := List.drop_eq_getElem_cons h₂
  calc
    P.support = P.support.take i.val ++ P.support.drop i.val :=
      (List.take_append_drop _ _).symm
    _ = _ := by rw [he₁,he₂]; simp [List.append_assoc]

theorem vertexAt_adj (P : G.Walk x y) (i : Fin P.length) :
    G.Adj (vertexAt P i.castSucc) (vertexAt P i.succ) := by
  have hc := P.isChain_adj_support
  rw [adjacent_decomp P i] at hc
  exact List.isChain_pair.mp hc.left_of_append.right_of_append

theorem indexed_one_hub (P : G.Walk x y) (hP : P.IsPath) (i : Fin P.length)
    (A : V) (hA : A∉P.support) (h₁ : G.Adj (vertexAt P i.castSucc) A)
    (h₂ : G.Adj (vertexAt P i.succ) A) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length<Q.length :=
  one_hub_insert G P hP (P.support.take i.val) (P.support.drop (i.val+2))
    (vertexAt P i.castSucc) (vertexAt P i.succ) A
    (adjacent_decomp P i) hA h₁ h₂.symm

/-- Actual index form of the repeated ordered attachment-pair rule.
    The middle list has all original vertices i+1 through j. -/
theorem indexed_two_hubs (P : G.Walk x y) (hP : P.IsPath)
    (i j : Fin P.length) (hij : i.val<j.val)
    (A B : V) (hA : A∉P.support) (hB : B∉P.support) (hAB : A≠B)
    (hiA : G.Adj (vertexAt P i.castSucc) A)
    (hiB : G.Adj (vertexAt P i.succ) B)
    (hjA : G.Adj (vertexAt P j.castSucc) A)
    (hjB : G.Adj (vertexAt P j.succ) B) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length<Q.length := by
  let l := P.support
  let a := l.take i.val
  let m := (l.drop (i.val+1)).take (j.val-i.val)
  let c := l.drop (j.val+2)
  have hlen : l.length=P.length+1 := P.length_support
  have hi := i.isLt
  have hj := j.isLt
  have h₁ : i.val<l.length := by omega
  have h₂ : j.val+1<l.length := by omega
  have hmLen : m.length=j.val-i.val := by
    change (List.take (j.val-i.val) (l.drop (i.val+1))).length=_
    rw [List.length_take,List.length_drop]
    exact Nat.min_eq_left (by omega)
  have hm : m≠[] := by
    intro h
    simp [h] at hmLen
    omega
  have hd₁ : l.drop i.val=vertexAt P i.castSucc :: l.drop (i.val+1) :=
    List.drop_eq_getElem_cons h₁
  have hd₂ : l.drop (j.val+1)=vertexAt P j.succ :: c :=
    List.drop_eq_getElem_cons h₂
  have hmid : m ++ l.drop (j.val+1)=l.drop (i.val+1) := by
    have h := List.take_append_drop (j.val-i.val) (l.drop (i.val+1))
    rw [List.drop_drop,show i.val+1+(j.val-i.val)=j.val+1 by omega] at h
    exact h
  have hdecomp : P.support=(a++(vertexAt P i.castSucc::(m++[vertexAt P j.succ])))++c := by
    change l=(l.take i.val++(vertexAt P i.castSucc::(m++[vertexAt P j.succ])))++c
    calc
      l=l.take i.val++l.drop i.val := (List.take_append_drop _ _).symm
      _=_ := by rw [hd₁,← hmid,hd₂]; simp [List.append_assoc]
  have hhead : m.head hm=vertexAt P i.succ := by
    apply Option.some.inj
    rw [← List.head?_eq_some_head hm,List.head?_eq_getElem?]
    change ((l.drop (i.val+1)).take (j.val-i.val))[0]?=some (vertexAt P i.succ)
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_zero]
    exact vertexAt_some P i.succ
  have hlast : m.getLast hm=vertexAt P j.castSucc := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast hm,List.getLast?_eq_getElem?,hmLen]
    change ((l.drop (i.val+1)).take (j.val-i.val))[j.val-i.val-1]?=some (vertexAt P j.castSucc)
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,
      show i.val+1+(j.val-i.val-1)=j.val by omega]
    exact vertexAt_some P j.castSucc
  apply two_hub_reverse_detour G P hP a m c
    (vertexAt P i.castSucc) (vertexAt P j.succ) A B hm hdecomp hA hB hAB hiA
  · rw [hlast]; exact hjA.symm
  · rw [hhead]; exact hiB
  · exact hjB.symm

#print axioms vertexAt_injective
#print axioms adjacent_decomp
#print axioms vertexAt_adj
#print axioms indexed_one_hub
#print axioms indexed_two_hubs

end FCSTFour
