import ConnectedSixNative

namespace ConnectedSix
universe u
variable {A B E : Type u} (L : A × Fin 3 ≃ E) (R : B × Fin 3 ≃ E)
variable (h : Aligned L R)

theorem local_left_transport (b c : Bool) (hb : b=c)
    (q : Fin (lw c)=Fin (lw b)) (i : Fin (lw c)) :
    localMap b (.inl (cast q i)) = localMap c (.inl i) := by subst c; rfl

theorem local_right_transport (b c : Bool) (hb : b=c)
    (q : Fin (rw c)=Fin (rw b)) (i : Fin (rw c)) :
    localMap b (.inr (.inl (cast q i))) = localMap c (.inr (.inl i)) := by subst c; rfl

theorem group_left (a : A) (i : Fin 6) :
  grouping L R h (.inl a,i) =
    ![(L (a,1),20),(L (a,2),20),(L (a,0),20),(L (a,0),0),(L (a,0),1),(L (a,0),2)] i := by
  fin_cases i <;> simp [grouping,leftPorts,leftIndex,leftIndexMap,localEquiv,
    Equiv.sigmaAssocProd, Equiv.sigmaCongrLeft, Equiv.sigmaCongrLeft', Equiv.sigmaAssoc, Equiv.sigmaCongrRight, Equiv.sigmaEquivProd, Equiv.prodAssoc, Equiv.ofBijective, Sigma.map]
  all_goals refine (local_left_transport _ _ (mark_L L a _) _ _).trans ?_; rfl

theorem group_right_true (b : B) (i : Fin 6) :
  grouping L R h (.inr (.inl (b,true)),i) =
    (R (b,0), ![9,21,19,13,14,15] i) := by
  fin_cases i <;> simp [grouping,rightPorts,rightIndex,rightIndexMap,localEquiv,
    Equiv.sigmaAssocProd, Equiv.sigmaCongrLeft, Equiv.sigmaCongrLeft', Equiv.sigmaAssoc, Equiv.sigmaCongrRight, Equiv.sigmaEquivProd, Equiv.prodAssoc, Equiv.ofBijective, Sigma.map]
  all_goals refine (local_right_transport _ _ (mark_R L R h b _) _ _).trans ?_; rfl

theorem group_right_false (b : B) (i : Fin 6) :
  grouping L R h (.inr (.inl (b,false)),i) =
    ![(R (b,1),9),(R (b,1),19),(R (b,1),21),
      (R (b,2),21),(R (b,2),19),(R (b,2),9)] i := by
  fin_cases i <;> simp [grouping,rightPorts,rightIndex,rightIndexMap,localEquiv,
    Equiv.sigmaAssocProd, Equiv.sigmaCongrLeft, Equiv.sigmaCongrLeft', Equiv.sigmaAssoc, Equiv.sigmaCongrRight, Equiv.sigmaEquivProd, Equiv.prodAssoc, Equiv.ofBijective, Sigma.map]
  all_goals refine (local_right_transport _ _ (mark_R L R h b _) _ _).trans ?_; rfl

theorem group_inside (e : E) (j : Fin (iw (mark L e))) (k : Fin 6) :
  grouping L R h (.inr (.inr ⟨e,j⟩),k) =
    (e,localMap (mark L e) (.inr (.inr (j,k)))) := by
  rfl

theorem group_chain (p : Parts L (B:=B)) (k : Fin 5) :
    Shares (edge L R (grouping L R h (p,k.castSucc)))
      (edge L R (grouping L R h (p,k.succ))) := by
  rcases p with a|⟨⟨b,m⟩|⟨e,j⟩⟩
  · rw [group_left L R h,group_left L R h]
    fin_cases k
    · exact left_attach_touch L R a 1 2
    · exact left_attach_touch L R a 2 0
    · exact touch_shares L R _ _ _ (by decide)
    · exact touch_shares L R _ _ _ (by decide)
    · exact touch_shares L R _ _ _ (by decide)
  · cases m
    · rw [group_right_false L R h,group_right_false L R h]
      fin_cases k
      · exact touch_shares L R _ _ _ (by decide)
      · exact touch_shares L R _ _ _ (by decide)
      · exact right_attach_touch L R b 1 2
      · exact touch_shares L R _ _ _ (by decide)
      · exact touch_shares L R _ _ _ (by decide)
    · rw [group_right_true L R h,group_right_true L R h]
      exact touch_shares L R _ _ _ (marked_right_chain k)
  · rw [group_inside L R h,group_inside L R h]
    exact touch_shares L R _ _ _ (inside_chain (mark L e) j k)

/-- A stronger-than-connected partition: the native edges of each six-edge piece
admit an ordering with consecutive edges sharing a vertex. -/
def HasSixEdgeChainPartition {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ P : Type u, ∃ f : P × Fin 6 ≃ G.edgeSet,
    ∀ (p : P) (k : Fin 5), ∃ v : V,
      v ∈ (f (p,k.castSucc)).val ∧ v ∈ (f (p,k.succ)).val

theorem aligned_inflated_partition (h : Aligned L R) : HasSixEdgeChainPartition (inflated L R) := by
  refine ⟨Parts L (B:=B),(grouping L R h).trans (nativeEdgeEquiv L R),?_⟩
  intro p k
  exact group_chain L R h p k

-- #print axioms group_chain
-- #print axioms aligned_inflated_partition
end ConnectedSix
