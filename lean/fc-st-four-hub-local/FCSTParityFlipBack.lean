import FCSTParityFlipValid

/-! The inverse of a legitimate pivot is itself a legitimate surviving
labelled move, including the empty-suffix case. -/
namespace FCSTParity
universe u v
variable {S : Type u} {T : Type v} {L : Type*}

def pairMove (e : Option T × S) : Move S T := ⟨e.1,e.2⟩

def backMove (x : S) (p : List (Option T × S)) : Option (Move S T) :=
  (revFrom x p).head?.map pairMove

variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
variable (D : S → S → Prop) (A : T → S → Prop)
variable [DecidableRel D] [∀ t w, Decidable (A t w)]

def activeMoves (x : S) (p : List (Option T × S)) : Finset (Move S T) :=
  match backMove x p with
  | none => rawMoves D A x p
  | some m => (rawMoves D A x p).erase m

theorem mem_active (x : S) (p : List (Option T × S)) (m : Move S T) :
    m ∈ activeMoves D A x p ↔
      m ∈ rawMoves D A x p ∧ backMove x p ≠ some m := by
  cases h : backMove x p <;> simp [activeMoves,h,Finset.mem_erase,ne_comm,and_comm]

theorem active_last_split (x : S) (pre : List (Option T × S)) (k : Option T) (z : S) :
    activeMoves D A x (pre ++ [(k,z)]) = survivingMoves D A x pre k z := by
  unfold activeMoves
  rw [show backMove x (pre ++ [(k,z)]) = some ⟨k,endAt x pre⟩ by
    simp [backMove,revFrom_append,revFrom,pairMove]]
  rfl

theorem endpoint_flip (x : S) (pre : List (L × S)) (b : L) (u : S)
    (tail : List (L × S)) :
    endAt x (pre ++ rotateSuffix b u tail) = u := by
  rw [endAt_append,rotate_endpoint]

theorem rev_flip (x : S) (pre : List (L × S)) (b : L) (u : S)
    (tail : List (L × S)) :
    revFrom x (pre ++ rotateSuffix b u tail) =
      tail ++ [(b,endAt x pre)] ++ revFrom x pre := by
  rw [revFrom_append]
  simp [rotateSuffix,revFrom,revFrom_involution,List.append_assoc]

theorem old_back_empty (x : S) (pre : List (Option T × S)) (a : Option T) (u : S) :
    backMove x (pre ++ [(a,u)]) = some ⟨a,endAt x pre⟩ := by
  simp [backMove,revFrom_append,revFrom,pairMove]

theorem new_back_empty (x : S) (pre : List (Option T × S)) (b : Option T) (u : S) :
    backMove x (pre ++ rotateSuffix b u []) = some ⟨b,endAt x pre⟩ := by
  simp [backMove,rev_flip,pairMove]

theorem new_back_cons (x : S) (pre : List (Option T × S)) (b : Option T) (u : S)
    (e : Option T × S) (tail : List (Option T × S)) :
    backMove x (pre ++ rotateSuffix b u (e::tail)) = some (pairMove e) := by
  simp [backMove,rev_flip]

theorem inverse_raw (x y : S) (pre : List (Option T × S))
    (a b : Option T) (u : S) (tail : List (Option T × S))
    (hD : ∀ a b, D a b → D b a)
    (hv : ValidState D A x y (pre ++ (a,u)::tail)) :
    (⟨a,endAt x pre⟩ : Move S T) ∈ rawMoves D A x (pre ++ rotateSuffix b u tail) := by
  have hs := (legs_append (attachmentLeg D A) x pre ((a,u)::tail)).mp hv.legs
  have hleg : attachmentLeg D A a (endAt x pre) u := hs.2.1
  have hu := endpoint_flip x pre b u tail
  cases a with
  | none =>
    rw [mem_raw_none,hu]
    exact hD _ _ hleg
  | some t =>
    apply (mem_raw_some D A x (pre ++ rotateSuffix b u tail) t _).mpr
    refine ⟨?_,?_⟩
    · rw [hu]
      exact hleg.2.2
    · by_cases hb : b = some t
      · subst b
        have hr : (some t,endAt x pre) ∈
            revFrom x (pre ++ rotateSuffix (some t) u tail) := by
          exact rev_mem_of_split x pre (some t) (endAt u tail) (revFrom u tail)
        have hm := (mem_earlier x (pre ++ rotateSuffix (some t) u tail) t _).mpr hr
        have hpos := Finset.card_pos.mpr ⟨_,hm⟩
        simpa only [hubFiber,if_neg (Nat.ne_of_gt hpos)] using hm
      · have hfree := old_tag_freed pre t b u tail hv.hubs hb
        have hz : (earlier x (pre ++ rotateSuffix b u tail) t).card = 0 := by
          by_contra hne
          have hn := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
          exact hfree ((earlier_nonempty_iff x (pre ++ rotateSuffix b u tail) t).mp hn)
        rw [hubFiber,if_pos hz,hu]
        exact Finset.mem_erase.mpr ⟨hleg.1,by simpa [neighbors] using hleg.2.1⟩

theorem pivot_source_ne_later (x : S) (pre : List (L × S))
    (a : L) (u : S) (e : L × S) (tail : List (L × S))
    (hn : (vertices x (pre ++ (a,u)::e::tail)).Nodup) :
    endAt x pre ≠ e.2 := by
  rw [vertices_append] at hn
  exact (List.nodup_append.mp hn).2.2 _ (endAt_mem_vertices x pre) _
    (List.mem_map.mpr ⟨e,by simp,rfl⟩)

theorem inverse_survives (x y : S) (pre : List (Option T × S))
    (a b : Option T) (u : S) (tail : List (Option T × S))
    (hD : ∀ a b, D a b → D b a)
    (hv : ValidState D A x y (pre ++ (a,u)::tail))
    (hm : (⟨b,endAt x pre⟩ : Move S T) ∈ activeMoves D A x (pre ++ (a,u)::tail)) :
    (⟨a,endAt x pre⟩ : Move S T) ∈ activeMoves D A x (pre ++ rotateSuffix b u tail) := by
  apply (mem_active D A x _ _).mpr
  refine ⟨inverse_raw D A x y pre a b u tail hD hv,?_⟩
  cases tail with
  | nil =>
    have hnot := ((mem_active D A x _ _).mp hm).2
    rw [old_back_empty] at hnot
    rw [new_back_empty]
    exact Ne.symm hnot
  | cons e tail =>
    rw [new_back_cons]
    intro he
    have hneq := pivot_source_ne_later x pre a u e tail hv.simple
    have h' := congrArg (fun m : Move S T => m.2) (Option.some.inj he)
    exact hneq h'.symm

theorem pivot_end_ne_of_tail (x : S) (pre : List (L × S))
    (a : L) (u : S) (tail : List (L × S)) (ht : tail ≠ [])
    (hn : (vertices x (pre ++ (a,u)::tail)).Nodup) :
    u ≠ endAt u tail := by
  rw [vertices_append] at hn
  have hn' := (List.nodup_append.mp hn).2.1
  change (u :: tail.map Prod.snd).Nodup at hn'
  intro he
  exact (List.nodup_cons.mp hn').1 (he.symm ▸ endAt_mem_arrivals u tail ht)

/-- Equality of the two states alone is possible only for an empty
suffix. The inverse then has a different label, because the exact
original last reverse option was removed. -/
theorem flip_nonfixed (x y : S) (pre : List (Option T × S))
    (a b : Option T) (u : S) (tail : List (Option T × S))
    (hv : ValidState D A x y (pre ++ (a,u)::tail))
    (hm : (⟨b,endAt x pre⟩ : Move S T) ∈ activeMoves D A x (pre ++ (a,u)::tail)) :
    (pre ++ rotateSuffix b u tail,(⟨a,endAt x pre⟩ : Move S T)) ≠
      (pre ++ (a,u)::tail,(⟨b,endAt x pre⟩ : Move S T)) := by
  intro he
  by_cases ht : tail = []
  · subst tail
    have hnot := ((mem_active D A x _ _).mp hm).2
    rw [old_back_empty] at hnot
    exact hnot (congrArg some (Prod.mk.inj he).2)
  · have hp := congrArg (endAt x) (Prod.mk.inj he).1
    rw [endpoint_flip,endAt_append] at hp
    exact pivot_end_ne_of_tail x pre a u tail ht hv.simple hp

end FCSTParity
