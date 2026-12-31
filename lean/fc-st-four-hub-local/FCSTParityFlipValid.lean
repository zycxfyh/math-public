import FCSTParityPivot

/-! A nonclosing legitimate pivot preserves the entire labelled state,
including protected first step and distinct hubs. -/
namespace FCSTParity
universe u v
variable {S : Type u} {T : Type v} {L : Type*}

def tagList : Option T → List T
  | none => []
  | some t => [t]

theorem used_append (p q : List (Option T × S)) :
    usedHubs (p ++ q) = usedHubs p ++ usedHubs q := by simp [usedHubs]

theorem used_cons (k : Option T) (v : S) (p : List (Option T × S)) :
    usedHubs ((k,v)::p) = tagList k ++ usedHubs p := by
  cases k <;> simp [usedHubs,tagList]

theorem used_pivot (pre : List (Option T × S)) (a : Option T) (u : S)
    (tail : List (Option T × S)) :
    usedHubs (pre ++ (a,u)::tail) = usedHubs pre ++ tagList a ++ usedHubs tail := by
  rw [used_append, used_cons, List.append_assoc]

theorem used_flip (pre : List (Option T × S)) (b : Option T) (u : S)
    (tail : List (Option T × S)) :
    usedHubs (pre ++ rotateSuffix b u tail) =
      usedHubs pre ++ tagList b ++ (usedHubs tail).reverse := by
  rw [used_append,rotateSuffix,used_cons,used_revFrom,List.append_assoc]

theorem used_drop_nodup (pre : List (Option T × S)) (a : Option T) (u : S)
    (tail : List (Option T × S)) (hn : (usedHubs (pre ++ (a,u)::tail)).Nodup) :
    (usedHubs pre ++ usedHubs tail).Nodup := by
  rw [used_pivot,List.append_assoc] at hn
  have hperm := List.perm_append_comm_assoc (usedHubs pre) (tagList a) (usedHubs tail)
  exact (List.nodup_append.mp (hperm.nodup_iff.mp hn)).2.1

theorem fresh_pivot_label (pre : List (Option T × S)) (a b : Option T)
    (u : S) (tail : List (Option T × S))
    (hn : (usedHubs (pre ++ (a,u)::tail)).Nodup)
    (ha : ∀ t, b = some t → b = a ∨ t ∉ usedHubs (pre ++ (a,u)::tail)) :
    (usedHubs (pre ++ rotateSuffix b u tail)).Nodup := by
  by_cases h : b = a
  · subst b
    rw [used_flip]
    have hp := (List.reverse_perm (usedHubs tail)).append_left
      (usedHubs pre ++ tagList a)
    apply hp.nodup_iff.mpr
    rwa [← used_pivot]
  · have hd := used_drop_nodup pre a u tail hn
    have hp := (List.reverse_perm (usedHubs tail)).append_left (usedHubs pre)
    have hr := hp.nodup_iff.mpr hd
    cases b with
    | none => simpa [used_flip,tagList] using hr
    | some t =>
      have ht := (ha t rfl).resolve_left h
      have htpre : t ∉ usedHubs pre := by
        intro hm
        apply ht
        rw [used_pivot]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm)))
      have httail : t ∉ usedHubs tail := by
        intro hm
        apply ht
        rw [used_pivot]
        exact List.mem_append.mpr (Or.inr hm)
      have hnot : t ∉ usedHubs pre ++ (usedHubs tail).reverse := by
        simp [htpre,httail]
      have hnd := List.nodup_cons.mpr ⟨hnot,hr⟩
      have hperm : List.Perm (usedHubs pre ++ t :: (usedHubs tail).reverse)
          (t :: (usedHubs pre ++ (usedHubs tail).reverse)) := List.perm_middle
      rw [used_flip]
      simpa [tagList,List.append_assoc] using hperm.nodup_iff.mpr hnd

/-- If the replaced label was a hub and the new label is different,
that hub is freed: it cannot occur anywhere in the new list. -/
theorem old_tag_freed (pre : List (Option T × S)) (t : T) (b : Option T)
    (u : S) (tail : List (Option T × S))
    (hn : (usedHubs (pre ++ (some t,u)::tail)).Nodup) (hb : b ≠ some t) :
    t ∉ usedHubs (pre ++ rotateSuffix b u tail) := by
  rw [used_pivot,tagList,List.append_assoc] at hn
  have hperm : List.Perm (usedHubs pre ++ t :: usedHubs tail)
      (t :: (usedHubs pre ++ usedHubs tail)) := List.perm_middle
  have hm := (List.nodup_cons.mp (hperm.nodup_iff.mp hn)).1
  have hp : t ∉ usedHubs pre := fun h => hm (List.mem_append.mpr (Or.inl h))
  have ht : t ∉ usedHubs tail := fun h => hm (List.mem_append.mpr (Or.inr h))
  have hb' : t ∉ tagList b := by
    cases b with
    | none => simp [tagList]
    | some j =>
      intro h
      have he : t = j := by simpa [tagList] using h
      exact hb (congrArg some he.symm)
  rw [used_flip]
  simp [hp,ht,hb']

theorem vertices_flip_perm (x : S) (pre : List (L × S))
    (a b : L) (u : S) (tail : List (L × S)) :
    List.Perm (vertices x (pre ++ rotateSuffix b u tail))
      (vertices x (pre ++ (a,u)::tail)) := by
  rw [vertices_append,vertices_append,rotate_vertices]
  exact (List.reverse_perm (u :: tail.map Prod.snd)).append_left (vertices x pre)

variable (D : S → S → Prop) (A : T → S → Prop)

structure ValidState (x y : S) (p : List (Option T × S)) : Prop where
  simple : (vertices x p).Nodup
  covers : ∀ v : S, v ∈ vertices x p
  firstStep : p.head? = some (none,y)
  legs : Legs (attachmentLeg D A) x p
  hubs : (usedHubs p).Nodup

theorem attachment_symm (hD : ∀ a b, D a b → D b a) :
    ∀ k a b, attachmentLeg D A k a b ↔ attachmentLeg D A k b a := by
  intro k a b
  cases k with
  | none => exact ⟨hD a b,hD b a⟩
  | some t => exact ⟨fun h => ⟨Ne.symm h.1,h.2.2,h.2.1⟩,
                     fun h => ⟨Ne.symm h.1,h.2.2,h.2.1⟩⟩

variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
variable [DecidableRel D] [∀ t w, Decidable (A t w)]

theorem raw_label_allowed (x : S) (pre : List (Option T × S))
    (a b : Option T) (u : S) (tail : List (Option T × S))
    (hn : (vertices x (pre ++ (a,u)::tail)).Nodup)
    (hm : (⟨b,endAt x pre⟩ : Move S T) ∈ rawMoves D A x (pre ++ (a,u)::tail)) :
    ∀ t, b = some t → b = a ∨ t ∉ usedHubs (pre ++ (a,u)::tail) := by
  intro t h
  subst b
  by_cases hu : t ∈ usedHubs (pre ++ (a,u)::tail)
  · left
    have hne := (earlier_nonempty_iff x (pre ++ (a,u)::tail) t).mpr hu
    have hp := Finset.card_pos.mpr hne
    have hw := ((mem_raw_some D A x (pre ++ (a,u)::tail) t _).mp hm).2
    simp only [hubFiber,if_neg (Nat.ne_of_gt hp)] at hw
    have hr := (mem_earlier x (pre ++ (a,u)::tail) t _).mp hw
    exact old_source_tag_unique x (pre ++ (a,u)::tail) hn (some t) a
      (endAt x pre) hr (rev_mem_of_split x pre a u tail)
  · exact Or.inr hu

theorem flip_state_valid (x y : S) (pre : List (Option T × S))
    (a b : Option T) (u : S) (tail : List (Option T × S))
    (hD : ∀ a b, D a b → D b a)
    (hpre : pre ≠ []) (hv : ValidState D A x y (pre ++ (a,u)::tail))
    (hm : (⟨b,endAt x pre⟩ : Move S T) ∈ rawMoves D A x (pre ++ (a,u)::tail)) :
    ValidState D A x y (pre ++ rotateSuffix b u tail) := by
  have hp := vertices_flip_perm x pre a b u tail
  have hL := (legs_append (attachmentLeg D A) x pre ((a,u)::tail)).mp hv.legs
  have hleg := raw_move_actual_leg D A x (pre ++ (a,u)::tail) hv.simple hv.legs b _ hm
  rw [endAt_append] at hleg
  change attachmentLeg D A b (endAt u tail) (endAt x pre) at hleg
  refine ⟨hp.nodup_iff.mpr hv.simple, fun v => hp.mem_iff.mpr (hv.covers v), ?_, ?_, ?_⟩
  · cases pre with
    | nil => contradiction
    | cons e pre => exact hv.firstStep
  · apply (legs_append (attachmentLeg D A) x pre (rotateSuffix b u tail)).mpr
    exact ⟨hL.1,(rotate_legs (attachmentLeg D A) (attachment_symm D A hD)
      (endAt x pre) u b tail).mpr
      ⟨(attachment_symm D A hD b _ _).mp hleg,hL.2.2⟩⟩
  · exact fresh_pivot_label pre a b u tail hv.hubs
      (raw_label_allowed D A x pre a b u tail hv.simple hm)

end FCSTParity
