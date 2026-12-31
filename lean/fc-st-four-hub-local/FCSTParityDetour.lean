import FCSTParityExpand

/-! Convert one actual lawful hub-bearing closure to a longer native
simple graph path. The one protected artificial seam is removed;
no other artificial seam edge can survive in a simple state. -/
namespace FCSTParity
universe u v w
variable {S : Type u} {T : Type v} {V : Type w}
variable (G : SimpleGraph V) (e : S ⊕ T → V)
variable (D : S → S → Prop) (A : T → S → Prop)

abbrev IsSeam (x y a b : S) : Prop := (a = x ∧ b = y) ∨ (a = y ∧ b = x)

abbrev directGraphAdj (a b : S) : Prop := G.Adj (e (.inl a)) (e (.inl b))

theorem legs_without_seam (x y a : S) (r : List (Option T × S))
    (hD : ∀ a b, D a b → directGraphAdj G e a b ∨ IsSeam x y a b)
    (hn : x ∉ vertices a r)
    (hl : Legs (attachmentLeg D A) a r) :
    Legs (attachmentLeg (directGraphAdj G e) A) a r := by
  induction r generalizing a with
  | nil => exact True.intro
  | cons step r ih =>
    rcases step with ⟨k,b⟩
    have hn' : x ∉ a :: vertices b r := hn
    have hna : a ≠ x := fun hh => hn' (by simp [hh])
    have hnb : b ≠ x := fun hh => hn' (by simp [vertices,hh])
    have htail : x ∉ vertices b r := fun hm => hn' (List.mem_cons_of_mem a hm)
    have ht := ih b htail hl.2
    cases k with
    | none =>
      refine ⟨?_,ht⟩
      rcases hD a b hl.1 with h|h
      · exact h
      · rcases h with h|h
        · exact False.elim (hna h.1)
        · exact False.elim (hnb h.2)
    | some t => exact ⟨hl.1,ht⟩

variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
variable [DecidableRel D] [∀ t w, Decidable (A t w)]

theorem closing_steps (x y : S) (p : List (Option T × S)) (k : Option T)
    (hlen : 2 ≤ p.length) (hv : ValidState D A x y p)
    (hm : (⟨k,x⟩ : Move S T) ∈ activeMoves D A x p)
    (hb : usedHubs p ≠ [] ∨ k ≠ none)
    (hD : ∀ a b, D a b → directGraphAdj G e a b ∨ IsSeam x y a b) :
    ∃ r : List (Option T × S), p = (none,y)::r ∧
      (vertices y (r ++ [(k,x)])).Nodup ∧
      (usedHubs (r ++ [(k,x)])).Nodup ∧
      usedHubs (r ++ [(k,x)]) ≠ [] ∧
      Legs (attachmentLeg (directGraphAdj G e) A) y (r ++ [(k,x)]) ∧
      ∀ a : S, a ∈ vertices y (r ++ [(k,x)]) := by
  have hz := endpoint_internal D A x y p hlen hv
  have hraw := ((mem_active D A x p _).mp hm).1
  have hc := raw_move_actual_leg D A x p hv.simple hv.legs k x hraw
  cases p with
  | nil => simp at hlen
  | cons f r =>
    have hf : f = (none,y) := by simpa using hv.firstStep
    subst f
    have hs : (x :: vertices y r).Nodup := hv.simple
    have hs' := List.nodup_cons.mp hs
    have hu : usedHubs ((none,y)::r) = usedHubs r := by simp [used_cons,tagList]
    have hr := legs_without_seam G e D A x y y r hD hs'.1 hv.legs.2
    have hclose : attachmentLeg (directGraphAdj G e) A k (endAt y r) x := by
      cases k with
      | none =>
        change D (endAt y r) x at hc
        rcases hD _ _ hc with h|h
        · exact h
        · rcases h with h|h
          · exact False.elim (hz.1 h.1)
          · exact False.elim (hz.2 h.1)
      | some t => exact hc
    have hsrot : (vertices y (r ++ [(k,x)])).Nodup := by
      rw [vertices_append]
      change (vertices y r ++ [x]).Nodup
      refine List.nodup_append.mpr ⟨hs'.2,by simp,?_⟩
      intro a ha b hb he
      have hbx : b = x := by simpa using hb
      exact hs'.1 ((he.trans hbx) ▸ ha)
    have hru : (usedHubs r).Nodup := by rw [← hu]; exact hv.hubs
    have htag : usedHubs (r ++ [(k,x)]) = usedHubs r ++ tagList k := by
      have hsingle : usedHubs [(k,x)] = tagList k := by cases k <;> rfl
      rw [used_append,hsingle]
    have hnd : (usedHubs (r ++ [(k,x)])).Nodup := by
      rw [htag]
      cases k with
      | none => simpa [tagList] using hru
      | some t =>
        have ht : t ∉ usedHubs r := by
          rw [← hu]
          exact closing_hub_fresh D A x y ((none,y)::r) hv t hm
        refine List.nodup_append.mpr ⟨hru,by simp [tagList],?_⟩
        intro a ha b hb he
        have hbt : b = t := by simpa [tagList] using hb
        exact ht ((he.trans hbt) ▸ ha)
    have hnon : usedHubs (r ++ [(k,x)]) ≠ [] := by
      rw [htag]
      rcases hb with h|h
      · rw [hu] at h
        intro he
        exact h (List.append_eq_nil_iff.mp he).1
      · cases k with
        | none => exact False.elim (h rfl)
        | some t => simp [tagList]
    refine ⟨r,rfl,hsrot,hnd,hnon,?_,?_⟩
    · exact (legs_append (attachmentLeg (directGraphAdj G e) A) y r [(k,x)]).mpr
        ⟨hr,⟨hclose,True.intro⟩⟩
    · intro a
      have hcov : a ∈ x :: vertices y r := hv.covers a
      rw [vertices_append]
      change a ∈ vertices y r ++ [x]
      rcases List.mem_cons.mp hcov with h|h
      · exact List.mem_append.mpr (Or.inr (by simp [h]))
      · exact List.mem_append.mpr (Or.inl h)

/-- Genuine same-endpoint native graph walk, simple, with all original
vertices and a distinct outside hub, after removing the artificial seam. -/
theorem hub_closure_native_path (x y : S) (p : List (Option T × S)) (k : Option T)
    (hlen : 2 ≤ p.length) (hv : ValidState D A x y p)
    (hm : (⟨k,x⟩ : Move S T) ∈ activeMoves D A x p)
    (hb : usedHubs p ≠ [] ∨ k ≠ none)
    (hD : ∀ a b, D a b → directGraphAdj G e a b ∨ IsSeam x y a b)
    (hattach : ∀ t a, A t a → G.Adj (e (.inl a)) (e (.inr t)))
    (hinj : Function.Injective e) :
    ∃ Q : G.Walk (e (.inl y)) (e (.inl x)), Q.IsPath ∧ p.length < Q.length ∧
      (∀ a : S, e (.inl a) ∈ Q.support) ∧
      (∃ t : T, e (.inr t) ∈ Q.support) := by
  obtain ⟨r,hp,hs,ht,hne,hl,hcov⟩ :=
    closing_steps G e D A x y p k hlen hv hm hb hD
  let steps := r ++ [(k,x)]
  let l := (Sum.inl y :: expandTail steps).map e
  have hn : l ≠ [] := by simp [l]
  have hnd : l.Nodup := by
    rw [show l = (Sum.inl y :: expandTail steps).map e from rfl,
      List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (expand_path_nodup y steps hs ht).imp
    intro a b hne he
    exact hne (hinj he)
  have hchain : l.IsChain G.Adj := expanded_actual_chain G e A hattach y steps hl
  have hhead : l.head hn = e (.inl y) := rfl
  have hlast : l.getLast hn = e (.inl x) := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast hn]
    change ((Sum.inl y :: expandTail steps).map e).getLast? = some (e (.inl x))
    rw [List.getLast?_map]
    change ((Sum.inl y :: expandTail (r ++ [(k,x)])).getLast?).map e = some (e (.inl x))
    rw [expand_close_last] <;> rfl
  have hlen' : p.length + 1 < l.length := by
    simp only [l,List.length_map,List.length_cons,expand_length]
    have hp' : steps.length = p.length := by simp [steps,hp]
    rw [hp']
    cases he : usedHubs steps with
    | nil => exact False.elim (hne he)
    | cons t ts => simp <;> omega
  have hQ : ∃ Q : G.Walk (l.head hn) (l.getLast hn), Q.IsPath ∧ p.length < Q.length ∧
      (∀ a : S, e (.inl a) ∈ Q.support) ∧
      (∃ t : T, e (.inr t) ∈ Q.support) := by
    refine ⟨SimpleGraph.Walk.ofSupport l hn hchain,?_,?_,?_,?_⟩
    · rw [SimpleGraph.Walk.isPath_def,SimpleGraph.Walk.support_ofSupport]; exact hnd
    · rw [SimpleGraph.Walk.length_ofSupport]; omega
    · intro a
      rw [SimpleGraph.Walk.support_ofSupport]
      have ha : a ∈ y :: steps.map Prod.snd := hcov a
      apply List.mem_map.mpr
      refine ⟨Sum.inl a,?_,rfl⟩
      rcases List.mem_cons.mp ha with he|he
      · exact List.mem_cons.mpr (Or.inl (congrArg Sum.inl he))
      · exact List.mem_cons_of_mem _ ((expand_left_mem steps a).mpr he)
    · rw [SimpleGraph.Walk.support_ofSupport]
      cases he : usedHubs steps with
      | nil => exact False.elim (hne he)
      | cons t ts =>
        refine ⟨t,List.mem_map.mpr ⟨Sum.inr t,?_,rfl⟩⟩
        exact List.mem_cons_of_mem _ ((expand_right_mem steps t).mpr (by simp [he]))
  rwa [hhead,hlast] at hQ

/-- The finite parity hypotheses now imply an actual graph detour
for the supplied direct-cycle state, rather than merely a second incidence. -/
theorem parity_native_detour (x y : S) (p : List (Option T × S))
    (hlen : 2 ≤ p.length) (hD : ∀ a b, D a b → D b a)
    (hloop : ∀ a, ¬ D a a) (hdeg : ∀ v, (directChoices D v).card ≤ 2)
    (he : ∀ t, (neighbors A t).card % 2 = 0)
    (ho : ∀ z, z ≠ x → z ≠ y →
      ((directChoices D z).card + (adjacentHubs A z).card) % 2 = 1)
    (hv : ValidState D A x y p) (hup : usedHubs p = [])
    (hc : D (endAt x p) x)
    (hedge : ∀ a b, D a b → directGraphAdj G e a b ∨ IsSeam x y a b)
    (hattach : ∀ t a, A t a → G.Adj (e (.inl a)) (e (.inr t)))
    (hinj : Function.Injective e) :
    ∃ Q : G.Walk (e (.inl y)) (e (.inl x)), Q.IsPath ∧ p.length < Q.length ∧
      (∀ a : S, e (.inl a) ∈ Q.support) ∧ (∃ t : T, e (.inr t) ∈ Q.support) := by
  obtain ⟨⟨q,⟨k,a⟩⟩,hv',hm,ha,hl,hb⟩ :=
    second_closing_uses_hub D A x y p hlen hD hloop hdeg he ho hv hup hc
  change a = x at ha
  subst a
  have hlen' : 2 ≤ q.length := by rw [hl]; exact hlen
  obtain ⟨Q,hpath,hgt,hcov,hout⟩ :=
    hub_closure_native_path G e D A x y q k hlen' hv' hm hb hedge hattach hinj
  rw [hl] at hgt
  exact ⟨Q,hpath,hgt,hcov,hout⟩

end FCSTParity
