import FCSTParityOptions

/-! Deterministic pivot selection on a simple labelled state.
No enumeration of states or graph paths is performed. -/
namespace FCSTParity

universe u v
variable {S : Type u} {L : Type v}

def vertices (x : S) (p : List (L × S)) : List S := x :: p.map Prod.snd

theorem vertices_append (x : S) (p q : List (L × S)) :
    vertices x (p ++ q) = vertices x p ++ q.map Prod.snd := by
  simp [vertices]

theorem endAt_mem_vertices (x : S) (p : List (L × S)) :
    endAt x p ∈ vertices x p := by
  induction p generalizing x with
  | nil => simp [endAt, vertices]
  | cons e p ih =>
    rcases e with ⟨k,v⟩
    exact List.mem_cons_of_mem x (ih v)

theorem endAt_mem_arrivals (x : S) (p : List (L × S)) (hn : p ≠ []) :
    endAt x p ∈ p.map Prod.snd := by
  cases p with
  | nil => contradiction
  | cons e p =>
    rcases e with ⟨k,v⟩
    exact endAt_mem_vertices v p

theorem vertex_source_split (x : S) (p : List (L × S)) (w : S)
    (hm : w ∈ vertices x p) (hz : w ≠ endAt x p) :
    ∃ pre e tail, p = pre ++ e::tail ∧ endAt x pre = w := by
  induction p generalizing x with
  | nil =>
    have he : w = x := by simpa [vertices] using hm
    exact (hz he).elim
  | cons e p ih =>
    rcases e with ⟨k,v⟩
    change w ∈ x :: vertices v p at hm
    rcases List.mem_cons.mp hm with he|hm
    · exact ⟨[],(k,v),p,rfl,he.symm⟩
    · obtain ⟨pre,a,tail,hp,hw⟩ := ih v hm hz
      exact ⟨(k,v)::pre,a,tail,by simp [hp],hw⟩

abbrev Pivot (S : Type u) (L : Type v) :=
  List (L × S) × (L × S) × List (L × S)

/-- The first vertex with the desired value, with a following step.
For a state with distinct vertices this is the unique pivot. -/
def findPivot [DecidableEq S] (x w : S) :
    List (L × S) → Option (Pivot S L)
  | [] => none
  | e::p =>
    if x = w then some ([],e,p)
    else (findPivot e.2 w p).map (fun a => (e::a.1,a.2.1,a.2.2))

theorem findPivot_of_split [DecidableEq S] (x : S) (pre : List (L × S))
    (e : L × S) (tail : List (L × S))
    (hn : (vertices x (pre ++ e::tail)).Nodup) :
    findPivot x (endAt x pre) (pre ++ e::tail) = some (pre,e,tail) := by
  induction pre generalizing x with
  | nil => simp [findPivot, endAt]
  | cons a pre ih =>
    rcases a with ⟨k,v⟩
    change (x :: vertices v (pre ++ e::tail)).Nodup at hn
    have htail := (List.nodup_cons.mp hn).2
    have hm : endAt v pre ∈ vertices v (pre ++ e::tail) := by
      rw [vertices_append]
      exact List.mem_append.mpr (Or.inl (endAt_mem_vertices v pre))
    have hne : x ≠ endAt v pre := fun he =>
      (List.nodup_cons.mp hn).1 (he.symm ▸ hm)
    have hfind := ih v htail
    simp [findPivot, endAt, hne, hfind]

/-- No two incoming labels can have the same destination in a simple
list of steps. This also applies to the reversed list of old sources. -/
theorem mapSnd_unique (p : List (L × S)) (a b : L) (w : S)
    (hn : (p.map Prod.snd).Nodup)
    (ha : (a,w) ∈ p) (hb : (b,w) ∈ p) : a = b := by
  induction p with
  | nil => simp at ha
  | cons e p ih =>
    rcases e with ⟨k,v⟩
    have hn' := List.nodup_cons.mp (show (v :: p.map Prod.snd).Nodup from hn)
    rcases List.mem_cons.mp ha with ha|ha
    · rcases List.mem_cons.mp hb with hb|hb
      · exact (Prod.mk.inj ha).1.trans (Prod.mk.inj hb).1.symm
      · have hm : w ∈ p.map Prod.snd := List.mem_map.mpr ⟨(b,w),hb,rfl⟩
        exact False.elim (hn'.1 ((Prod.mk.inj ha).2 ▸ hm))
    · rcases List.mem_cons.mp hb with hb|hb
      · have hm : w ∈ p.map Prod.snd := List.mem_map.mpr ⟨(a,w),ha,rfl⟩
        exact False.elim (hn'.1 ((Prod.mk.inj hb).2 ▸ hm))
      · exact ih hn'.2 ha hb

theorem old_source_tag_unique (x : S) (p : List (L × S))
    (hn : (vertices x p).Nodup) (a b : L) (w : S)
    (ha : (a,w) ∈ revFrom x p) (hb : (b,w) ∈ revFrom x p) : a = b := by
  have hr := reverse_nodup hn
  change (x :: p.map Prod.snd).reverse.Nodup at hr
  rw [← revFrom_vertices] at hr
  exact mapSnd_unique (revFrom x p) a b w (List.nodup_cons.mp hr).2 ha hb

end FCSTParity
