import FCSTParityFlipBack

/-! A global partial function on simple labelled states. Every surviving
nonclosing move has a legal inverse under the same function, and no
such incidence is fixed. This is not yet the finite incidence count. -/
namespace FCSTParity
universe u v
variable {S : Type u} {T : Type v} [DecidableEq S]

abbrev Incidence (S : Type u) (T : Type v) :=
  List (Option T × S) × Move S T

def stateFlip (x : S) (i : Incidence S T) : Option (Incidence S T) :=
  match findPivot x i.2.2 i.1 with
  | none => none
  | some (pre,(a,u),tail) =>
    some (pre ++ rotateSuffix i.2.1 u tail,⟨a,i.2.2⟩)

theorem flip_known (x : S) (pre : List (Option T × S))
    (a b : Option T) (u : S) (tail : List (Option T × S))
    (hn : (vertices x (pre ++ (a,u)::tail)).Nodup) :
    stateFlip x (pre ++ (a,u)::tail,⟨b,endAt x pre⟩) =
      some (pre ++ rotateSuffix b u tail,⟨a,endAt x pre⟩) := by
  unfold stateFlip
  rw [findPivot_of_split x pre (a,u) tail hn]

theorem flip_known_length (x : S) (pre : List (Option T × S))
    (a b : Option T) (u : S) (tail : List (Option T × S)) :
    (pre ++ rotateSuffix b u tail).length = (pre ++ (a,u)::tail).length := by
  have hp := (vertices_flip_perm x pre a b u tail).length_eq
  simp only [vertices,List.length_cons,List.length_map] at hp
  omega

theorem flip_known_back (x : S) (pre : List (Option T × S))
    (a b : Option T) (u : S) (tail : List (Option T × S))
    (hn : (vertices x (pre ++ rotateSuffix b u tail)).Nodup) :
    stateFlip x (pre ++ rotateSuffix b u tail,⟨a,endAt x pre⟩) =
      some (pre ++ (a,u)::tail,⟨b,endAt x pre⟩) := by
  have h := flip_known x pre b a (endAt u tail) (revFrom u tail) hn
  rw [rotate_back] at h
  exact h

variable [Fintype S] [Fintype T] [DecidableEq T]
variable (D : S → S → Prop) (A : T → S → Prop)
variable [DecidableRel D] [∀ t w, Decidable (A t w)]

def Nonclosing (x y : S) (i : Incidence S T) : Prop :=
  ValidState D A x y i.1 ∧ i.2 ∈ activeMoves D A x i.1 ∧ i.2.2 ≠ x

theorem nonclosing_flip (x y : S) (i : Incidence S T)
    (hD : ∀ a b, D a b → D b a) (hloop : ∀ a, ¬ D a a)
    (hi : Nonclosing D A x y i) :
    ∃ j, stateFlip x i = some j ∧ Nonclosing D A x y j ∧
      stateFlip x j = some i ∧ j ≠ i ∧ j.1.length = i.1.length := by
  rcases i with ⟨p,⟨b,w⟩⟩
  obtain ⟨hv,hm,hw⟩ := hi
  have hr := ((mem_active D A x p ⟨b,w⟩).mp hm).1
  have hl := raw_move_actual_leg D A x p hv.simple hv.legs b w hr
  have hz : w ≠ endAt x p := by
    cases b with
    | none =>
      intro he
      rw [he] at hl
      exact hloop _ hl
    | some t => exact Ne.symm hl.1
  obtain ⟨pre,⟨a,u⟩,tail,hp,hw'⟩ :=
    vertex_source_split x p w (hv.covers w) hz
  subst p
  subst w
  have hpne : pre ≠ [] := by
    intro h
    subst pre
    exact hw rfl
  have hv' := flip_state_valid D A x y pre a b u tail hD hpne hv hr
  have hm' := inverse_survives D A x y pre a b u tail hD hv hm
  exact ⟨_, flip_known x pre a b u tail hv.simple,
    ⟨hv',hm',hw⟩, flip_known_back x pre a b u tail hv'.simple,
    flip_nonfixed D A x y pre a b u tail hv hm, flip_known_length x pre a b u tail⟩

/-- Total map for later use in the finite incidence pairing theorem.
The arbitrary fallback is irrelevant on every nonclosing incidence. -/
def rotateIncidence (x : S) (i : Incidence S T) : Incidence S T :=
  (stateFlip x i).getD i

theorem rotate_nonclosing (x y : S) (i : Incidence S T)
    (hD : ∀ a b, D a b → D b a) (hloop : ∀ a, ¬ D a a)
    (hi : Nonclosing D A x y i) :
    Nonclosing D A x y (rotateIncidence x i) ∧
      rotateIncidence x (rotateIncidence x i) = i ∧ rotateIncidence x i ≠ i ∧
      (rotateIncidence x i).1.length = i.1.length := by
  obtain ⟨j,hij,hj,hji,hn,hlen⟩ := nonclosing_flip D A x y i hD hloop hi
  have h1 : rotateIncidence x i = j := by simp [rotateIncidence,hij]
  have h2 : rotateIncidence x j = i := by simp [rotateIncidence,hji]
  rw [h1,h2]
  exact ⟨hj,rfl,hn,hlen⟩

end FCSTParity
