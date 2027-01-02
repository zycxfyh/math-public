/- Pullback of the literal tournament/reachability semantics to actual
    selected vertices. Walk lift is unbounded and preserves colour. -/
import FCSSWSevenSource

namespace FCSSWSeven
open FCSSWStrictCycle
variable {V W C : Type*} {G : Digraph V} {c : V→V→C}

def pullGraph (G : Digraph V) (v : W→V) : Digraph W :=
  ⟨fun a b => G.Adj (v a) (v b)⟩

def pullColour (c : V→V→C) (v : W→V) : W→W→C :=
  fun a b => c (v a) (v b)

theorem pull_tournament (hT : TournamentLiteral G) (v : W→V)
    (hinj : Function.Injective v) : TournamentLiteral (pullGraph G v) := by
  refine ⟨fun x => hT.1 (v x),?_⟩
  intro a b hne
  exact hT.2 (v a) (v b) (fun e => hne (hinj e))

theorem pull_no_rainbow (hNR : ¬ HasRainbowTriangle G c) (v : W→V)
    (hinj : Function.Injective v) : ¬ HasRainbowTriangle (pullGraph G v) (pullColour c v) := by
  rintro ⟨a,b,d,n1,n2,n3,h1,h2,h3,q1,q2,q3⟩
  exact hNR ⟨v a,v b,v d,fun e => n1 (hinj e),fun e => n2 (hinj e),
    fun e => n3 (hinj e),h1,h2,h3,q1,q2,q3⟩

def MonoIn (G : Digraph V) (c : V→V→C) (k : C) : V→V→Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ c a b=k)

theorem pull_coloured_walk_lift (v : W→V) {k : C} {a b : W}
    (h : MonoIn (pullGraph G v) (pullColour c v) k a b) :
    MonoIn G c k (v a) (v b) := by
  change Relation.ReflTransGen (fun a b => (pullGraph G v).Adj a b ∧ pullColour c v a b=k) a b at h
  change Relation.ReflTransGen (fun a b => G.Adj a b ∧ c a b=k) (v a) (v b)
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ he ih => exact ih.tail he

theorem pull_mono_lift (v : W→V) {a b : W}
    (h : MonoReachable (pullGraph G v) (pullColour c v) a b) :
    MonoReachable G c (v a) (v b) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,pull_coloured_walk_lift v hk⟩

theorem strict_pull (v : W→V) {a b : W}
    (h : StrictArc G c (v a) (v b)) :
    StrictArc (pullGraph G v) (pullColour c v) a b :=
  ⟨h.1,fun he => h.2 (pull_mono_lift v he)⟩

abbrev P7 := Fin 7

def intervalIndex (r : P7) {d : Nat} (hd : d≤5) : Fin (d+1)→P7 :=
  fun i => r+⟨i.val,by have hi := i.isLt; omega⟩

theorem intervalIndex_injective (r : P7) {d : Nat} (hd : d≤5) :
    Function.Injective (intervalIndex r hd) := by
  have tab : ∀ r a b : P7, r+a=r+b → a=b := by decide
  intro i j he
  let a : P7 := ⟨i.val,by have hi := i.isLt; omega⟩
  let b : P7 := ⟨j.val,by have hj := j.isLt; omega⟩
  have hh : r+a=r+b := he
  exact Fin.ext (congrArg (fun x : P7 => x.val) (tab r a b hh))

theorem intervalIndex_zero (r : P7) {d : Nat} (hd : d≤5) :
    intervalIndex r hd 0=r := by
  change r+0=r
  simp

theorem intervalIndex_step (r : P7) {d : Nat} (hd : d≤5) (i : Fin (d+1))
    (hi : i.val+1<d+1) :
    intervalIndex r hd ⟨i.val+1,hi⟩=intervalIndex r hd i+1 := by
  let a : P7 := ⟨i.val,by have hj := i.isLt; omega⟩
  let b : P7 := ⟨i.val+1,by omega⟩
  have ha : a+1=b := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one]
    change (i.val+1)%7=i.val+1
    exact Nat.mod_eq_of_lt (by omega)
  have ta : ∀ r a : P7, r+(a+1)=r+a+1 := by decide
  change r+b=r+a+1
  rw [←ha,ta]

theorem intervalIndex_last (i j : P7) (hd : (j-i).val≤5) :
    intervalIndex i hd (Fin.last (j-i).val)=j := by
  have ht : ∀ i j : P7, i+(j-i)=j := by decide
  let a : P7 := ⟨(Fin.last (j-i).val).val,by simpa only [Fin.val_last] using (j-i).isLt⟩
  have ha : a=j-i := by apply Fin.ext; rfl
  change i+a=j
  rw [ha,ht]

variable {c3 : V→V→Fin 3}

/-- The induced proper interval's unique monosource is its first vertex.
    Only interior vertices are in the pulled graph; paths cannot leave it. -/
theorem interval_source (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c3)
    (v : P7→V) (hinj : Function.Injective v)
    (hs : ∀ i, StrictArc G c3 (v i) (v (i+1)))
    (r : P7) {d : Nat} (hd : d≤5) :
    ∀ j : Fin (d+1), MonoReachable (pullGraph G (v ∘ intervalIndex r hd))
      (pullColour c3 (v ∘ intervalIndex r hd)) 0 j := by
  let w := v ∘ intervalIndex r hd
  have hw : Function.Injective w := hinj.comp (intervalIndex_injective r hd)
  have hcard : Fintype.card (Fin (d+1))≤6 := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨s,hsource⟩ := small_tournament_source hcard (pullColour c3 w)
      (pull_tournament hT w hw) (pull_no_rainbow hNR w hw)
  have h0 : s=0 := by
    by_contra h
    have hspos : 0<s.val := by
      by_contra hbad
      exact h (Fin.ext (by change s.val=0; omega))
    let p : Fin (d+1) := ⟨s.val-1,by have hlt := s.isLt; omega⟩
    have hp : p.val+1<d+1 := by
      have hlt := s.isLt
      dsimp [p]
      omega
    have he : (⟨p.val+1,hp⟩ : Fin (d+1))=s := Fin.ext (by dsimp [p]; omega)
    have hstep := intervalIndex_step r hd p hp
    rw [he] at hstep
    have hstr := hs (intervalIndex r hd p)
    rw [←hstep] at hstr
    have hpull : StrictArc (pullGraph G w) (pullColour c3 w) p s :=
      strict_pull w hstr
    exact hpull.2 (hsource p)
  rw [h0] at hsource
  exact hsource

/-- As a consequence of the short-cycle exclusions, every forward
    non-predecessor of any vertex on a strict seven-cycle is reachable.
    In fact a witnessing walk is confined to its proper forward interval. -/
theorem forward_mono_of_not_prev (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c3) (v : P7→V) (hinj : Function.Injective v)
    (hs : ∀ i, StrictArc G c3 (v i) (v (i+1)))
    (i j : P7) (hj : j+1≠i) : MonoReachable G c3 (v i) (v j) := by
  have ht : ∀ i j : P7, j+1≠i → (j-i).val≤5 := by decide
  have hd := ht i j hj
  have hm := interval_source hT hNR v hinj hs i hd (Fin.last (j-i).val)
  have hl := pull_mono_lift (v ∘ intervalIndex i hd) hm
  change MonoReachable G c3 (v (intervalIndex i hd 0))
    (v (intervalIndex i hd (Fin.last (j-i).val))) at hl
  rwa [intervalIndex_zero,intervalIndex_last] at hl

theorem nonconsecutive_both_reach (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c3) (v : P7→V) (hinj : Function.Injective v)
    (hs : ∀ i, StrictArc G c3 (v i) (v (i+1)))
    (i j : P7) (h1 : j+1≠i) (h2 : i+1≠j) :
    MonoReachable G c3 (v i) (v j) ∧ MonoReachable G c3 (v j) (v i) :=
  ⟨forward_mono_of_not_prev hT hNR v hinj hs i j h1,
    forward_mono_of_not_prev hT hNR v hinj hs j i h2⟩

/-- When successive cycle arc colours differ, the reverse step-two
    domination uses the remaining colour, and the actual chord points
    forward. This is the local form of the Shen/GS09 structural lemma. -/
theorem forced_third_step_two (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c3) (v : P7→V) (hinj : Function.Injective v)
    (hs : ∀ i, StrictArc G c3 (v i) (v (i+1))) (i : P7)
    (hneq : c3 (v i) (v (i+1))≠c3 (v (i+1)) (v (i+2))) :
    G.Adj (v i) (v (i+2)) ∧ ∃ k : Fin 3,
      MonoIn G c3 k (v (i+2)) (v i) ∧
      k≠c3 (v i) (v (i+1)) ∧ k≠c3 (v (i+1)) (v (i+2)) := by
  have t1 : ∀ i : P7, (i+1)+1=i+2 := by decide
  have t2 : ∀ i : P7, i+1≠i+2 ∧ i≠i+1 ∧ i+2≠i := by decide
  have hs2 : StrictArc G c3 (v (i+1)) (v (i+2)) := by
    simpa only [t1 i] using hs (i+1)
  have hh : G.Adj (v i) (v (i+2)) := by
    by_contra h
    have hback := (hT.2 (v (i+2)) (v i) (fun e => (t2 i).2.2 (hinj e))).mpr h
    exact hneq (two_strict_triangle hNR
      (fun e => (t2 i).2.1 (hinj e)) (fun e => (t2 i).1 (hinj e))
      (fun e => (t2 i).2.2 (hinj e)) (hs i) hs2 hback)
  obtain ⟨k,hk⟩ := forward_mono_of_not_prev hT hNR v hinj hs (i+2) i (t2 i).1
  refine ⟨hh,k,hk,?_,?_⟩
  · intro he
    exact hs2.2 ⟨k,Relation.ReflTransGen.tail hk ⟨(hs i).1,he.symm⟩⟩
  · intro he
    exact (hs i).2 ⟨k,Relation.ReflTransGen.head ⟨hs2.1,he.symm⟩ hk⟩

end FCSSWSeven
