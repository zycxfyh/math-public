/- Fixed seven-cycle word initializer. It only inserts actual forward
   cycle arcs and third-colour reverse step-two paths justified by the
   native interval bridge. No finite search is part of this initializer. -/
import FCSSWSevenCut
namespace FCSSWSevenCert
open FCSSWStrictCycle FCSSWSeven
variable {G : Digraph P7} {c : P7→P7→Hue}

abbrev Word := Vector Hue 7
def wordAt (w : Word) (i : P7) : Hue := w[i.val]'i.isLt

def thirdColour (a b : Hue) : Hue :=
  ⟨(3-a.val-b.val)%3,Nat.mod_lt _ (by decide)⟩

theorem third_colour_unique : ∀ a b k : Hue, a≠b → k≠a → k≠b →
    k=thirdColour a b := by decide

def addBase (w : Word) (s : State) (i : P7) : Option State := do
  let t ← tryArc s i (i+1) (wordAt w i)
  if wordAt w i=wordAt w (i+1) then some t
  else tryReach t (thirdColour (wordAt w i) (wordAt w (i+1))) (i+2) i

theorem add_base_actual (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (hs : ∀ i, StrictArc G c i (i+1)) (w : Word) (hw : ∀ i, wordAt w i=c i (i+1))
    {s : State} (hv : Valid G c s) (i : P7) :
    ∃ t, addBase w s i=some t ∧ Valid G c t := by
  let t := putArc s i (i+1) (wordAt w i)
  have ht := try_arc_actual hT hNR hs hv (hs i).1 (hw i).symm
  have hArc : tryArc s i (i+1) (wordAt w i)=some t := ht.1
  have hValid : Valid G c t := ht.2
  by_cases h : wordAt w i=wordAt w (i+1)
  · refine ⟨t,?_,hValid⟩
    unfold addBase
    rw [hArc]
    simp [h]
  · have he : (i+1)+1=i+2 := by
      have tab : ∀ i : P7, (i+1)+1=i+2 := by decide
      exact tab i
    have hn : c i (i+1)≠c (i+1) (i+2) := by
      intro e
      apply h
      rw [hw i,hw (i+1),he,e]
    obtain ⟨_,k,hk,h1,h2⟩ :=
      forced_third_step_two hT hNR (id:P7→P7) Function.injective_id hs i hn
    have h1' : k≠wordAt w i := by rwa [hw i]
    have h2' : k≠wordAt w (i+1) := by rwa [hw (i+1),he]
    have hthird := third_colour_unique _ _ _ h h1' h2'
    have hr : MonoIn G c (thirdColour (wordAt w i) (wordAt w (i+1))) (i+2) i := by
      rwa [←hthird]
    have derived := try_reach_actual hs hValid hr
    refine ⟨insertReach t (thirdColour (wordAt w i) (wordAt w (i+1))) (i+2) i,?_,derived.2⟩
    simp [addBase,hArc,h,derived.1]

def initLoop (w : Word) : List P7→State→Option State
  | [],s => some s
  | i::is,s => (addBase w s i).bind (initLoop w is)

theorem init_loop_actual (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (hs : ∀ i, StrictArc G c i (i+1)) (w : Word) (hw : ∀ i, wordAt w i=c i (i+1))
    (is : List P7) :
    ∀ s, Valid G c s → ∃ t, initLoop w is s=some t ∧ Valid G c t := by
  induction is with
  | nil => intro s hv; exact ⟨s,rfl,hv⟩
  | cons i is ih =>
    intro s hv
    obtain ⟨t,he,ht⟩ := add_base_actual hT hNR hs w hw hv i
    obtain ⟨q,hq,hv'⟩ := ih t ht
    exact ⟨q,by simp [initLoop,he,hq],hv'⟩

def initWord (w : Word) : Option State :=
  initLoop w [0,1,2,3,4,5,6] emptyState

theorem init_word_actual (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (hs : ∀ i, StrictArc G c i (i+1)) (w : Word) (hw : ∀ i, wordAt w i=c i (i+1)) :
    ∃ t, initWord w=some t ∧ Valid G c t :=
  init_loop_actual hT hNR hs w hw _ _ (empty_valid G c)

end FCSSWSevenCert
