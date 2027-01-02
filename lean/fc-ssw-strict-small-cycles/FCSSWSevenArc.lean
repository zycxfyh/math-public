/- Sound actual-arc admission and cheap candidate-edge test on the
   seven-vertex finite state. Rejection only when an actual premise
   would violate a known arc, rainbow triangle, or strict reverse. -/
import FCSSWSevenState

namespace FCSSWSevenCert
open FCSSWStrictCycle FCSSWSeven
variable {G : Digraph P7} {c : P7→P7→Hue}

def fitsArc (s : State) (a b : P7) (k : Hue) : Bool :=
  decide ((arcAt s a b=none ∨ arcAt s a b=some k) ∧ arcAt s b a=none)

theorem fits_arc_actual (hT : TournamentLiteral G) {s : State} (hv : Valid G c s)
    {a b : P7} {k : Hue} (ha : G.Adj a b) (hc : c a b=k) :
    fitsArc s a b k=true := by
  simp only [fitsArc,decide_eq_true_eq]
  constructor
  · cases he : arcAt s a b with
    | none => simp [he]
    | some q =>
      have hq : q=k := (hv.arc a b q he).2.symm.trans hc
      simp [he,hq]
  · cases he : arcAt s b a with
    | none => simp [he]
    | some q =>
      have hab : a≠b := by
        intro e
        subst b
        exact hT.1 a ha
      exact False.elim (((hT.2 a b hab).mp ha) (hv.arc b a q he).1)

def triangleArc (s : State) (a b : P7) (k : Hue) (d : P7) : Bool :=
  match arcAt s b d,arcAt s d a with
  | some l,some m => decide (k=l ∨ l=m ∨ k=m)
  | _,_ => true

def triangleOK (s : State) (a b : P7) (k : Hue) : Bool :=
  decide (∀ d : P7, triangleArc s a b k d=true)

theorem triangle_ok_actual (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    {s : State} (hv : Valid G c s) {a b : P7} {k : Hue}
    (ha : G.Adj a b) (hc : c a b=k) :
    triangleOK s a b k=true := by
  simp only [triangleOK,decide_eq_true_eq]
  intro d
  cases h1 : arcAt s b d with
  | none => simp [triangleArc,h1]
  | some l =>
    cases h2 : arcAt s d a with
    | none => simp [triangleArc,h1,h2]
    | some m =>
      have he1 := hv.arc b d l h1
      have he2 := hv.arc d a m h2
      have different {u v : P7} (h : G.Adj u v) : u≠v := by
        intro e
        subst v
        exact hT.1 u h
      have ht := triangle_colors hNR (different ha) (different he1.1)
        (different he2.1) ha he1.1 he2.1
      rw [hc,he1.2,he2.2] at ht
      simpa [triangleArc,h1,h2] using ht

/-- The cheap candidate test uses only seven predecessor checks rather
    than materializing a tentative new vector for every potential arc. -/
def reachAddOK (s : State) (k : Hue) (a b : P7) : Bool :=
  decide (¬ ∃ i : P7, reachAt s k (i+1) a=true ∧ reachAt s k b i=true)

theorem reach_add_ok_actual (hs : ∀ i, StrictArc G c i (i+1))
    {s : State} (hv : Valid G c s) {k : Hue} {a b : P7} (hnew : MonoIn G c k a b) :
    reachAddOK s k a b=true := by
  simp only [reachAddOK,decide_eq_true_eq]
  rintro ⟨i,ha,hb⟩
  exact (hs i).2 ⟨k,Relation.ReflTransGen.trans
    (Relation.ReflTransGen.trans (hv.reach k (i+1) a ha) hnew)
    (hv.reach k b i hb)⟩

def mayArc (s : State) (a b : P7) (k : Hue) : Bool :=
  fitsArc s a b k && triangleOK s a b k && reachOK s && reachAddOK s k a b

theorem may_arc_actual (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (hs : ∀ i, StrictArc G c i (i+1)) {s : State} (hv : Valid G c s)
    {a b : P7} {k : Hue} (ha : G.Adj a b) (hc : c a b=k) : mayArc s a b k=true := by
  have hm : MonoIn G c k a b := Relation.ReflTransGen.refl.tail ⟨ha,hc⟩
  simp [mayArc,fits_arc_actual hT hv ha hc,triangle_ok_actual hT hNR hv ha hc,
    reachOK_of_valid hs hv,reach_add_ok_actual hs hv hm]

def tryArc (s : State) (a b : P7) (k : Hue) : Option State :=
  if mayArc s a b k then some (putArc s a b k) else none

theorem try_arc_actual (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (hs : ∀ i, StrictArc G c i (i+1)) {s : State} (hv : Valid G c s)
    {a b : P7} {k : Hue} (ha : G.Adj a b) (hc : c a b=k) :
    tryArc s a b k=some (putArc s a b k) ∧ Valid G c (putArc s a b k) :=
  ⟨by simp [tryArc,may_arc_actual hT hNR hs hv ha hc],put_arc_valid hv ha hc⟩

end FCSSWSevenCert
