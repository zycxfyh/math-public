/- Actual arbitrary ambient Digraph and unrestricted ReflTransGen lift.
   This is the semantic bridge: every checked triangle/path is an actual
   original directed tuple; reversal simultaneously reverses the arc and
   the cyclic index, and reverses reachability without bounding its length. -/
import FCSSWSixNormalize
namespace FCSSWSix
open FCSSWStrictCycle
variable {V C : Type*} {G : Digraph V} {c : V→V→C}

def edgeColour (c : V→V→C) (v : Pt→V) (m : Nat) (e : Ix) : C :=
  c (v (edge m e).1) (v (edge m e).2)

theorem checked_mono_path (v : Pt→V) (m : Nat)
    (hE : ∀ e, G.Adj (v (edge m e).1) (v (edge m e).2))
    (a : Ix) (rest : List Ix) (k : C)
    (hchain : chainB m a rest=true) (ha : edgeColour c v m a=k)
    (hrest : ∀ e∈rest, edgeColour c v m e=k) :
    Relation.ReflTransGen (fun x y => G.Adj x y ∧ c x y=k)
      (v (edge m a).1) (v (edge m (lastEdge a rest)).2) := by
  induction rest generalizing a with
  | nil => exact Relation.ReflTransGen.refl.tail ⟨hE a,ha⟩
  | cons b bs ih =>
    have hh : (edge m a).2=(edge m b).1 ∧ chainB m b bs=true := by
      simpa only [chainB,Bool.and_eq_true,decide_eq_true_eq] using hchain
    have hb := hrest b (by simp)
    have hbs : ∀ e∈bs, edgeColour c v m e=k :=
      fun e he => hrest e (List.mem_cons_of_mem _ he)
    have ht := ih b hh.2 hb hbs
    rw [←hh.1] at ht
    exact ht.head ⟨hE a,ha⟩

theorem actual_six_checks (hNR : ¬ HasRainbowTriangle G c) (v : Pt→V) (m : Nat)
    (hinj : Function.Injective v)
    (hs : ∀ i, StrictArc G c (v i) (v (i+1)))
    (hE : ∀ e, G.Adj (v (edge m e).1) (v (edge m e).2)) :
    SixChecks m (edgeColour c v m) := by
  let A : Ix→V := fun e => v (edge m e).1
  let B : Ix→V := fun e => v (edge m e).2
  have hEdge : ∀ e, G.Adj (A e) (B e) := hE
  have endpoint : ∀ e f, (edge m e).2=(edge m f).1 → B e=A f :=
    fun _ _ h => congrArg v h
  refine ⟨?_,?_⟩
  · intro e f g ht
    obtain ⟨h1,h2,h3,n1,n2,n3⟩ := ht
    have e1 := endpoint e f h1
    have e2 := endpoint f g h2
    have e3 := endpoint g e h3
    have h1' := hEdge e
    have h2' := hEdge f
    have h3' := hEdge g
    rw [e1] at h1'
    rw [e2] at h2'
    rw [e3] at h3'
    have hn1 : A e≠A f := fun h => n1 (hinj h)
    have hn2 : A f≠A g := fun h => n2 (hinj h)
    have hn3 : A g≠A e := fun h => n3 (hinj h)
    have hh := triangle_colors hNR hn1 hn2 hn3 h1' h2' h3'
    change c (A e) (B e)=c (A f) (B f) ∨
      c (A f) (B f)=c (A g) (B g) ∨ c (A e) (B e)=c (A g) (B g)
    rw [e1,e2,e3]
    exact hh
  · intro p hr hc
    cases p with
    | nil => simp [reverseB] at hr
    | cons a rest =>
      have hh : chainB m a rest=true ∧
          (edge m (lastEdge a rest)).2+1=(edge m a).1 := by
        simpa only [reverseB,Bool.and_eq_true,decide_eq_true_eq] using hr
      have hp : MonoReachable G c (v (edge m a).1) (v (edge m (lastEdge a rest)).2) :=
        ⟨edgeColour c v m a,checked_mono_path v m hE a rest _ hh.1 rfl hc⟩
      apply (hs (edge m (lastEdge a rest)).2).2
      rw [hh.2]
      exact hp

def reverseGraph (G : Digraph V) : Digraph V := ⟨fun a b => G.Adj b a⟩
def reverseColour (c : V→V→C) : V→V→C := fun a b => c b a

theorem mono_reverse_iff (a b : V) :
    MonoReachable (reverseGraph G) (reverseColour c) a b ↔ MonoReachable G c b a := by
  constructor
  · rintro ⟨k,h⟩
    change Relation.ReflTransGen (Function.swap (fun x y => G.Adj x y ∧ c x y=k)) a b at h
    exact ⟨k,Relation.reflTransGen_swap.mp h⟩
  · rintro ⟨k,h⟩
    exact ⟨k,Relation.reflTransGen_swap.mpr h⟩

theorem strict_reverse {a b : V} (h : StrictArc G c a b) :
    StrictArc (reverseGraph G) (reverseColour c) b a :=
  ⟨h.1,fun hrev => h.2 ((mono_reverse_iff a b).mp hrev)⟩

theorem reverse_no_rainbow (hNR : ¬ HasRainbowTriangle G c) :
    ¬ HasRainbowTriangle (reverseGraph G) (reverseColour c) := by
  rintro ⟨a,b,d,n1,n2,n3,h1,h2,h3,q1,q2,q3⟩
  exact hNR ⟨a,d,b,n3.symm,n2.symm,n1.symm,h3,h2,h1,q2.symm,q1.symm,q3.symm⟩

/-- Original tournament determines the nine bits on its six selected
    vertices. No assumption on any other original arc or vertex. -/
theorem actual_orientation (hT : TournamentLiteral G) (v : Pt→V)
    (hinj : Function.Injective v)
    (hs : ∀ i, StrictArc G c (v i) (v (i+1))) :
    ∃ m : Fin 512, ∀ e, G.Adj (v (edge m.val e).1) (v (edge m.val e).2) := by
  classical
  let b : Fin 9→Bool := fun i => decide (G.Adj (v (rawChord i).2) (v (rawChord i).1))
  let m := bitsCode b
  have hne : ∀ i : Fin 9, (rawChord i).1≠(rawChord i).2 := by decide
  have hChord : ∀ i : Fin 9, if m.val.testBit i.val then
      G.Adj (v (rawChord i).2) (v (rawChord i).1)
    else G.Adj (v (rawChord i).1) (v (rawChord i).2) := by
    intro i
    change (if (bitsCode b).val.testBit i.val then
      G.Adj (v (rawChord i).2) (v (rawChord i).1)
      else G.Adj (v (rawChord i).1) (v (rawChord i).2))
    rw [bitsCode_correct b i]
    by_cases h : G.Adj (v (rawChord i).2) (v (rawChord i).1)
    · simp [b,h]
    · have hn : v (rawChord i).1≠v (rawChord i).2 := fun e => hne i (hinj e)
      have h' := (hT.2 _ _ hn).mpr h
      simp [b,h,h']
  refine ⟨m,?_⟩
  intro e
  by_cases h : e.val<6
  · simpa only [edge,dif_pos h] using (hs ⟨e.val,h⟩).1
  · let i : Fin 9 := ⟨e.val-6,by have ht := e.isLt; omega⟩
    rw [edge,dif_neg h]
    change G.Adj (v (if m.val.testBit i.val then ((rawChord i).2,(rawChord i).1)
        else rawChord i).1)
      (v (if m.val.testBit i.val then ((rawChord i).2,(rawChord i).1)
        else rawChord i).2)
    cases hm : m.val.testBit i.val <;> simpa [hm] using hChord i

/-- Genuine stronger original-local SSW result: no six strict edges on
    distinct vertices in a 3-coloured rainbow-triangle-free tournament. -/
theorem no_strict_six_of_at_most_three [Fintype C] (hC : Fintype.card C≤3)
    (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (v : Pt→V) (hinj : Function.Injective v)
    (hs : ∀ i, StrictArc G c (v i) (v (i+1))) : False := by
  obtain ⟨m,hE⟩ := actual_orientation hT v hinj hs
  obtain ⟨k,r,rev,hrep,hnorm⟩ := normalizes m
  have tabInj : ∀ r : Pt, ∀ rev : Bool, ∀ i j : Pt,
      reindex r rev i=reindex r rev j → i=j := by decide
  have tabF : ∀ r i : Pt, reindex r false (i+1)=reindex r false i+1 := by decide
  have tabR : ∀ r i : Pt, reindex r true (i+1)+1=reindex r true i := by decide
  cases rev
  · let w : Pt→V := fun i => v (reindex r false i)
    have hw : Function.Injective w := by
      intro i j he
      exact tabInj r false i j (hinj he)
    have hws : ∀ i, StrictArc G c (w i) (w (i+1)) := by
      intro i
      simpa only [w,tabF] using hs (reindex r false i)
    have hWE : ∀ e, G.Adj (w (edge k e).1) (w (edge k e).2) := by
      intro e
      let p := liftPair r false (edge k e)
      have hEq : edge m.val (pairIndex p.1 p.2)=p := hnorm e
      have he := hE (pairIndex p.1 p.2)
      rw [hEq] at he
      simpa [p,liftPair,w] using he
    exact representative_refuted hC k hrep _ (actual_six_checks hNR w k hw hws hWE)
  · let w : Pt→V := fun i => v (reindex r true i)
    have hw : Function.Injective w := by
      intro i j he
      exact tabInj r true i j (hinj he)
    have hws : ∀ i, StrictArc (reverseGraph G) (reverseColour c) (w i) (w (i+1)) := by
      intro i
      have hh := hs (reindex r true (i+1))
      rw [tabR r i] at hh
      exact strict_reverse hh
    have hWE : ∀ e, (reverseGraph G).Adj (w (edge k e).1) (w (edge k e).2) := by
      intro e
      let p := liftPair r true (edge k e)
      have hEq : edge m.val (pairIndex p.1 p.2)=p := hnorm e
      have he := hE (pairIndex p.1 p.2)
      rw [hEq] at he
      simpa [p,liftPair,w,reverseGraph] using he
    exact representative_refuted hC k hrep _
      (actual_six_checks (reverse_no_rainbow hNR) w k hw hws hWE)

theorem no_asymmetric_six_of_at_most_three [Fintype C] (hC : Fintype.card C≤3)
    (hT : TournamentLiteral G) (hNR : ¬ HasRainbowTriangle G c)
    (v : Pt→V) (hinj : Function.Injective v) :
    ¬ (∀ i, AsymmetricMono G c (v i) (v (i+1))) := by
  intro h
  exact no_strict_six_of_at_most_three hC hT hNR v hinj
    (fun i => (asymmetric_iff_strict hT).mp (h i))

end FCSSWSix
