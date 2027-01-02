/- Exact six-cycle local certificate semantics. This is a finite direct proof
   checker, not a search algorithm. The only branches are the three equality
   alternatives of an actual directed triangle. A leaf either supplies an
   actual reverse monochromatic path or six such paths proving four colours
   pairwise distinct. Partition label equality carries a sound invariant. -/
import FCSSWFiveGraph

namespace FCSSWSix

abbrev Ix := Fin 15
abbrev Pt := Fin 6
abbrev Labels := Ix → Ix

def rawChord (i : Fin 9) : Pt×Pt :=
  if h : i.val<6 then
    let j : Pt := ⟨i.val,h⟩
    (j,j+2)
  else
    let j : Pt := ⟨i.val-6,by have ht := i.isLt; omega⟩
    (j,j+3)

def edge (m : Nat) (e : Ix) : Pt × Pt :=
  if h : e.val<6 then
    let i : Pt := ⟨e.val,h⟩
    (i,i+1)
  else
    let i : Fin 9 := ⟨e.val-6,by have ht := e.isLt; omega⟩
    let p := rawChord i
    if m.testBit i.val then (p.2,p.1) else p

def Triangle (m : Nat) (a b c : Ix) : Prop :=
  (edge m a).2=(edge m b).1 ∧ (edge m b).2=(edge m c).1 ∧
  (edge m c).2=(edge m a).1 ∧ (edge m a).1≠(edge m b).1 ∧
  (edge m b).1≠(edge m c).1 ∧ (edge m c).1≠(edge m a).1

instance (m : Nat) (a b c : Ix) : Decidable (Triangle m a b c) := by
  unfold Triangle
  infer_instance

def chainB (m : Nat) (a : Ix) : List Ix → Bool
  | [] => true
  | b::bs => decide ((edge m a).2=(edge m b).1) && chainB m b bs

def lastEdge (a : Ix) : List Ix → Ix
  | [] => a
  | b::bs => lastEdge b bs

def reverseB (m : Nat) : List Ix → Bool
  | [] => false
  | a::rest => chainB m a rest && decide ((edge m (lastEdge a rest)).2+1=(edge m a).1)

def monoB (lab : Labels) : List Ix → Bool
  | [] => true
  | a::rest => rest.all (fun b => decide (lab b=lab a))

def SameColour {C : Type*} (f : Ix → C) : List Ix → Prop
  | [] => True
  | a::rest => ∀ b∈rest, f b=f a

structure SixChecks {C : Type*} (m : Nat) (f : Ix → C) : Prop where
  tri : ∀ a b c, Triangle m a b c → f a=f b ∨ f b=f c ∨ f a=f c
  back : ∀ p, reverseB m p=true → ¬ SameColour f p

def Compatible {C : Type*} (lab : Labels) (f : Ix → C) : Prop :=
  ∀ i j, lab i=lab j → f i=f j

def merge (lab : Labels) (a b : Ix) : Labels :=
  fun i => if lab i=lab b then lab a else lab i

theorem merge_sound {C : Type*} {f : Ix→C} {lab : Labels}
    (h : Compatible lab f) {a b : Ix} (he : f a=f b) :
    Compatible (merge lab a b) f := by
  intro i j hij
  by_cases hi : lab i=lab b <;> by_cases hj : lab j=lab b
  · exact h i j (hi.trans hj.symm)
  · have h1 : lab a=lab j := by simpa [merge,hi,hj] using hij
    exact (h i b hi).trans (he.symm.trans (h a j h1))
  · have h1 : lab i=lab a := by simpa [merge,hi,hj] using hij
    exact (h i a h1).trans (he.trans (h j b hj).symm)
  · exact h i j (by simpa [merge,hi,hj] using hij)

def checkClosed (m : Nat) (lab : Labels) (p : List Ix) : Bool :=
  reverseB m p && monoB lab p

theorem checked_path_contradiction {C : Type*} {m : Nat} {f : Ix→C}
    {lab : Labels} (hG : SixChecks m f) (h : Compatible lab f)
    {p : List Ix} (hc : checkClosed m lab p=true) : False := by
  have ha : reverseB m p=true ∧ monoB lab p=true := by
    simpa only [checkClosed,Bool.and_eq_true] using hc
  apply hG.back p ha.1
  cases p with
  | nil => trivial
  | cons a rest =>
    intro b hb
    have hh : rest.all (fun b => decide (lab b=lab a))=true := ha.2
    have he := (List.all_eq_true.mp hh) b hb
    exact h b a (of_decide_eq_true he)

theorem checked_pair_ne {C : Type*} {m : Nat} {f : Ix→C}
    {lab : Labels} (hG : SixChecks m f) (h : Compatible lab f)
    {a b : Ix} {p : List Ix} (hc : checkClosed m (merge lab a b) p=true) :
    f a≠f b := fun he => checked_path_contradiction hG (merge_sound h he) hc

def fourMap {C : Type*} (a b c d : C) (i : Fin 4) : C :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

theorem four_distinct_card {C : Type*} [Fintype C] {a b c d : C}
    (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    4≤Fintype.card C := by
  have tab : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  have hinj : Function.Injective (fourMap a b c d) := by
    intro i j he
    rcases tab i with rfl|rfl|rfl|rfl <;> rcases tab j with rfl|rfl|rfl|rfl <;>
      simp [fourMap,hab,hac,had,hbc,hbd,hcd,Ne.symm hab,Ne.symm hac,Ne.symm had,
        Ne.symm hbc,Ne.symm hbd,Ne.symm hcd] at he ⊢
  simpa using Fintype.card_le_of_injective _ hinj

inductive Cert where
  | dead (p : List Ix)
  | fork (a b c : Ix) (left middle right : Cert)
  | four (a b c d : Ix) (ab ac ad bc bd cd : List Ix)

def check (m : Nat) (lab : Labels) (cert : Cert) : Bool :=
  match cert with
  | .dead p => checkClosed m lab p
  | .fork a b c l n r =>
      decide (Triangle m a b c) &&
        (check m (merge lab a b) l &&
          (check m (merge lab b c) n && check m (merge lab a c) r))
  | .four a b c d ab ac ad bc bd cd =>
      checkClosed m (merge lab a b) ab &&
        (checkClosed m (merge lab a c) ac &&
         (checkClosed m (merge lab a d) ad &&
          (checkClosed m (merge lab b c) bc &&
           (checkClosed m (merge lab b d) bd && checkClosed m (merge lab c d) cd))))
termination_by structural cert

/-- Sound for all finite colour types; no completeness or proof of an external
    search program required. Every checked tree refutes at most three colours. -/
theorem certificate_sound {C : Type*} [Fintype C] {m : Nat} {f : Ix→C}
    (hC : Fintype.card C≤3) (hG : SixChecks m f) (cert : Cert) :
    ∀ lab, Compatible lab f → check m lab cert=true → False := by
  induction cert with
  | dead p =>
    intro lab h hc
    exact checked_path_contradiction hG h hc
  | fork a b c l n r ihl ihn ihr =>
    intro lab h hc
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨ht,hl,hn,hr⟩ := hc
    rcases hG.tri a b c ht with he|he|he
    · exact ihl _ (merge_sound h he) hl
    · exact ihn _ (merge_sound h he) hn
    · exact ihr _ (merge_sound h he) hr
  | four a b c d ab ac ad bc bd cd =>
    intro lab h hc
    simp only [check,Bool.and_eq_true] at hc
    obtain ⟨h01,h02,h03,h12,h13,h23⟩ := hc
    have h4 := four_distinct_card
      (checked_pair_ne (a:=a) (b:=b) hG h h01)
      (checked_pair_ne (a:=a) (b:=c) hG h h02)
      (checked_pair_ne (a:=a) (b:=d) hG h h03)
      (checked_pair_ne (a:=b) (b:=c) hG h h12)
      (checked_pair_ne (a:=b) (b:=d) hG h h13)
      (checked_pair_ne (a:=c) (b:=d) hG h h23)
    omega

theorem certificate_from_empty {C : Type*} [Fintype C] {m : Nat} {f : Ix→C}
    (hC : Fintype.card C≤3) (hG : SixChecks m f) (t : Cert)
    (ht : check m id t=true) : False :=
  certificate_sound hC hG t id (fun _ _ he => congrArg f he) ht

end FCSSWSix
