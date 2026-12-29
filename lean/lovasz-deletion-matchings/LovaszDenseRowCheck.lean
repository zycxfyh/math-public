import LovaszDenseCertificate
namespace LovaszMin.DenseColour
open LovaszDenseWitness

def checkRows : List Row → List Nat → Bool
  | [],[]=>true
  | r::rs,w::ws=>LovaszDenseWitness.check (edgeAt r) r.roots w && checkRows rs ws
  | _,_=>false

theorem checkRows_sound (rs:List Row) (ws:List Nat) (h:checkRows rs ws=true) :
    ∀ r∈rs,∃ w,LovaszDenseWitness.check (edgeAt r) r.roots w=true := by
  induction rs generalizing ws with
  | nil=>simp
  | cons a t ih=>
    cases ws with
    | nil=>simp [checkRows] at h
    | cons w u=>
      simp only [checkRows,Bool.and_eq_true] at h
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨w,h.1⟩
      · exact ih u h.2 r hr

def rootSlice (p:PatternIndex) (c:Option I) (start len:Nat):List Row :=
  (((rootChoices p c).drop start).take len).flatMap (rowsForRoots p c)

def PrefixGood (p:PatternIndex) (c:Option I) (n:Nat):Prop :=
  ∀ j, j<n→∀ (h:j<(rootChoices p c).length) r,
    r∈rowsForRoots p c (rootChoices p c)[j]→∃ w,LovaszDenseWitness.check (edgeAt r) r.roots w=true

theorem prefix_zero (p:PatternIndex) (c:Option I):PrefixGood p c 0 := by
  intro j hj
  omega

theorem prefix_step (p:PatternIndex) (c:Option I) (start len:Nat) (ws:List Nat)
    (hprev:PrefixGood p c start) (h:checkRows (rootSlice p c start len) ws=true):
    PrefixGood p c (start+len) := by
  intro j hj hj' r hr
  by_cases hbefore:j<start
  · exact hprev j hbefore hj' r hr
  · have hindex:j-start<(((rootChoices p c).drop start).take len).length:=by
      rw [List.length_take,List.length_drop]
      omega
    have he:(((rootChoices p c).drop start).take len)[j-start]=(rootChoices p c)[j]:=by
      rw [List.getElem_take,List.getElem_drop]
      congr
      omega
    have hm:(rootChoices p c)[j]∈((rootChoices p c).drop start).take len:=he ▸ List.getElem_mem hindex
    exact checkRows_sound _ _ h r (List.mem_flatMap.mpr ⟨_,hm,hr⟩)

theorem prefix_finish (p:PatternIndex) (c:Option I) (n:Nat)
    (hlen:(rootChoices p c).length≤n) (h:PrefixGood p c n):
    ∀ row∈rows p c,∃ w,LovaszDenseWitness.check (edgeAt row) row.roots w=true := by
  intro row hr
  obtain ⟨r,hr,hrow⟩:=List.mem_flatMap.mp hr
  obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hr
  exact h j (by omega) hj row hrow

#print axioms checkRows_sound
#print axioms prefix_step
#print axioms prefix_finish
end LovaszMin.DenseColour
