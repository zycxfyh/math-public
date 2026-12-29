import LovaszDenseRowCheck
namespace LovaszMin.DenseColour
open LovaszDenseWitness

def chosenList (w:Nat):List EdgeId :=
  (List.finRange 18).filter (fun i=>w.testBit i.val)

def endpoints (E:EdgeId→Edge) (w:Nat):List V :=
  (chosenList w).flatMap (fun i=>[(E i).left,(E i).right])

def fastCoverage (E:EdgeId→Edge) (roots:I→V) (w:Nat):Bool :=
  decide ((chosenList w).length=6 ∧ (endpoints E w).Nodup ∧ roots (rootIndex w)∉endpoints E w)

def fastCheck (E:EdgeId→Edge) (roots:I→V) (w:Nat):Bool :=
  fastCoverage E roots w && decide (reason E w)

theorem chosenList_mem (w:Nat)(i:EdgeId):i∈chosenList w↔i∈chosen w:=by simp [chosenList,chosen]

theorem chosenList_nodup (w:Nat):(chosenList w).Nodup:=(finRange_nodup 18).filter _

theorem chosenList_toFinset (w:Nat):(chosenList w).toFinset=chosen w := by
  ext i
  exact List.mem_toFinset.trans (chosenList_mem w i)

theorem endpoint_count (E:EdgeId→Edge) (L:List EdgeId) (x:V)
    (hn:∀ i∈L,(E i).left≠(E i).right):
    (L.flatMap fun i=>[(E i).left,(E i).right]).count x=
      (L.filter fun i=>decide (incident E x i)).length := by
  induction L with
  | nil=>rfl
  | cons a t ih=>
    have ha:=hn a (by simp)
    have hh:=ih (fun i hi=>hn i (List.mem_cons_of_mem _ hi))
    simp only [List.flatMap_cons,List.count_append,List.filter_cons]
    rw [hh]
    by_cases h1:(E a).left=x
    · have h2:(E a).right≠x:=fun h=>ha (h1.trans h.symm)
      simp [incident,h1,h2]
      omega
    · by_cases h2:(E a).right=x
      · simp [incident,h1,h2]; omega
      · simp [incident,h1,h2]

theorem fastCoverage_sound (E:EdgeId→Edge) (roots:I→V) (w:Nat)
    (h:fastCoverage E roots w=true):coverage E roots w := by
  obtain ⟨hlen,hnd,hr⟩:=of_decide_eq_true h
  have hn (i:EdgeId)(hi:i∈chosenList w):(E i).left≠(E i).right:=by
    have hnd':(([(E i).left,(E i).right]:List V)).Nodup:=(List.nodup_flatMap.mp hnd).1 i hi
    simpa using hnd'
  have hLen:(endpoints E w).length=12:=by
    simp [endpoints,List.length_flatMap,hlen]
  have hcard:(endpoints E w).toFinset.card=12:=by rw [List.toFinset_card_of_nodup hnd,hLen]
  have hset:(endpoints E w).toFinset=(Finset.univ:Finset V).erase (roots (rootIndex w)):=by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun he=>hr (he ▸ List.mem_toFinset.mp hx),Finset.mem_univ _⟩
    · rw [hcard,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  refine ⟨?_,fun i hi=>hn i ((chosenList_mem w i).mpr hi),?_⟩
  · rw [←chosenList_toFinset,List.toFinset_card_of_nodup (chosenList_nodup w),hlen]
  · intro x
    have he:=endpoint_count E (chosenList w) x hn
    change (endpoints E w).count x=_ at he
    have hf:((chosen w).filter (incident E x)).card=
        ((chosenList w).filter (fun i=>decide (incident E x i))).length:=by
      have hh:((chosenList w).filter (fun i=>decide (incident E x i))).toFinset=(chosen w).filter (incident E x):=by
        ext i
        simp [chosenList_mem]
      rw [←hh,List.toFinset_card_of_nodup ((chosenList_nodup w).filter _)]
    rw [hf,←he]
    by_cases hx:x=roots (rootIndex w)
    · subst x
      simp [List.count_eq_zero.mpr hr]
    · have hm:x∈endpoints E w:=List.mem_toFinset.mp (by rw [hset];simp [hx])
      rw [List.nodup_iff_count_eq_one.mp hnd x hm,if_neg hx]

theorem fastCheck_sound (E:EdgeId→Edge) (roots:I→V) (w:Nat)
    (h:fastCheck E roots w=true):LovaszDenseWitness.check E roots w=true := by
  simp only [fastCheck,Bool.and_eq_true] at h
  exact decide_eq_true ⟨fastCoverage_sound _ _ _ h.1,of_decide_eq_true h.2⟩

def fastRows : List Row → List Nat → Bool
  | [],[]=>true
  | r::rs,w::ws=>fastCheck (edgeAt r) r.roots w && fastRows rs ws
  | _,_=>false

theorem fastRows_sound (rs:List Row)(ws:List Nat)(h:fastRows rs ws=true):checkRows rs ws=true := by
  induction rs generalizing ws with
  | nil=>cases ws <;> simpa [fastRows,checkRows] using h
  | cons a t ih=>
    cases ws with
    | nil=>simp [fastRows] at h
    | cons w u=>
      simp only [fastRows,Bool.and_eq_true] at h
      simp only [checkRows,Bool.and_eq_true]
      exact ⟨fastCheck_sound _ _ _ h.1,ih u h.2⟩

#print axioms fastCoverage_sound
#print axioms fastCheck_sound
#print axioms fastRows_sound
end LovaszMin.DenseColour
