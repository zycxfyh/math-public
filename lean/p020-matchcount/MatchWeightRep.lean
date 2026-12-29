import AuditDenseLeafFinal
namespace MatchingCount.WeightedLower
open DenseLeaf

def mergeRep {m : Nat} (g : Key m→Key m) (a b : Key m) (x : Key m) : Key m :=
  if g x=g b then g a else g x

def reps {m : Nat} (B : Finset (Key m)) : State m→Key m→Key m
  | [] => id
  | c::cs => if c.1∈B ∧ c.2∈B then mergeRep (reps B cs) c.1 c.2 else reps B cs

theorem merge_eq {m : Nat} (g : Key m→Key m) (a b x y : Key m)
    (h : g x=g y) : mergeRep g a b x=mergeRep g a b y := by
  simp [mergeRep,h]

theorem merge_ab {m : Nat} (g : Key m→Key m) (a b : Key m) :
    mergeRep g a b a=mergeRep g a b b := by
  by_cases h:g a=g b <;> simp [mergeRep,h]

theorem merge_same {m : Nat} (g : Key m→Key m) (a b : Key m) (h:g a=g b) :
    mergeRep g a b=g := by
  funext x
  by_cases hx:g x=g b <;> simp [mergeRep,h,hx]

theorem reps_edges {m : Nat} (B : Finset (Key m)) (cs : State m) :
    ∀ c∈cs, c.1∈B → c.2∈B → reps B cs c.1=reps B cs c.2 := by
  induction cs with
  | nil => simp
  | cons z zs ih =>
    intro c hc h1 h2
    rcases List.mem_cons.mp hc with rfl|hc
    · simp only [reps,h1,h2,and_self,if_true]
      exact merge_ab _ _ _
    · by_cases h:z.1∈B ∧ z.2∈B
      · simp only [reps,h,if_true]
        exact merge_eq _ _ _ _ _ (ih c hc h1 h2)
      · simpa [reps,h] using ih c hc h1 h2

def components {m : Nat} (B : Finset (Key m)) (cs : State m) : Nat :=
  (B.image (reps B cs)).card

theorem merge_image {m : Nat} (B : Finset (Key m)) (g : Key m→Key m)
    (a b : Key m) (ha : a∈B) (hne:g a≠g b) :
    B.image (mergeRep g a b) = (B.image g).erase (g b) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,hxy⟩:=Finset.mem_image.mp hy
    unfold mergeRep at hxy
    split_ifs at hxy with h
    · exact Finset.mem_erase.mpr ⟨fun H=>hne (hxy.trans H),Finset.mem_image.mpr ⟨a,ha,hxy⟩⟩
    · exact Finset.mem_erase.mpr ⟨fun H=>h (hxy.trans H),Finset.mem_image.mpr ⟨x,hx,hxy⟩⟩
  · intro hy
    obtain ⟨hne',hy'⟩:=Finset.mem_erase.mp hy
    obtain ⟨x,hx,hxy⟩:=Finset.mem_image.mp hy'
    have h:g x≠g b:=fun H=>hne' (hxy.symm.trans H)
    exact Finset.mem_image.mpr ⟨x,hx,by rw [mergeRep,if_neg h,hxy]⟩

theorem comp_step_diff {m : Nat} (B : Finset (Key m)) (cs : State m)
    (a b : Key m) (ha:a∈B) (hb:b∈B) (hne:reps B cs a≠reps B cs b) :
    components B ((a,b)::cs)+1=components B cs := by
  unfold components
  simp only [reps,ha,hb,and_self,if_true]
  rw [merge_image B (reps B cs) a b ha hne,
    Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨b,hb,rfl⟩)]
  have hp : 0<(B.image (reps B cs)).card := Finset.card_pos.mpr ⟨_,Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩
  omega

theorem comp_step_same {m : Nat} (B : Finset (Key m)) (cs : State m)
    (a b : Key m) (h:reps B cs a=reps B cs b) :
    components B ((a,b)::cs)=components B cs := by
  unfold components
  by_cases hm:a∈B ∧ b∈B
  · simp [reps,hm,merge_same _ _ _ h]
  · simp [reps,hm]

theorem comp_step_out {m : Nat} (B : Finset (Key m)) (cs : State m)
    (a b : Key m) (h:¬(a∈B ∧ b∈B)) :
    components B ((a,b)::cs)=components B cs := by simp [components,reps,h]

theorem comp_pos {m : Nat} (B : Finset (Key m)) (cs : State m) (h:B.Nonempty) :
    0<components B cs := by
  obtain ⟨x,hx⟩:=h
  exact Finset.card_pos.mpr ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩

def weight {m : Nat} (B : Finset (Key m)) (cs : State m) : Nat := 2^(components B cs-1)

theorem weight_diff {m : Nat} (B : Finset (Key m)) (cs : State m)
    (a b : Key m) (ha:a∈B) (hb:b∈B) (hne:reps B cs a≠reps B cs b) :
    2*weight B ((a,b)::cs)=weight B cs := by
  have H:=comp_step_diff B cs a b ha hb hne
  have hp:=comp_pos B ((a,b)::cs) ⟨a,ha⟩
  unfold weight
  have E:components B cs-1=(components B ((a,b)::cs)-1)+1:=by omega
  rw [E,pow_succ]
  omega

theorem weight_same {m : Nat} (B : Finset (Key m)) (cs : State m)
    (a b : Key m) (h:reps B cs a=reps B cs b) :
    weight B ((a,b)::cs)=weight B cs := by simp [weight,comp_step_same B cs a b h]

theorem weight_out {m : Nat} (B : Finset (Key m)) (cs : State m)
    (a b : Key m) (h:¬(a∈B ∧ b∈B)) :
    weight B ((a,b)::cs)=weight B cs := by simp [weight,comp_step_out B cs a b h]

def touched {m : Nat} : State m→Finset (Fin m)
  | [] => ∅
  | c::cs => if c.1=c.2 then touched cs else insert (pairOf c.1) (insert (pairOf c.2) (touched cs))

theorem fresh_rep {m : Nat} (B : Finset (Key m)) (cs : State m) (y : Key m)
    (hy : pairOf y∉touched cs) :
    reps B cs y=y ∧ ∀ x, reps B cs x=y → x=y := by
  induction cs with
  | nil => simp [reps]
  | cons c cs ih =>
    by_cases he:c.1=c.2
    · have htail:pairOf y∉touched cs:=by simpa [touched,he] using hy
      have H:=ih htail
      by_cases h:c.1∈B ∧ c.2∈B
      · simpa [reps,h,merge_same _ _ _ (congrArg (reps B cs) he)] using H
      · simpa [reps,h] using H
    · have htail:pairOf y∉touched cs:=by
        intro h; exact hy (by simp [touched,he,h])
      have H:=ih htail
      have hya:y≠c.1:=by
        intro h; subst y; exact hy (by simp [touched,he])
      have hyb:y≠c.2:=by
        intro h; subst y; exact hy (by simp [touched,he])
      have hga:reps B cs c.1≠y:=fun h=>hya (H.2 _ h).symm
      have hgb:reps B cs c.2≠y:=fun h=>hyb (H.2 _ h).symm
      by_cases h:c.1∈B ∧ c.2∈B
      · simp only [reps,h,if_true]
        constructor
        · simp [mergeRep,H.1,Ne.symm hgb]
        · intro x hx
          change (if reps B cs x=reps B cs c.2 then reps B cs c.1 else reps B cs x)=y at hx
          split_ifs at hx
          · exact False.elim (hga hx)
          · exact H.2 x hx
      · simpa [reps,h] using H

#print axioms comp_step_diff
#print axioms weight_diff
#print axioms fresh_rep
end MatchingCount.WeightedLower

