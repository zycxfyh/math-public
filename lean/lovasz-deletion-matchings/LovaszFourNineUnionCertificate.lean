import LovaszFourNineUnionSemantics

namespace LovaszMin.FourNineUnionCertificate
open FourNineCNF FourNineReduction FourNineUnionTable FourNinePairProfiles FourNineUnionSemantics
open Classical
noncomputable section

theorem edgeIn_congr {n : Nat} {a b : Selection} (h : ∀ i : Test,i.val<n→a i=b i)
    (u v : W9) : edgeIn n a u v=edgeIn n b u v := by
  have hi : edgeIn n a u v=true ↔ edgeIn n b u v=true := by
    rw [edgeIn_iff,edgeIn_iff]
    constructor <;> rintro ⟨hne,i,hi,hm⟩
    · exact ⟨hne,i,hi,by simpa [h i hi] using hm⟩
    · exact ⟨hne,i,hi,by simpa [←h i hi] using hm⟩
  cases ha : edgeIn n a u v <;> cases hb : edgeIn n b u v <;> simp_all

theorem fits_congr {n : Nat} {a b : Selection} (h : ∀ i : Test,i.val<n→a i=b i)
    (i : Test) (k : Index) : fits n a i k=fits n b i k := by
  simp only [fits]
  congr 1
  funext v
  split
  · rfl
  · exact edgeIn_congr h v (mt i k v)

theorem prefDegree_congr {n : Nat} {a b : Selection} (h : ∀ i : Test,i.val<n→a i=b i)
    (u : W9) : prefDegree n a u=prefDegree n b u := by
  unfold prefDegree
  congr 1
  funext v
  exact edgeIn_congr h u v

theorem check_congr {n : Nat} {a b : Selection} (h : ∀ i : Test,i.val<n→a i=b i)
    (r : Reject) : FourNineUnionSemantics.check n a r=FourNineUnionSemantics.check n b r := by
  cases r with
  | alt i k =>
    by_cases hn:i.val<n
    · simp [FourNineUnionSemantics.check,h i hn,fits_congr h]
    · simp [FourNineUnionSemantics.check,hn]
  | degree u =>
    by_cases hn:n=3
    · subst n
      simp [FourNineUnionSemantics.check,prefDegree_congr h]
    · by_cases hn':n=4
      · subst n
        simp [FourNineUnionSemantics.check,prefDegree_congr h]
      · simp [FourNineUnionSemantics.check,hn,hn']
  | fourth k u v =>
    by_cases hn:n=4
    · subst n
      have he : a=b := funext (fun i=>h i i.isLt)
      rw [he]
    · simp [FourNineUnionSemantics.check,hn]

inductive TripleCert where
  | early (r : Reject)
  | completions (rows : Array Reject)

inductive SecondCert where
  | early (r : Reject)
  | triples (rows : Array TripleCert)

def fourthCheck (a b c : Index) (rows : Array Reject) : Bool :=
  decide (rows.size=105) && (List.finRange 105).all (fun d=>
    FourNineUnionSemantics.check 4 (selected a b c d) (rows.getD d.val (.degree 0)))

def tripleCheck (a b c : Index) : TripleCert→Bool
  | .early r => FourNineUnionSemantics.check 3 (selected a b c 0) r
  | .completions rows => fourthCheck a b c rows

def secondCheck (a b : Index) : SecondCert→Bool
  | .early r => FourNineUnionSemantics.check 2 (selected a b 0 0) r
  | .triples rows => decide (rows.size=105) &&
      (List.finRange 105).all (fun c=>tripleCheck a b c (rows.getD c.val (.early (.degree 0))))

theorem fourth_sound {a b c : Index} {rows : Array Reject} (h : fourthCheck a b c rows=true)
    (d : Index) : ∃ n r,FourNineUnionSemantics.check n (selected a b c d) r=true := by
  refine ⟨4,rows.getD d.val (.degree 0),?_⟩
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 d (List.mem_finRange d)

theorem triple_sound {a b c : Index} {t : TripleCert} (h : tripleCheck a b c t=true)
    (d : Index) : ∃ n r,FourNineUnionSemantics.check n (selected a b c d) r=true := by
  cases t with
  | early r =>
    refine ⟨3,r,?_⟩
    have he : FourNineUnionSemantics.check 3 (selected a b c 0) r=FourNineUnionSemantics.check 3 (selected a b c d) r :=
      check_congr (by
        intro i hi
        have hn : i≠3 := fun e=>by subst i;omega
        unfold selected
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rename_i h0 h1 h2
              have h0' : i.val≠0 := fun e=>h0 (Fin.ext e)
              have h1' : i.val≠1 := fun e=>h1 (Fin.ext e)
              have h2' : i.val≠2 := fun e=>h2 (Fin.ext e)
              have h3 : i=3 := by apply Fin.ext;omega
              exact False.elim (hn h3)) r
    exact he ▸ h
  | completions rows => exact fourth_sound h d

theorem second_sound {a b : Index} {t : SecondCert} (h : secondCheck a b t=true)
    (c d : Index) : ∃ n r,FourNineUnionSemantics.check n (selected a b c d) r=true := by
  cases t with
  | early r =>
    refine ⟨2,r,?_⟩
    have he : FourNineUnionSemantics.check 2 (selected a b 0 0) r=FourNineUnionSemantics.check 2 (selected a b c d) r :=
      check_congr (by
        intro i hi
        unfold selected
        split
        · rfl
        · split
          · rfl
          · rename_i h0 h1
            have h0' : i.val≠0 := fun e=>h0 (Fin.ext e)
            have h1' : i.val≠1 := fun e=>h1 (Fin.ext e)
            omega) r
    exact he ▸ h
  | triples rows =>
    exact triple_sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 c (List.mem_finRange c)) d

#print axioms check_congr
#print axioms second_sound
end
end LovaszMin.FourNineUnionCertificate
