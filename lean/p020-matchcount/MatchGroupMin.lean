import MatchAnnotatedLift
namespace MatchingCount.SelectionLift
open RankTwo.AnnZero RankTwo.AnnZero.ExactCandidate FullPair

theorem scan_rep_cost {n:Nat} (p:Fin n→Fin n) (a:Fin n) (xs:List (Fin n)) :
    repCost p (scanSmall a xs)=xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => by_cases h:p a<p b <;> simp [scanSmall,repCost,h,ih]

theorem scan_rep_spec {n:Nat} (p:Fin n→Fin n) (a:Fin n) (xs:List (Fin n)) :
    repEval p (scanSmall a xs)∈a::xs ∧
      ∀ x∈a::xs,p (repEval p (scanSmall a xs))≤p x := by
  induction xs generalizing a with
  | nil => simp [scanSmall,repEval]
  | cons b bs ih =>
    by_cases h:p a<p b
    · have H:=ih a
      simp only [scanSmall,repEval,h,ite_true]
      refine ⟨?_,?_⟩
      · rcases List.mem_cons.mp H.1 with he|hm
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
      · intro x hx
        rcases List.mem_cons.mp hx with he|hm
        · subst x;exact H.2 a (by simp)
        · rcases List.mem_cons.mp hm with he|hm
          · subst x;exact (H.2 a (by simp)).trans (le_of_lt h)
          · exact H.2 x (List.mem_cons_of_mem _ hm)
    · have H:=ih b
      simp only [scanSmall,repEval,h,ite_false]
      refine ⟨List.mem_cons_of_mem _ H.1,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with he|hm
      · subst x;exact (H.2 b (by simp)).trans (le_of_not_gt h)
      · exact H.2 x hm

def groupMin {n:Nat} (z:Fin n) (B:Finset (Fin n)) : SmallTree n :=
  match listed B with
  | [] => .leaf z
  | a::xs => scanSmall a xs

theorem groupMin_cost {n:Nat} (p:Fin n→Fin n) (z:Fin n) (B:Finset (Fin n)) :
    repCost p (groupMin z B)=B.card-1 := by
  have H:=listed_length B
  unfold groupMin
  split
  · simp_all [repCost] <;> omega
  · simp_all [scan_rep_cost]
    omega

theorem groupMin_spec {n:Nat} (p:Fin n→Fin n) (z:Fin n) (B:Finset (Fin n))
    (hB:B.Nonempty) :
    repEval p (groupMin z B)∈B ∧ ∀ x∈B,p (repEval p (groupMin z B))≤p x := by
  unfold groupMin
  split
  · rename_i h
    obtain ⟨x,hx⟩:=hB
    have hh: x∈listed B:=(listed_mem B x).mpr hx
    rw [h] at hh
    simp at hh
  · rename_i a xs he
    have H:=scan_rep_spec p a xs
    refine ⟨(listed_mem B _).mp (by rw [he];exact H.1),?_⟩
    intro x hx
    apply H.2 x
    rw [←he]
    exact (listed_mem B x).mpr hx

def collectData {g n:Nat} (p:Fin n→Fin n) (z:Fin n) (B:Fin g→Finset (Fin n)) :
    List (Fin g)→(Fin g→Fin n)→(Fin g→Fin n)
  | [], a => a
  | j::js,a => collectData p z B js (Function.update a j (repEval p (groupMin z (B j))))

def collectTree {g n:Nat} (z:Fin n) (B:Fin g→Finset (Fin n))
    (K:(Fin g→Fin n)→SmallTree n) :
    List (Fin g)→(Fin g→Fin n)→SmallTree n
  | [],a => K a
  | j::js,a => bindSmall (fun v=>collectTree z B K js (Function.update a j v)) (groupMin z (B j))

theorem collect_eval {g n:Nat} (p:Fin n→Fin n) (z:Fin n) (B:Fin g→Finset (Fin n))
    (K:(Fin g→Fin n)→SmallTree n) (js:List (Fin g)) (a:Fin g→Fin n) :
    repEval p (collectTree z B K js a)=repEval p (K (collectData p z B js a)) := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih => simp [collectTree,collectData,bindSmall_eval,ih]

theorem collect_cost {g n:Nat} (p:Fin n→Fin n) (z:Fin n) (B:Fin g→Finset (Fin n))
    (K:(Fin g→Fin n)→SmallTree n) (js:List (Fin g)) (a:Fin g→Fin n) :
    repCost p (collectTree z B K js a)=(js.map fun j=>(B j).card-1).sum+
      repCost p (K (collectData p z B js a)) := by
  induction js generalizing a with
  | nil => simp [collectTree,collectData]
  | cons j js ih => simp [collectTree,collectData,bindSmall_cost,groupMin_cost,ih];omega

theorem collectData_mem {g n:Nat} (p:Fin n→Fin n) (z:Fin n) (B:Fin g→Finset (Fin n))
    (js:List (Fin g)) (a:Fin g→Fin n) (i:Fin g) (hi:i∈js) :
    collectData p z B js a i=repEval p (groupMin z (B i)) := by
  induction js generalizing a with
  | nil => contradiction
  | cons j js ih =>
    by_cases h:i∈js
    · exact ih _ h
    · have hij:i=j:=(List.mem_cons.mp hi).resolve_right h
      subst i
      -- updates to other indices cannot change this value
      have H : ∀ (ls:List (Fin g)) (f:Fin g→Fin n), j∉ls →
          collectData p z B ls f j=f j := by
        intro ls
        induction ls with
        | nil => intro f _;rfl
        | cons l ls ih =>
          intro f hnot
          have hn:j≠l:=fun he=>hnot (List.mem_cons.mpr (Or.inl he))
          have hls:j∉ls:=fun he=>hnot (List.mem_cons_of_mem _ he)
          simp [collectData,ih _ hls,Function.update_of_ne hn]
      simp [collectData,H _ _ h]

#print axioms groupMin_spec
#print axioms collect_eval
#print axioms collect_cost
#print axioms collectData_mem
end MatchingCount.SelectionLift

