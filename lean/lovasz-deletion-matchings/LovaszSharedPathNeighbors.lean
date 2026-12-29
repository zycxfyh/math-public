import LovaszBoundaryLift
import LovaszPathInterlaceGaps

namespace LovaszMin.BasisCatalog
open Classical ReducedIntervalMate
noncomputable section
variable {n m : Nat} {g:Graph n} {q:I→Fin n} {ms:I→Fin n→Fin n}
    (P:SharedPairPath q ms m) (hm:∀ i,Matching g (some (q i)) (ms i))
include hm

/-- All genuine path-step edges exist, in either orientation. -/
theorem path_step_actual (x y:Fin (2*m+1)) (h:pathStep x y) :
    g.adj (P.e x) (P.e y)=true := by
  rcases h with he|he
  · have hx : x.val<2*m := by omega
    have h := shared_path_edge P hm x.val hx
    change g.adj (P.e x) (P.e ⟨x.val+1,by omega⟩)=true at h
    rw [show (⟨x.val+1,by omega⟩ : Fin (2*m+1))=y from Fin.ext he] at h
    exact h
  · rw [g.symm]
    have hy:y.val<2*m := by omega
    have h := shared_path_edge P hm y.val hy
    change g.adj (P.e y) (P.e ⟨y.val+1,by omega⟩)=true at h
    rw [show (⟨y.val+1,by omega⟩ : Fin (2*m+1))=x from Fin.ext he] at h
    exact h

/-- Either original endpoint matching sends a path point to a
consecutive point, or fixes its own endpoint deletion. -/
theorem base_partner_on_path (i:I) (hi:i=1∨i=2) (x:Fin (2*m+1)) :
    ∃ y:Fin (2*m+1),ms i (P.e x)=P.e y ∧ (x=y∨pathStep x y) := by
  have forward (h:x.val<2*m) (hc:pathColor x.val=i) :
      ∃ y:Fin (2*m+1),ms i (P.e x)=P.e y∧pathStep x y := by
    let y:Fin (2*m+1):=⟨x.val+1,by omega⟩
    have hh:=P.follows x.val h
    rw [hc] at hh
    exact ⟨y,hh,Or.inl rfl⟩
  have backward (h:0<x.val) (hc:pathColor (x.val-1)=i) :
      ∃ y:Fin (2*m+1),ms i (P.e x)=P.e y∧pathStep x y := by
    let y:Fin (2*m+1):=⟨x.val-1,by omega⟩
    have hh:=P.follows (x.val-1) (by omega)
    rw [hc,show (⟨x.val-1+1,by omega⟩:Fin (2*m+1))=x from Fin.ext (by change x.val-1+1=x.val; omega)] at hh
    have he : ms i (P.e y)=P.e x := hh
    exact ⟨y,(congrArg (ms i) he).symm.trans (mate_involution (hm i) (P.e y)),Or.inr (by dsimp [y]; omega)⟩
  rcases hi with rfl|rfl
  · by_cases h:x.val%2=0
    · by_cases hx:x.val=2*m
      · have he:P.e x=q 1 := (congrArg P.e (Fin.ext hx)).trans P.finish
        exact ⟨x,((mate_fixed_iff (hm 1) _).mpr he),Or.inl rfl⟩
      · obtain ⟨y,hy,hs⟩:=forward (by omega) (by simp [pathColor,h])
        exact ⟨y,hy,Or.inr hs⟩
    · obtain ⟨y,hy,hs⟩:=backward (by omega) (by simp [pathColor,show (x.val-1)%2=0 by omega])
      exact ⟨y,hy,Or.inr hs⟩
  · by_cases h:x.val%2=0
    · by_cases hx:x.val=0
      · have he:P.e x=q 2 := (congrArg P.e (Fin.ext hx)).trans P.start
        exact ⟨x,((mate_fixed_iff (hm 2) _).mpr he),Or.inl rfl⟩
      · obtain ⟨y,hy,hs⟩:=backward (by omega) (by simp [pathColor,show (x.val-1)%2≠0 by omega])
        exact ⟨y,hy,Or.inr hs⟩
    · obtain ⟨y,hy,hs⟩:=forward (by omega) (by simp [pathColor,h])
      exact ⟨y,hy,Or.inr hs⟩

#print axioms path_step_actual
#print axioms base_partner_on_path
end
end LovaszMin.BasisCatalog
