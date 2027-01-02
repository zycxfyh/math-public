/- Finite source bridge consuming the actual 3/4/5/6 asymmetric cycle
   exclusion theorems. The one finite predecessor orbit is a standard
   pigeonhole proof; no new graph framework or repeated old proof. -/
import FCSSWSixGraph
import Mathlib.Data.Nat.Find -- already in the exact accepted SSW6 object closure

namespace FCSSWSeven
open FCSSWStrictCycle

variable {V C : Type*} {G : Digraph V} {c : V→V→C}

-- A finite predecessor orbit; recursive on the number of applications.
def follow (f : V→V) (x : V) : Nat→V
  | 0 => x
  | n+1 => f (follow f x n)

theorem follow_add (f : V→V) (x : V) (a b : Nat) :
    follow f (follow f x a) b = follow f x (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ]
    change f (follow f (follow f x a) b) = f (follow f x (a+b))
    exact congrArg f ih

theorem follow_period_of_equal (f : V→V) (x : V) {a b : Nat}
    (hab : a<b) (he : follow f x a=follow f x b) :
    follow f (follow f x a) (b-a)=follow f x a := by
  rw [follow_add,show a+(b-a)=b by omega,←he]

theorem exists_positive_period [Fintype V] [Nonempty V] (f : V→V) :
    ∃ k : Nat, 0<k ∧ ∃ x, follow f x k=x := by
  classical
  let x : V := Classical.choice (inferInstance : Nonempty V)
  let u : Fin (Fintype.card V+1)→V := fun i => follow f x i.val
  have hn : ¬ Function.Injective u := by
    intro h
    have hc := Fintype.card_le_of_injective u h
    rw [Fintype.card_fin] at hc
    omega
  have hrep : ∃ i j : Fin (Fintype.card V+1), i≠j ∧ u i=u j := by
    by_contra h
    apply hn
    intro a b hab
    by_contra hne
    exact h ⟨a,b,hne,hab⟩
  obtain ⟨i,j,hne,he⟩ := hrep
  have hval : i.val≠j.val := fun h => hne (Fin.ext h)
  have he' : follow f x i.val=follow f x j.val := he
  by_cases hlt : i.val<j.val
  · exact ⟨j.val-i.val,by omega,follow f x i.val,
      follow_period_of_equal f x hlt he'⟩
  · have hlt' : j.val<i.val := by omega
    exact ⟨i.val-j.val,by omega,follow f x j.val,
      follow_period_of_equal f x hlt' he'.symm⟩

/-- No monosource ⇒ finite simple cycle of actual strict arcs. The
    predecessor map's least positive period is minimized over all vertices,
    so no repeated index inside that period is possible. -/
theorem no_source_has_strict_cycle [Fintype V] [Nonempty V] [Nonempty C]
    (hT : TournamentLiteral G)
    (hNone : ¬∃ x, ∀ y, MonoReachable G c x y) :
    ∃ d : Nat, d+2≤Fintype.card V ∧
      ∃ v : Fin (d+2)→V, Function.Injective v ∧
        ∀ i, StrictArc G c (v i) (v (i+1)) := by
  classical
  have hmiss : ∀ x, ∃ y, ¬ MonoReachable G c x y := fun x =>
    Classical.not_forall.mp (fun h => hNone ⟨x,h⟩)
  let f : V→V := fun x => Classical.choose (hmiss x)
  have hf : ∀ x, ¬ MonoReachable G c x (f x) :=
    fun x => Classical.choose_spec (hmiss x)
  have hs : ∀ x, StrictArc G c (f x) x := by
    intro x
    have hne : f x≠x := by
      intro he
      apply hf x
      rw [he]
      exact ⟨Classical.choice (inferInstance : Nonempty C),Relation.ReflTransGen.refl⟩
    exact ⟨(hT.2 _ _ hne).mpr (fun h => hf x (arc_mono h)),hf x⟩
  let ex := exists_positive_period f
  let k := Nat.find ex
  have hk : 0<k ∧ ∃ y, follow f y k=y := Nat.find_spec ex
  obtain ⟨hpos,y,hy⟩ := hk
  have hTwo : 2≤k := by
    by_contra hn
    have hOne : k=1 := by omega
    have he : f y=y := by simpa only [hOne,follow] using hy
    have hloop := (hs y).1
    rw [he] at hloop
    exact hT.1 y hloop
  have injIndex : ∀ a b : Nat, a<k → b<k → follow f y a=follow f y b → a=b := by
    intro a b ha hb he
    by_contra hne
    by_cases hlt : a<b
    · have hper := follow_period_of_equal f y hlt he
      have hm : k≤b-a := Nat.find_min' ex ⟨by omega,follow f y a,hper⟩
      omega
    · have hgt : b<a := by omega
      have hper := follow_period_of_equal f y hgt he.symm
      have hm : k≤a-b := Nat.find_min' ex ⟨by omega,follow f y b,hper⟩
      omega
  let d := k-2
  have hd : d+2=k := by dsimp only [d]; omega
  let v : Fin (d+2)→V := fun i => follow f y (d+1-i.val)
  have hv : Function.Injective v := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    have he' : follow f y (d+1-i.val)=follow f y (d+1-j.val) := he
    have ee := injIndex _ _ (by omega) (by omega) he'
    exact Fin.ext (by omega)
  have hcycle : ∀ i, StrictArc G c (v i) (v (i+1)) := by
    intro i
    have hi := i.isLt
    have hval : (i+1).val=(i.val+1)%(d+2) := by
      rw [Fin.val_add,Fin.val_one]
    change StrictArc G c (follow f y (d+1-i.val)) (follow f y (d+1-(i+1).val))
    by_cases hb : i.val+1<d+2
    · have hstep : d+1-i.val=(d+1-(i+1).val)+1 := by
        rw [hval,Nat.mod_eq_of_lt hb]
        omega
      rw [hstep]
      exact hs (follow f y (d+1-(i+1).val))
    · have h0 : (i+1).val=0 := by
        rw [hval,show i.val+1=d+2 by omega,Nat.mod_self]
      have h1 : d+1-i.val=0 := by omega
      rw [h0,h1,Nat.sub_zero]
      have ht := hs (follow f y (d+1))
      have hh : f (follow f y (d+1))=y := by
        change follow f y (d+2)=y
        rwa [hd]
      rw [hh] at ht
      exact ht
  have hcard := Fintype.card_le_of_injective v hv
  rw [Fintype.card_fin] at hcard
  exact ⟨d,hcard,v,hv,hcycle⟩

theorem no_short_strict_cycle {d : Nat} (hd : d+2≤6)
    (c3 : V→V→Fin 3) (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c3)
    (v : Fin (d+2)→V) (hinj : Function.Injective v)
    (hs : ∀ i, StrictArc G c3 (v i) (v (i+1))) : False := by
  have hne {i j : Fin (d+2)} (h : i≠j) : v i≠v j :=
    fun e => h (hinj e)
  have casesD : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases casesD with rfl|rfl|rfl|rfl|rfl
  · have h0 : StrictArc G c3 (v 0) (v 1) := hs 0
    have h1 : StrictArc G c3 (v 1) (v 0) := hs 1
    exact strict_asymmetric h0 h1
  · exact no_three_cycle hNR (hne (by decide : (0:Fin 3)≠1))
      (hne (by decide : (1:Fin 3)≠2)) (hne (by decide : (2:Fin 3)≠0))
      (hs 0) (hs 1) (hs 2)
  · exact no_four_cycle hT hNR (v 0) (v 1) (v 2) (v 3)
      ⟨hne (by decide : (0:Fin 4)≠1),hne (by decide : (1:Fin 4)≠2),
       hne (by decide : (2:Fin 4)≠3),hne (by decide : (3:Fin 4)≠0),
       hne (by decide : (0:Fin 4)≠2),hne (by decide : (1:Fin 4)≠3)⟩
      (hs 0) (hs 1) (hs 2) (hs 3)
  · exact no_asym_five_fin_three hT c3 hNR v hinj
      (fun i => (asymmetric_iff_strict hT).mpr (hs i))
  · exact FCSSWSix.no_strict_six_of_at_most_three (by decide) hT hNR v hinj hs

/-- New consumer of the actual short-cycle exclusions, used to establish
    internal monochromatic reachability in proper seven-cycle intervals. -/
theorem small_tournament_source [Fintype V] [Nonempty V] (hcard : Fintype.card V≤6)
    (c3 : V→V→Fin 3) (hT : TournamentLiteral G)
    (hNR : ¬ HasRainbowTriangle G c3) : ∃ x, ∀ y, MonoReachable G c3 x y := by
  classical
  by_contra hNo
  obtain ⟨d,hd,v,hinj,hs⟩ := no_source_has_strict_cycle hT hNo
  exact no_short_strict_cycle (by omega) c3 hT hNR v hinj hs

end FCSSWSeven
