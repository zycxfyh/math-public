import ConnectedSixPartition
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin

namespace ConnectedSix
universe u
variable {A B E : Type u}
variable (L : A × Fin 3 ≃ E) (R : B × Fin 3 ≃ E)

noncomputable def reorder {X : Type u} (d : X → Fin 3) : X × Fin 3 ≃ X × Fin 3 where
  toFun x := (x.1,Equiv.swap 0 (d x.1) x.2)
  invFun x := (x.1,Equiv.swap 0 (d x.1) x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

theorem reorder_fst {X : Type u} (d : X → Fin 3) (x : X × Fin 3) :
    (reorder d x).1=x.1 := rfl

theorem reorder_zero {X : Type u} (d : X → Fin 3) (x : X) :
    reorder d (x,0)=(x,d x) := by simp [reorder]

theorem zero_iff_exists {X : Type u} (T : X×Fin 3 ≃ E) (e : E) :
    (T.symm e).2=0 ↔ ∃ a, T (a,0)=e := by
  constructor
  · intro h
    use (T.symm e).1
    have he : ((T.symm e).1, (0 : Fin 3)) = T.symm e := Prod.ext rfl h.symm
    rw [he,T.apply_symm_apply]
  · rintro ⟨a,rfl⟩
    simp

theorem align_incidence [Fintype A] [Fintype B] :
    ∃ (dL : A → Fin 3) (dR : B → Fin 3),
      Aligned ((reorder dL).trans L) ((reorder dR).trans R) := by
  classical
  let n (a : A) : Finset B := Finset.univ.image (fun i : Fin 3 => (R.symm (L (a,i))).1)
  have hHall (s : Finset A) : s.card ≤ (s.biUnion n).card := by
    let m : s × Fin 3 → {b : B // b ∈ s.biUnion n} × Fin 3 :=
      fun x => (⟨(R.symm (L (x.1.val,x.2))).1, by
                    apply Finset.mem_biUnion.mpr
                    exact ⟨x.1.val,x.1.property,Finset.mem_image.mpr ⟨x.2,Finset.mem_univ _,rfl⟩⟩⟩,
                  (R.symm (L (x.1.val,x.2))).2)
    have hm : Function.Injective m := by
      intro x y he
      have h1 := congrArg (fun z => z.1.val) he
      have h2 := congrArg Prod.snd he
      have h3 : R.symm (L (x.1.val,x.2)) = R.symm (L (y.1.val,y.2)) := Prod.ext h1 h2
      have h4 := L.injective (R.symm.injective h3)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h4)) (congrArg (fun z : A × Fin 3 => z.2) h4)
    have hs := Fintype.card_le_of_injective m hm
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at hs
    omega
  obtain ⟨f,hf,hn⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' n).mp hHall
  have hc := Fintype.card_congr (L.trans R.symm)
  simp only [Fintype.card_prod,Fintype.card_fin] at hc
  have hAB : Fintype.card A = Fintype.card B := by omega
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hAB⟩
  let F : A ≃ B := Equiv.ofBijective f hbij
  have hex (a : A) : ∃ i : Fin 3, (R.symm (L (a,i))).1 = F a := by
    simpa [n,F] using hn a
  choose dL hdL using hex
  let dR (b : B) := (R.symm (L (F.symm b,dL (F.symm b)))).2
  have hr (a : A) : R (F a,dR (F a)) = L (a,dL a) := by
    apply R.symm.injective
    rw [R.symm_apply_apply]
    apply Prod.ext
    · exact (hdL a).symm
    · simp [dR]
  refine ⟨dL,dR,?_⟩
  intro e
  rw [zero_iff_exists,zero_iff_exists]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨F a,?_⟩
    simpa [Equiv.trans_apply,reorder_zero,hr] using ha
  · rintro ⟨b,hb⟩
    refine ⟨F.symm b,?_⟩
    have he := hr (F.symm b)
    simp only [F.apply_symm_apply] at he
    simpa [Equiv.trans_apply,reorder_zero,←he] using hb

noncomputable def incidence {X : Type u} [Fintype E]
    (f : E → X) [DecidableEq X] (hf : ∀ x, Fintype.card {e : E // f e=x}=3) :
    X × Fin 3 ≃ E :=
  (Equiv.sigmaEquivProd X (Fin 3)).symm.trans
    ((Equiv.sigmaCongrRight (fun x => (Fintype.equivFinOfCardEq (hf x)).symm)).trans
      (Equiv.sigmaFiberEquiv f))

theorem incidence_fiber {X : Type u} [Fintype E] [DecidableEq X]
    (f : E → X) (hf : ∀ x, Fintype.card {e : E // f e=x}=3) (x : X × Fin 3) :
    f (incidence f hf x)=x.1 := by
  exact ((Fintype.equivFinOfCardEq (hf x.1)).symm x.2).property

theorem aligned_slots [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B]
    (l : E → A) (r : E → B)
    (hL : ∀ a, Fintype.card {e : E // l e=a}=3)
    (hR : ∀ b, Fintype.card {e : E // r e=b}=3) :
    ∃ (L : A×Fin 3 ≃ E) (R : B×Fin 3 ≃ E),
      (∀ x, l (L x)=x.1) ∧ (∀ x, r (R x)=x.1) ∧ Aligned L R := by
  obtain ⟨dL,dR,h⟩ := align_incidence (incidence l hL) (incidence r hR)
  refine ⟨(reorder dL).trans (incidence l hL),(reorder dR).trans (incidence r hR),?_,?_,h⟩
  · intro x; exact incidence_fiber l hL _
  · intro x; exact incidence_fiber r hR _

-- #print axioms align_incidence
-- #print axioms aligned_slots
end ConnectedSix
