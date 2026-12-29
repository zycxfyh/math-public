import WildRamseyDeletionComposeFinal
import WildRamseyUniversalAudit

namespace WildRamseyDeletionComposeAudit
open Classical Filter Topology WildRamseyOrderedBlocks WildRamseyRootedStrip
open WildRamseySameColour WildRamseyOriginalDensity WildRamseyTwoLayer
open WildRamseyLeafAttachment WildRamseyLeafTransfer WildRamseyLeafLimit
open WildRamseyUniversalStrip WildRamseyUniversalAmalgam WildRamseyUniversalAudit
open WildRamseyDeletionCompose
noncomputable section

variable {X Y Z : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- The exact structural construction is transported by native graph
isomorphism, including its universal-role frontier. -/
theorem amalgam_iso (H:SimpleGraph Z) (G:SimpleGraph Y) (K:SimpleGraph X) (e:G≃g K)
    {S U:Finset Y} (h:Amalgam H G S U) :
    Amalgam H K (S.image e) (U.image e) := by
  have im (f:Z→Y) : (imageAll f).image e=imageAll (e∘f) := by
    simp [imageAll,Finset.image_image]
  have roles (f:Z→Y) : (roleSet H f).image e=roleSet H (e∘f) := by
    simp [roleSet,Finset.image_image]
  have extra (f:Z→Y) (r:Z) : (extras f r).image e=extras (e∘f) r := by
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨hne,hmem⟩:=Finset.mem_erase.mp hx
      rw [extras,←im]
      exact Finset.mem_erase.mpr ⟨fun h=>hne (e.injective h),Finset.mem_image.mpr ⟨x,hmem,rfl⟩⟩
    · intro hy
      rw [extras,←im] at hy
      obtain ⟨hne,hy⟩:=Finset.mem_erase.mp hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨x,Finset.mem_erase.mpr ⟨fun h=>hne (congrArg e h),hx⟩,rfl⟩
  have block (f:Z→Y) (hf:Block H G f) : Block H K (e∘f) :=
    ⟨e.injective.comp hf.1,fun a b=>(e.map_adj_iff).trans (hf.2 a b)⟩
  induction h with
  | base f hf => rw [im,roles];exact Amalgam.base _ (block f hf)
  | @attach S U f r hp hb hr hroot hd hcross ih =>
    have hd' : Disjoint (S.image e) (extras (e∘f) r) := by
      rw [←extra]
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,ha,ea⟩:=Finset.mem_image.mp hx
      obtain ⟨b,hb,eb⟩:=Finset.mem_image.mp hy
      have eq:a=b:=e.injective (ea.trans eb.symm)
      exact Finset.disjoint_left.mp hd ha (eq.symm ▸ hb)
    have hcross' : ∀x∈S.image e,∀y∈extras (e∘f) r,K.Adj x y→x=(e∘f) r := by
      intro x hx y hy he
      rw [←extra] at hy
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨b,hb',rfl⟩:=Finset.mem_image.mp hy
      exact congrArg e (hcross a ha b hb' (e.map_adj_iff.mp he))
    have hrt : (e∘f) r∈U.image e := Finset.mem_image.mpr ⟨f r,hroot,rfl⟩
    have H' := Amalgam.attach (e∘f) r ih (block f hb) hr hrt hd' hcross'
    rw [Finset.image_union,Finset.image_union,extra,roles]
    exact H'

abbrev MixedV := Fin 10 ⊕ Unit
def core : Finset MixedV := Finset.univ.image Sum.inl

def mixedGraph (bad:Bool) : SimpleGraph MixedV where
  Adj x y := match x,y with
    | .inl a,.inl b => chain.Adj a b
    | .inl a,.inr _ => a=0∨(bad=true∧a=1)
    | .inr _,.inl a => a=0∨(bad=true∧a=1)
    | .inr _,.inr _ => False
  symm := ⟨by intro x y;cases x <;> cases y <;> first | exact chain.adj_symm | exact id⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl x => exact chain.irrefl
    | inr x => exact id⟩

def coreIso (bad:Bool) : chain≃g (mixedGraph bad).induce (core:Set MixedV) := by
  let f : Fin 10→(core:Set MixedV) := fun a=>⟨Sum.inl a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  have inj : Function.Injective f := fun _ _ h=>Sum.inl.inj (congrArg Subtype.val h)
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨a,_,h⟩ := Finset.mem_image.mp x.property
    exact ⟨a,Subtype.ext h⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,by intro a b;exact Iff.rfl⟩

def mixedRoles (bad:Bool) : Finset (core:Set MixedV) := U.image (coreIso bad)
theorem mixed_amalgam (bad:Bool) : Amalgam diamond ((mixedGraph bad).induce (core:Set MixedV))
    Finset.univ (mixedRoles bad) := by
  have h := amalgam_iso diamond chain _ (coreIso bad) chain_amalgam
  have hu : (Finset.univ : Finset (Fin 10)).image (coreIso bad)=Finset.univ := by
    ext v
    obtain ⟨x,hx⟩:=(coreIso bad).surjective v
    exact ⟨fun _=>Finset.mem_univ _,fun _=>Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩⟩
  rw [hu] at h
  exact h

theorem extra_not_core : (Sum.inr () : MixedV)∉core := by simp [core]
theorem extra_all : insert (Sum.inr () : MixedV) core=Finset.univ := by
  ext v
  cases v <;> simp [core]

theorem mixed_leaf : LeafTail (mixedGraph false) core Finset.univ := by
  rw [←extra_all]
  refine LeafTail.attach LeafTail.base extra_not_core ?_
  intro x hx y hy hax hay
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hy
  change a=0∨(false=true∧a=1) at hax
  change b=0∨(false=true∧b=1) at hay
  simp_all

theorem mixed_bad_leaf : ¬LeafTail (mixedGraph true) core Finset.univ := by
  rw [←extra_all]
  apply one_extra_negative _ _ _ extra_not_core (Sum.inl 0) (Sum.inl 1)
  · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
  · decide
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl,rfl⟩

theorem mixed_budget : amalgamLeafBudget diamond (mixedGraph false) core=27 := by
  have he := Fintype.card_congr (coreIso false).toEquiv
  simp at he
  simp [amalgamLeafBudget,←he]

/-- Positive genuine two-stage consumer: three diamond copies then one
new leaf. Neither a pure amalgam nor a zero-leaf control is substituted. -/
theorem mixed_same_colour (n:ℕ) :
    R diamond n ≤ R (mixedGraph false) n ∧
    R (mixedGraph false) n ≤ (2*((n+1)*27)+1)*(R diamond n-1)+1 := by
  have h:=amalgam_leaf_R_bound_native diamond (mixedGraph false) core mixed_leaf
    (by simp) ⟨0,diamond_u0⟩ (mixedRoles false) (mixed_amalgam false) n
  rwa [mixed_budget] at h

theorem mixed_original_pointwise :
    Tendsto (fun n=>Real.log (W (mixedGraph false) (n+1):ℝ)/
      Real.log (R (mixedGraph false) (n+1):ℝ)) atTop (𝓝 1) :=
  apex_amalgam_leaf_pointwise diamond (mixedGraph false) core mixed_leaf
    (by simp) ⟨0,diamond_u0⟩ (mixedRoles false) (mixed_amalgam false) 0
    diamond_apex (by simp) diamond_nonbipartite diamond_immune

-- Negative guard: if either outgoing budget is zero, the strict gain
-- need not hold. Equality occurs exactly in this explicit instance.
theorem zero_budget_control : ¬ (2*(2*(0+3))+1 < (2*(2*0)+1)*(2*(2*3)+1):Prop) := by decide

#check amalgam_leaf_R_bound_native
#check apex_amalgam_leaf_pointwise
#check mixed_original_pointwise
#print axioms amalgam_iso
#print axioms compose_deletions
#print axioms amalgam_leaf_R_bound_native
#print axioms apex_amalgam_leaf_pointwise
#print axioms additive_factor_strict
#print axioms mixed_leaf
#print axioms mixed_bad_leaf
#print axioms mixed_same_colour
#print axioms mixed_original_pointwise
#print axioms zero_budget_control
end
end WildRamseyDeletionComposeAudit
