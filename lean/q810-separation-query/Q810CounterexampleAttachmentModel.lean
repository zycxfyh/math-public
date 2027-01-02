import Q810FullCounterexampleStatement

namespace Q810.Counterexample
open SimpleGraph Finset

noncomputable def blockOf {n : ℕ} (x : Label n) : Fin 4 :=
  match (labelEquiv n).symm x with
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => 3
  | Sum.inr j => if j=0 then 1 else 2

noncomputable def rootLabel {n : ℕ} (Y : CoverData n) (i : Fin 4) : Label n :=
  if i=0 then leftLabel Y.root
  else if i=1 then midB n
  else if i=2 then midC n
  else rightLabel Y.root

@[simp] theorem block_left {n : ℕ} (x : Fin n) : blockOf (leftLabel x)=0 := by
  simp [blockOf,leftLabel]
@[simp] theorem block_right {n : ℕ} (x : Fin n) : blockOf (rightLabel x)=3 := by
  simp [blockOf,rightLabel]
@[simp] theorem block_b (n : ℕ) : blockOf (midB n)=1 := by
  simp [blockOf,midB]
@[simp] theorem block_c (n : ℕ) : blockOf (midC n)=2 := by
  simp [blockOf,midC]
@[simp] theorem block_root {n : ℕ} (Y : CoverData n) (i : Fin 4) :
    blockOf (rootLabel Y i)=i := by
  have hi:i=0∨i=1∨i=2∨i=3:=by omega
  rcases hi with rfl|rfl|rfl|rfl <;> simp [rootLabel]

theorem leftLabel_inj (n : ℕ) : Function.Injective (@leftLabel n) := by
  intro x y h
  have h':(Sum.inl (Sum.inl x):Carrier n)=Sum.inl (Sum.inl y):=
    (labelEquiv n).injective h
  exact Sum.inl.inj (Sum.inl.inj h')
theorem rightLabel_inj (n : ℕ) : Function.Injective (@rightLabel n) := by
  intro x y h
  have h':(Sum.inl (Sum.inr x):Carrier n)=Sum.inl (Sum.inr y):=
    (labelEquiv n).injective h
  exact Sum.inr.inj (Sum.inl.inj h')
theorem rootLabel_inj {n : ℕ} (Y : CoverData n) : Function.Injective (rootLabel Y) := by
  intro i j h
  have hh:=congrArg (@blockOf n) h
  simpa using hh

theorem attachments_adj_block {n : ℕ} (Y : CoverData n) {x y : Label n}
    (h : (attachments Y).Adj x y) : blockOf x=blockOf y := by
  rw [attachments,SimpleGraph.sup_adj] at h
  rcases h with h|h
  · obtain ⟨_,u,v,_,rfl,rfl⟩:=
      (SimpleGraph.map_adj' leftLabel Y.G x y).mp h
    simp
  · obtain ⟨_,u,v,_,rfl,rfl⟩:=
      (SimpleGraph.map_adj' rightLabel Y.G x y).mp h
    simp

theorem attachments_sameComp_block {n : ℕ} (Y : CoverData n)
    {S : Finset (Label n)} {x y : Label n}
    (h : sameComp (attachments Y) S x y) : blockOf x=blockOf y := by
  obtain ⟨hx,hy,h⟩:=h
  obtain ⟨p⟩:=h
  have adjBlock {a b : (S:Set (Label n))}
      (h : ((attachments Y).induce (S:Set (Label n))).Adj a b) :
      blockOf a.val=blockOf b.val:= attachments_adj_block Y h
  have walkBlock {a b : (S:Set (Label n))}
      (w : ((attachments Y).induce (S:Set (Label n))).Walk a b) :
      blockOf a.val=blockOf b.val:=by
    induction w with
    | nil => rfl
    | cons ha w ih => exact (adjBlock ha).trans ih
  exact walkBlock p

noncomputable def coreKeep {n : ℕ} (Y : CoverData n) (S : Finset (Label n)) :
    Finset (Fin 4) :=
  Finset.univ.filter (fun i=>rootLabel Y i∈S)

@[simp] theorem mem_coreKeep {n : ℕ} (Y : CoverData n) (S : Finset (Label n)) (i : Fin 4) :
    i∈coreKeep Y S ↔ rootLabel Y i∈S := by simp [coreKeep]

noncomputable def liftedCore {n : ℕ} (Y : CoverData n) (Q : SimpleGraph (Fin 4)) :
    SimpleGraph (Label n) :=
  attachments Y ⊔ Q.map (rootLabel Y)

def portReach {n : ℕ} (Y : CoverData n) (Q : SimpleGraph (Fin 4))
    (S : Finset (Label n)) (x y : Label n) : Prop :=
  sameComp (attachments Y) S x (rootLabel Y (blockOf x)) ∧
  sameComp (attachments Y) S y (rootLabel Y (blockOf y)) ∧
  sameComp Q (coreKeep Y S) (blockOf x) (blockOf y)

def liftedReachRel {n : ℕ} (Y : CoverData n) (Q : SimpleGraph (Fin 4))
    (S : Finset (Label n)) (x y : Label n) : Prop :=
  sameComp (attachments Y) S x y ∨ portReach Y Q S x y

theorem attachRel_refl {V : Type*} {K : SimpleGraph V} {S : Finset V}
    {x : V} (hx:x∈S) : sameComp K S x x:=⟨hx,hx,SimpleGraph.Reachable.refl _⟩
theorem attachRel_symm {V : Type*} {K : SimpleGraph V} {S : Finset V}
    {x y : V} (h:sameComp K S x y) : sameComp K S y x:=by
  obtain ⟨hx,hy,hr⟩:=h
  exact ⟨hy,hx,hr.symm⟩
theorem attachRel_trans {V : Type*} {K : SimpleGraph V} {S : Finset V}
    {x y z : V} (h:sameComp K S x y) (h':sameComp K S y z) :
    sameComp K S x z:=by
  obtain ⟨hx,hy,hr⟩:=h
  obtain ⟨hy',hz,hr'⟩:=h'
  exact ⟨hx,hz,hr.trans hr'⟩
theorem attachRel_edge {V : Type*} {K : SimpleGraph V} {S : Finset V}
    {x y : V} (hx:x∈S) (hy:y∈S) (h:K.Adj x y) : sameComp K S x y :=
  ⟨hx,hy,SimpleGraph.Adj.reachable (G:=K.induce (S:Set V)) h⟩
theorem attachRel_mono {V : Type*} {K L : SimpleGraph V} {S : Finset V}
    {x y : V} (hle:K≤L) (h:sameComp K S x y) : sameComp L S x y:=by
  obtain ⟨hx,hy,hr⟩:=h
  exact ⟨hx,hy,hr.mono (fun _ _ h=>hle h)⟩

theorem liftedReachRel_trans {n : ℕ} (Y : CoverData n) (Q : SimpleGraph (Fin 4))
    (S : Finset (Label n)) {x y z : Label n}
    (h:liftedReachRel Y Q S x y) (h':liftedReachRel Y Q S y z) :
    liftedReachRel Y Q S x z:=by
  rcases h with hi|⟨hx,hy,hc⟩ <;> rcases h' with hi'|⟨hy',hz,hc'⟩
  · exact Or.inl (attachRel_trans hi hi')
  · have he:=attachments_sameComp_block Y hi
    refine Or.inr ⟨?_,hz,?_⟩
    · rw [he]
      exact attachRel_trans hi hy'
    · rw [he]
      exact hc'
  · have he:=attachments_sameComp_block Y hi'
    refine Or.inr ⟨hx,?_,?_⟩
    · rw [←he]
      exact attachRel_trans (attachRel_symm hi') hy
    · rw [←he]
      exact hc
  · exact Or.inr ⟨hx,hz,attachRel_trans hc hc'⟩

theorem liftedReachRel_adj {n : ℕ} (Y : CoverData n) (Q : SimpleGraph (Fin 4))
    (S : Finset (Label n)) {x y : Label n} (hx:x∈S) (hy:y∈S)
    (h:(liftedCore Y Q).Adj x y) : liftedReachRel Y Q S x y:=by
  rw [liftedCore,SimpleGraph.sup_adj] at h
  rcases h with ha|hc
  · exact Or.inl (attachRel_edge hx hy ha)
  · obtain ⟨_,i,j,hij,rfl,rfl⟩:=
      (SimpleGraph.map_adj' (rootLabel Y) Q x y).mp hc
    apply Or.inr
    unfold portReach
    simp only [block_root]
    exact ⟨attachRel_refl hx,attachRel_refl hy,
      attachRel_edge ((mem_coreKeep Y S i).mpr hx) ((mem_coreKeep Y S j).mpr hy) hij⟩

theorem lifted_core_comp_iff {n : ℕ} (Y : CoverData n) (Q : SimpleGraph (Fin 4))
    (S : Finset (Label n)) (x y : Label n) :
    sameComp (liftedCore Y Q) S x y ↔ liftedReachRel Y Q S x y := by
  constructor
  · intro h
    obtain ⟨hx,hy,hr⟩:=h
    have stepRel {a b : (S:Set (Label n))}
        (h : ((liftedCore Y Q).induce (S:Set (Label n))).Adj a b) :
        liftedReachRel Y Q S a.val b.val:=
      liftedReachRel_adj Y Q S a.property b.property h
    have reachRel {a b : (S:Set (Label n))}
        (h : ((liftedCore Y Q).induce (S:Set (Label n))).Reachable a b) :
        liftedReachRel Y Q S a.val b.val:=by
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact Or.inl (attachRel_refl a.property)
      | tail _ he ih =>
        exact liftedReachRel_trans Y Q S ih (stepRel he)
    exact reachRel hr
  · intro h
    rcases h with ha|⟨hx,hy,hc⟩
    · exact attachRel_mono le_sup_left ha
    · obtain ⟨hi,hj,hr⟩:=hc
      have hri:rootLabel Y (blockOf x)∈S:=(mem_coreKeep Y S _).mp hi
      have hrj:rootLabel Y (blockOf y)∈S:=(mem_coreKeep Y S _).mp hj
      let f : Q.induce (coreKeep Y S:Set (Fin 4)) →g
          (liftedCore Y Q).induce (S:Set (Label n)) :=
        {toFun:=fun a=>⟨rootLabel Y a.val,(mem_coreKeep Y S a.val).mp a.property⟩
         map_rel':=fun {a b} hab=>by
           change (liftedCore Y Q).Adj (rootLabel Y a.val) (rootLabel Y b.val)
           rw [liftedCore,SimpleGraph.sup_adj]
           apply Or.inr
           exact (SimpleGraph.map_adj' (rootLabel Y) Q _ _).mpr
             ⟨fun he=>hab.ne (Subtype.ext (rootLabel_inj Y he)),a.val,b.val,hab,rfl,rfl⟩}
      have hmid:sameComp (liftedCore Y Q) S
          (rootLabel Y (blockOf x)) (rootLabel Y (blockOf y)) :=
        ⟨hri,hrj,SimpleGraph.Reachable.map f hr⟩
      exact attachRel_trans (attachRel_mono le_sup_left hx)
        (attachRel_trans hmid (attachRel_symm (attachRel_mono le_sup_left hy)))

/-- Within a single attachment, connectivity is independent of core. -/
theorem lifted_same_block {n : ℕ} (Y : CoverData n) (Q : SimpleGraph (Fin 4))
    (S : Finset (Label n)) {x y : Label n} (he:blockOf x=blockOf y) :
    sameComp (liftedCore Y Q) S x y ↔ sameComp (attachments Y) S x y := by
  rw [lifted_core_comp_iff]
  constructor
  · rintro (h|⟨hx,hy,_⟩)
    · exact h
    · rw [←he] at hy
      exact attachRel_trans hx (attachRel_symm hy)
  · exact Or.inl

/-- Across different blocks only the two rooted components and actual
retained core reachability matter. -/
theorem lifted_cross_block {n : ℕ} (Y : CoverData n) (Q : SimpleGraph (Fin 4))
    (S : Finset (Label n)) {x y : Label n} (hne:blockOf x≠blockOf y) :
    sameComp (liftedCore Y Q) S x y ↔ portReach Y Q S x y := by
  rw [lifted_core_comp_iff]
  constructor
  · rintro (h|h)
    · exact (hne (attachments_sameComp_block Y h)).elim
    · exact h
  · exact Or.inr

#print axioms block_root
#print axioms attachments_sameComp_block
#print axioms liftedReachRel_trans
#print axioms lifted_core_comp_iff
#print axioms lifted_same_block
#print axioms lifted_cross_block
end Q810.Counterexample
