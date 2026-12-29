import LovaszExactFiveInverseGeometry
namespace LovaszMin.ExactFiveGrowth
open Classical BasisCatalog FourSmallGeneral FourGenericContractionGeometry
noncomputable section

/-- Three center slots and three slots for each of four outer labels:
the latter are the old outer vertex, optional midpoint and optional
root leaf. Only active slots are vertices of a realization. -/
abbrev Slot := Fin 3 ⊕ (Fin 4 × Fin 3)
def center (j : Fin 3) : Slot := Sum.inl j
def outer (i : Fin 4) : Slot := Sum.inr (i,0)
def middle (i : Fin 4) : Slot := Sum.inr (i,1)
def tip (i : Fin 4) : Slot := Sum.inr (i,2)

structure Config where
  pair : Fin 4 → Fin 4
  pair_inv : ∀ i, pair (pair i)=i
  pair_free : ∀ i,pair i≠i
  arm : Fin 4→Bool
  split : Bool
  side : Fin 4→Bool

def Active (C:Config) : Slot→Prop
  | .inl j => j=0 ∨ C.split=true
  | .inr (i,j) => j=0 ∨ C.arm i=true

def rootRole (C:Config) (i:Fin 4) := if C.arm i then tip i else outer i
def centerRole (C:Config) (i:Fin 4) : Fin 3 := if C.split then (if C.side i then 0 else 2) else 0

def directed (C:Config) : Slot→Slot→Prop
  | .inl j,.inl k => C.split=true ∧ ((j=0∧k=1)∨(j=1∧k=2))
  | .inl j,.inr (i,k) => j=centerRole C i ∧ k=0
  | .inr (i,j),.inr (x,k) =>
      (j=0∧k=0∧C.pair i=x) ∨
      (i=x∧C.arm i=true∧((j=0∧k=1)∨(j=1∧k=2)))
  | .inr _, .inl _ => False

def ModelEdge (C:Config) (s t:Slot) : Prop := directed C s t ∨ directed C t s

def modelDegree (C:Config) : Slot→Nat
  | .inl j => if C.split then (if j=1 then 2 else 3) else 4
  | .inr (i,j) => if j=0 then (if C.arm i then 3 else 2) else (if j=1 then 2 else 1)

structure Realization {n : Nat} (g : Graph n) (q:Fin 4→Fin n) (C:Config) where
  loc : Slot → Fin n
  active_inj : ∀ s t, Active C s → Active C t → loc s=loc t → s=t
  complete : ∀ v, ∃ s, Active C s ∧ loc s=v
  edges : ∀ s t, Active C s → Active C t → (g.adj (loc s) (loc t)=true ↔ ModelEdge C s t)
  roots : ∀ i, loc (rootRole C i)=q i
  degrees : ∀ s,Active C s→degree g (loc s)=modelDegree C s

theorem root_active (C:Config) (i:Fin 4) : Active C (rootRole C i) := by
  cases h:C.arm i <;> simp [rootRole,h,tip,outer,Active]

theorem root_role_inj (C:Config) : Function.Injective (rootRole C) := by
  intro i j h
  cases hi:C.arm i <;> cases hj:C.arm j <;>
    simp [rootRole,hi,hj,tip,outer] at h <;> exact h

theorem realized_root_inj {n : Nat} {g : Graph n} {q:Fin 4→Fin n} {C:Config}
    (R:Realization g q C) : Function.Injective q := by
  intro i j h
  apply root_role_inj C
  exact R.active_inj _ _ (root_active C i) (root_active C j)
    ((R.roots i).trans (h.trans (R.roots j).symm))

theorem seed_realization {g : Graph 5} {q:Fin 4→Fin 5} (B:BowtieSeed g q)
    (hv : degree g B.center=4) (hd : ∀ w,w≠B.center→degree g w=2) :
    ∃ C:Config, (∀ i,C.arm i=false) ∧ C.split=false ∧ Nonempty (Realization g q C) := by
  have hq (i:Fin 4) : q i≠B.center := fun h=>B.center_unmarked
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
  have hex (i:Fin 4) : ∃ j,q j=B.mate (q i) :=
    Finset.mem_image.mp (B.outer_marked _ (B.mate_noncenter _ (hq i))) |>.imp
      (fun j hj=>hj.2)
  let p := fun i=> Classical.choose (hex i)
  have hp (i:Fin 4) : q (p i)=B.mate (q i) := Classical.choose_spec (hex i)
  let C : Config := ⟨p,fun i=> B.root_inj (by rw [hp,hp,B.mate_inv _ (hq i)]),
    fun i h=>B.mate_not_self _ (hq i) ((hp i).symm.trans (congrArg q h)),
    fun _=>false,false,fun _=>false⟩
  let loc : Slot→Fin 5 := fun s=>match s with
    | .inl _=>B.center
    | .inr (i,_)=>q i
  have active (s : Slot) : Active C s ↔ (s=center 0 ∨ ∃ i,s=outer i) := by
    rcases s with j|⟨i,j⟩ <;> simp [Active,C,center,outer]
  have inj : ∀ s t, Active C s → Active C t → loc s=loc t → s=t := by
    intro s t hs ht he
    rcases (active s).mp hs with rfl|⟨i,rfl⟩ <;> rcases (active t).mp ht with rfl|⟨j,rfl⟩
    · rfl
    · exact False.elim (hq j he.symm)
    · exact False.elim (hq i he)
    · have hh : i=j := B.root_inj he
      subst j;rfl
  have comp : ∀ v,∃ s,Active C s∧loc s=v := by
    intro v
    by_cases h:v=B.center
    · exact ⟨center 0,(active _).mpr (Or.inl rfl),h.symm⟩
    · obtain ⟨i,_,he⟩ := Finset.mem_image.mp (B.outer_marked _ h)
      exact ⟨outer i,(active _).mpr (Or.inr ⟨i,rfl⟩),he⟩
  have ed : ∀ s t,Active C s → Active C t → (g.adj (loc s) (loc t)=true ↔ ModelEdge C s t) := by
    intro s t hs ht
    rcases (active s).mp hs with rfl|⟨i,rfl⟩ <;> rcases (active t).mp ht with rfl|⟨j,rfl⟩
    · simp [loc,center,ModelEdge,directed,C,g.loopless]
    · simp [loc,center,outer,ModelEdge,directed,C,centerRole,B.center_edges _ (hq j)]
    · simp [loc,center,outer,ModelEdge,directed,C,centerRole,g.symm (q i) B.center,B.center_edges _ (hq i)]
    · change g.adj (q i) (q j)=true ↔ _
      rw [B.outer_edges _ (hq i)]
      have h1 : q j=B.mate (q i) ↔ p i=j := by rw [←hp];exact ⟨fun h=>(B.root_inj h).symm,fun h=>congrArg q h.symm⟩
      have h2 : p j=i ↔ p i=j := by
        constructor
        · intro h;have e:=C.pair_inv j;change p (p j)=j at e;simpa [h] using e
        · intro h;have e:=C.pair_inv i;change p (p i)=i at e;simpa [h] using e
      simp [ModelEdge,directed,C,outer,hq j,h1,h2]
  refine ⟨C,fun _=>rfl,rfl,⟨⟨loc,inj,comp,ed,fun _=>rfl,?_⟩⟩⟩
  intro s hs
  rcases (active s).mp hs with rfl|⟨i,rfl⟩
  · exact hv
  · exact hd _ (hq i)

#print axioms root_active
#print axioms realized_root_inj
#print axioms seed_realization
end
end LovaszMin.ExactFiveGrowth
