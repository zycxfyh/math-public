import LovaszFourNineThreeUniqueResidual

/- The exact residual cycle when two different matchings agree on
   two forced pairs. No graph search; four-point cycle obtained by
   composing the two native involutions. -/
namespace LovaszMin.FourNineThreeUniqueCycle
open FourNineReduction FourNineCNF FourNineUnique FourNineThreeUniqueSizes FourNineThreeUniqueResidual
open Classical
noncomputable section

structure Cycle (D : Finset W9) (m n : W9→W9) where
  x : W9
  y : W9
  z : W9
  w : W9
  xny : x≠y
  xnz : x≠z
  xnw : x≠w
  ynz : y≠z
  ynw : y≠w
  znw : z≠w
  all : D={x,y,z,w}
  mxy : m x=y
  nxz : n x=z
  mzw : m z=w
  nyw : n y=w

theorem residual_cycle {g : Graph 9} {ms : Test→W9→W9} {i : Test}
    (hm : Matching g (fixed9 i) (ms i)) {p : W9→W9}
    (hp : Matching g (fixed9 i) p) (hne : p≠ms i)
    (hc : (forceEdges g ms i).card=2) :
    Nonempty (Cycle (Diff (ms i) p) (ms i) p) := by
  let m := ms i
  let D := Diff m p
  have hD := (exact_residual_four hm hp hne hc).1
  obtain ⟨x,hx⟩ : ∃x,m x≠p x := by
    by_contra! h
    exact hne (funext (fun v=>(h v).symm))
  let y := m x
  let z := p x
  let w := m z
  have hi : ∀v,m (m v)=v := BasisCatalog.mate_involution hm
  have hj := BasisCatalog.mate_involution hp
  have hr : x≠root9 i := by
    intro he
    subst x
    exact hx ((hm.1 _ rfl).trans (hp.1 _ rfl).symm)
  have xny : x≠y := (matching_noFixed hm (fun h=>hr (Option.some.inj h).symm)).symm
  have xnz : x≠z := (matching_noFixed hp (fun h=>hr (Option.some.inj h).symm)).symm
  have ynz : y≠z := hx
  have zne : z≠root9 i := fun he=>(hp.2 x (fun h=>hr (Option.some.inj h).symm)).1 (congrArg some he.symm)
  have znw : z≠w := (matching_noFixed hm (fun h=>zne (Option.some.inj h).symm)).symm
  have xnw : x≠w := by
    intro he
    have hh := congrArg m he
    change m x=m (m z) at hh
    rw [hi] at hh
    exact ynz hh
  have ynw : y≠w := by
    intro he
    have hh := congrArg m he
    change m (m x)=m (m z) at hh
    rw [hi,hi] at hh
    exact xnz hh
  have hxD : x∈D := diff_mem.mpr hx
  have hyD : y∈D := diff_closed_left hm hp hxD
  have hzD : z∈D := diff_closed_right hm hp hxD
  have hwD : w∈D := diff_closed_left hm hp hzD
  let S : Finset W9 := {x,y,z,w}
  have hsub : S⊆D := by
    intro v hv
    have hv' : v=x∨v=y∨v=z∨v=w := by simpa [S] using hv
    rcases hv' with rfl|rfl|rfl|rfl <;> assumption
  have hs : S.card=4 := by simp [S,xny,xnz,xnw,ynz,ynw,znw]
  have he : S=D := Finset.eq_of_subset_of_card_le hsub (by rw [hs];exact le_of_eq hD)
  have hpy : p y∈D := diff_closed_right hm hp hyD
  rw [←he] at hpy
  have hcases : p y=x∨p y=y∨p y=z∨p y=w := by simpa [S] using hpy
  have hyr : y≠root9 i :=
    fun he=>(hm.2 x (fun h=>hr (Option.some.inj h).symm)).1 (congrArg some he.symm)
  have hnyx : p y≠x := by
    intro he
    have hh := congrArg p he
    rw [hj] at hh
    exact ynz hh
  have hnyy := matching_noFixed hp (fun h=>hyr (Option.some.inj h).symm)
  have hnyz : p y≠z := by
    intro he
    have hh := congrArg p he
    change p (p y)=p (p x) at hh
    rw [hj,hj] at hh
    exact xny hh.symm
  have hnyw : p y=w := by tauto
  exact ⟨⟨x,y,z,w,xny,xnz,xnw,ynz,ynw,znw,he.symm,rfl,rfl,rfl,hnyw⟩⟩

def Consecutive (a b : W9) : Prop := a.val+1=b.val∨b.val+1=a.val

theorem parity_not_consecutive {a b : W9} (he : a.val%2=b.val%2) :
    ¬Consecutive a b := by
  unfold Consecutive
  omega

theorem at_least_two_same_parity {a b c d : W9}
    (hab:a≠b) (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (hcd:c≠d)
    (h1 : a.val%2≠b.val%2→Consecutive a b)
    (h2 : b.val%2≠c.val%2→Consecutive b c)
    (h3 : c.val%2≠d.val%2→Consecutive c d)
    (h4 : d.val%2≠a.val%2→Consecutive d a) :
    let p := a.val%2=b.val%2
    let q := b.val%2=c.val%2
    let r := c.val%2=d.val%2
    let s := d.val%2=a.val%2
    (p∧q)∨(p∧r)∨(p∧s)∨(q∧r)∨(q∧s)∨(r∧s) := by
  have hva : a.val≠b.val := fun h=>hab (Fin.ext h)
  have hvb : a.val≠c.val := fun h=>hac (Fin.ext h)
  have hvc : a.val≠d.val := fun h=>had (Fin.ext h)
  have hvd : b.val≠c.val := fun h=>hbc (Fin.ext h)
  have hve : b.val≠d.val := fun h=>hbd (Fin.ext h)
  have hvf : c.val≠d.val := fun h=>hcd (Fin.ext h)
  dsimp only
  by_contra hn
  by_cases hp : a.val%2=b.val%2
  · have hq : b.val%2≠c.val%2 := fun h=>hn (Or.inl ⟨hp,h⟩)
    have hr : c.val%2≠d.val%2 := fun h=>hn (Or.inr (Or.inl ⟨hp,h⟩))
    have hs : d.val%2≠a.val%2 := fun h=>hn (Or.inr (Or.inr (Or.inl ⟨hp,h⟩)))
    omega
  by_cases hq : b.val%2=c.val%2
  · have hr : c.val%2≠d.val%2 := fun h=>hn (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq,h⟩))))
    have hs : d.val%2≠a.val%2 := fun h=>hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq,h⟩)))))
    omega
  by_cases hr : c.val%2=d.val%2
  · have hs : d.val%2≠a.val%2 := fun h=>hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hr,h⟩)))))
    omega
  by_cases hs : d.val%2=a.val%2
  · omega
  have h1' := h1 hp
  have h2' := h2 hq
  have h3' := h3 hr
  have h4' := h4 hs
  unfold Consecutive at h1' h2' h3' h4'
  omega

#print axioms residual_cycle
#print axioms at_least_two_same_parity
end
end LovaszMin.FourNineThreeUniqueCycle
