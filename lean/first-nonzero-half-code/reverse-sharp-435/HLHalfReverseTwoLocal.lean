import HLOrbitFiber

/- UNCOMPILED 4.35 candidate. The hypothesis preserves edges in ONE direction
   only; it does not identify the two graphs or assume inverse edge preservation. -/
namespace HLHalf.ReverseTwoLocal
open HLHalf HLHalf.Fiber
abbrev ZPair := Int × Int
abbrev NPair := Nat × Nat

def zneg (p:ZPair):ZPair:=(-p.1,-p.2)
def ZOrbit (p q:ZPair):Prop:=p=q ∨ p=zneg q
def zd (p q:ZPair):Int:=min (pairDist p q) (pairDist p (zneg q))
def ZNear (p q:ZPair):Prop:=zd p q=1
def nd (p q:NPair):Int:=
  ab ((p.1:Int)-(q.1:Int))+ab ((p.2:Int)-(q.2:Int))
def NNear (p q:NPair):Prop:=nd p q=1
instance (p q:ZPair):Decidable (ZOrbit p q):=by unfold ZOrbit; infer_instance
instance (p q:NPair):Decidable (NNear p q):=by unfold NNear; infer_instance

abbrev O:ZPair:=(0,0)
abbrev A:ZPair:=(1,0)
abbrev B:ZPair:=(0,1)
abbrev Cp:ZPair:=(1,1)
abbrev Cm:ZPair:=(1,-1)
abbrev N0:NPair:=(0,0)
abbrev NX:NPair:=(1,0)
abbrev NY:NPair:=(0,1)
abbrev NC:NPair:=(1,1)

theorem zneg_twice (p:ZPair):zneg (zneg p)=p:=by
  rcases p with ⟨a,b⟩
  simp [zneg]
theorem zorbit_refl (p:ZPair):ZOrbit p p:=Or.inl rfl
theorem zorbit_symm {p q:ZPair}(h:ZOrbit p q):ZOrbit q p:=by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h,zneg_twice])
theorem zorbit_trans {p q r:ZPair}(h:ZOrbit p q)(k:ZOrbit q r):ZOrbit p r:=by
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl (h.trans k)
  · exact Or.inr (h.trans k)
  · exact Or.inr (by rw [h,k])
  · exact Or.inl (by rw [h,k,zneg_twice])
theorem zd_nonneg (p q:ZPair):0≤zd p q:=by
  unfold zd pairDist
  have h1:=ab_nonneg (p.1-q.1)
  have h2:=ab_nonneg (p.2-q.2)
  have h3:=ab_nonneg (p.1-(zneg q).1)
  have h4:=ab_nonneg (p.2-(zneg q).2)
  omega
theorem zd_zero_orbit (p q:ZPair)(h:zd p q=0):ZOrbit p q:=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [zd,pairDist,zneg,Prod.fst,Prod.snd,ab,max_def,min_def] at h
  simp only [ZOrbit,zneg,Prod.fst,Prod.snd,Prod.mk.injEq]
  omega
theorem znear_right {p q r:ZPair}(h:ZNear p q)(k:ZOrbit q r):ZNear p r:=by
  rcases k with k|k
  · rwa [←k]
  · rw [k] at h
    simp only [ZNear,zd,zneg_twice] at h ⊢
    omega

theorem pair_step (p q:ZPair)(h:pairDist p q=1):
    p=(q.1+1,q.2) ∨ p=(q.1-1,q.2) ∨ p=(q.1,q.2+1) ∨ p=(q.1,q.2-1):=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [pairDist,ab,Prod.fst,Prod.snd] at h
  simp only [Prod.fst,Prod.snd,Prod.mk.injEq]
  omega

theorem near_step (p q:ZPair)(h:ZNear p q):
    ZOrbit p (q.1+1,q.2) ∨ ZOrbit p (q.1-1,q.2) ∨
    ZOrbit p (q.1,q.2+1) ∨ ZOrbit p (q.1,q.2-1):=by
  have h':pairDist p q=1 ∨ pairDist p (zneg q)=1:=by
    change min (pairDist p q) (pairDist p (zneg q))=1 at h
    omega
  rcases h' with h'|h'
  · rcases pair_step p q h' with h'|h'|h'|h'
    · exact Or.inl (Or.inl h')
    · exact Or.inr (Or.inl (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases q with ⟨a,b⟩
    rcases pair_step p (zneg (a,b)) h' with h'|h'|h'|h'
    · right; left; right
      rw [h']; apply Prod.ext <;> simp [zneg] <;> omega
    · left; right
      rw [h']; apply Prod.ext <;> simp [zneg] <;> omega
    · right; right; right; right
      rw [h']; apply Prod.ext <;> simp [zneg] <;> omega
    · right; right; left; right
      rw [h']; apply Prod.ext <;> simp [zneg] <;> omega

-- Factor the finite neighbor calculations through a single unit-step lemma.
theorem zero_neighbors (p:ZPair)(h:ZNear p O):ZOrbit p A ∨ ZOrbit p B:=by
  have hs:=near_step p O h
  rcases p with ⟨x,y⟩
  simp only [ZOrbit,zneg,Prod.fst,Prod.snd,Prod.mk.injEq] at hs ⊢
  omega
theorem axes_common (p:ZPair)(ha:ZNear p A)(hb:ZNear p B):
    ZOrbit p O ∨ ZOrbit p Cp ∨ ZOrbit p Cm:=by
  have ha':=near_step p A ha
  have hb':=near_step p B hb
  rcases p with ⟨x,y⟩
  simp only [ZOrbit,zneg,Prod.fst,Prod.snd,Prod.mk.injEq] at ha' hb' ⊢
  omega
theorem plus_neighbors (p:ZPair)(h:ZNear p Cp):
    ZOrbit p A ∨ ZOrbit p B ∨ ZOrbit p (2,1) ∨ ZOrbit p (1,2):=by
  have hs:=near_step p Cp h
  rcases p with ⟨x,y⟩
  simp only [ZOrbit,zneg,Prod.fst,Prod.snd,Prod.mk.injEq] at hs ⊢
  omega
theorem minus_neighbors (p:ZPair)(h:ZNear p Cm):
    ZOrbit p A ∨ ZOrbit p B ∨ ZOrbit p (2,-1) ∨ ZOrbit p (1,-2):=by
  have hs:=near_step p Cm h
  rcases p with ⟨x,y⟩
  simp only [ZOrbit,zneg,Prod.fst,Prod.snd,Prod.mk.injEq] at hs ⊢
  omega
theorem diagonals_common (p:ZPair)(ha:ZNear p Cp)(hb:ZNear p Cm):
    ZOrbit p A ∨ ZOrbit p B:=by
  have ha':=near_step p Cp ha
  have hb':=near_step p Cm hb
  rcases p with ⟨x,y⟩
  simp only [ZOrbit,zneg,Prod.fst,Prod.snd,Prod.mk.injEq] at ha' hb' ⊢
  omega

theorem nnear_symm {p q:NPair}(h:NNear p q):NNear q p:=by
  rcases p with ⟨x,y⟩
  rcases q with ⟨z,w⟩
  simp only [NNear,nd,Prod.fst,Prod.snd,ab,max_def,min_def] at *
  omega
theorem source_three (p:NPair)(hp:p≠N0):
    ∃ a b c:NPair, NNear a p ∧ NNear b p ∧ NNear c p ∧ a≠b ∧ a≠c ∧ b≠c:=by
  rcases p with ⟨x,y⟩
  by_cases hx:x=0
  · have hy:0<y:=by
      by_contra hn
      apply hp
      apply Prod.ext <;> simp <;> omega
    refine ⟨(x+1,y),(x,y+1),(x,y-1),?_,?_,?_,?_,?_,?_⟩ <;>
      simp [NNear,nd,ab,max_def,Prod.mk.injEq] <;> omega
  · have hx':0<x:=by omega
    refine ⟨(x+1,y),(x,y+1),(x-1,y),?_,?_,?_,?_,?_,?_⟩ <;>
      simp [NNear,nd,ab,max_def,Prod.mk.injEq] <;> omega
theorem source_axis_union (p:NPair)(h:NNear p NX ∨ NNear p NY):
    p=N0 ∨ p=NC ∨ p=(2,0) ∨ p=(0,2):=by
  rcases p with ⟨x,y⟩
  simp only [NNear,nd,Prod.fst,Prod.snd,ab,max_def] at h
  simp only [Prod.mk.injEq]
  omega

def OrbitInj (j:NPair→ZPair):Prop:=∀ p q,ZOrbit (j p) (j q)→p=q
def EdgePreserving (j:NPair→ZPair):Prop:=∀ p q,NNear p q→ZNear (j p) (j q)

theorem two_class_collision (j:NPair→ZPair)(hi:OrbitInj j)
    (a b c:NPair)(r s:ZPair)(hab:a≠b)(hac:a≠c)(hbc:b≠c)
    (ha:ZOrbit (j a) r ∨ ZOrbit (j a) s)
    (hb:ZOrbit (j b) r ∨ ZOrbit (j b) s)
    (hc:ZOrbit (j c) r ∨ ZOrbit (j c) s):False:=by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;>
    first
    | exact hab (hi a b (zorbit_trans ha (zorbit_symm hb)))
    | exact hac (hi a c (zorbit_trans ha (zorbit_symm hc)))
    | exact hbc (hi b c (zorbit_trans hb (zorbit_symm hc)))

-- The final obstruction uses only three-neighbor pigeonhole and a single square.
theorem forbidden_diagonals (j:NPair→ZPair)(hi:OrbitInj j)(he:EdgePreserving j)
    (horig:ZOrbit (j N0) O)
    (haxis:∀ p,ZOrbit (j p) A ∨ ZOrbit (j p) B → p=NX ∨ p=NY)
    (c d:ZPair)(hcd:(c=Cp ∧ d=Cm) ∨ (c=Cm ∧ d=Cp))
    (hcenter:ZOrbit (j NC) c)(e:NPair)(hd:ZOrbit (j e) d):False:=by
  have hdo:¬ZOrbit d O:=by
    rcases hcd with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have hdc:¬ZOrbit d c:=by
    rcases hcd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hne0:e≠N0:=by
    intro h
    subst e
    exact hdo (zorbit_trans (zorbit_symm hd) horig)
  have hnec:e≠NC:=by
    intro h
    subst e
    exact hdc (zorbit_trans (zorbit_symm hd) hcenter)
  have hfours:∃ r s:ZPair,∀ p,ZNear p d→
      ZOrbit p A ∨ ZOrbit p B ∨ ZOrbit p r ∨ ZOrbit p s:=by
    rcases hcd with ⟨hc,hd'⟩|⟨hc,hd'⟩
    · subst d
      exact ⟨(2,-1),(1,-2),minus_neighbors⟩
    · subst d
      exact ⟨(2,1),(1,2),plus_neighbors⟩
  obtain ⟨r,s,hfour⟩:=hfours
  have hcommon:∀ p,ZNear p c→ZNear p d→ZOrbit p A ∨ ZOrbit p B:=by
    intro p hp hq
    rcases hcd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact diagonals_common p hp hq
    · exact diagonals_common p hq hp
  have haxes:NNear NX e ∨ NNear NY e:=by
    by_contra hn
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩:=source_three e hne0
    have tail:∀ p, NNear p e → ZOrbit (j p) r ∨ ZOrbit (j p) s:=by
      intro p hp
      rcases hfour (j p) (znear_right (he p e hp) hd) with h|h|h|h
      · rcases haxis p (Or.inl h) with h'|h'
        · subst p; exact False.elim (hn (Or.inl hp))
        · subst p; exact False.elim (hn (Or.inr hp))
      · rcases haxis p (Or.inr h) with h'|h'
        · subst p; exact False.elim (hn (Or.inl hp))
        · subst p; exact False.elim (hn (Or.inr hp))
      · exact Or.inl h
      · exact Or.inr h
    exact two_class_collision j hi a b c r s hab hac hbc (tail a ha) (tail b hb) (tail c hc)
  have hecases:e=(2,0) ∨ e=(0,2):=by
    have hh:NNear e NX ∨ NNear e NY:=haxes.elim (fun h=>Or.inl (nnear_symm h))
      (fun h=>Or.inr (nnear_symm h))
    rcases source_axis_union e hh with h|h|h|h
    · exact False.elim (hne0 h)
    · exact False.elim (hnec h)
    · exact Or.inl h
    · exact Or.inr h
  have square (w:NPair)(hwc:NNear w NC)(hwe:NNear w e)(hwx:w≠NX)(hwy:w≠NY):False:=by
    have h:=haxis w (hcommon (j w) (znear_right (he w NC hwc) hcenter)
      (znear_right (he w e hwe) hd))
    exact h.elim hwx hwy
  rcases hecases with rfl|rfl
  · exact square (2,1) (by decide) (by decide) (by decide) (by decide)
  · exact square (1,2) (by decide) (by decide) (by decide) (by decide)

theorem no_adjacent_orbit_bijection (j:NPair→ZPair)(hi:OrbitInj j)
    (hs:∀z:ZPair,∃p:NPair,ZOrbit (j p) z)(he:EdgePreserving j):False:=by
  obtain ⟨o,ho⟩:=hs O
  have ho':o=N0:=by
    by_contra hn
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩:=source_three o hn
    exact two_class_collision j hi a b c A B hab hac hbc
      (zero_neighbors _ (znear_right (he a o ha) ho))
      (zero_neighbors _ (znear_right (he b o hb) ho))
      (zero_neighbors _ (znear_right (he c o hc) ho))
  subst o
  have hx:=zero_neighbors _ (znear_right (he NX N0 (by decide)) ho)
  have hy:=zero_neighbors _ (znear_right (he NY N0 (by decide)) ho)
  have haxes:(ZOrbit (j NX) A ∧ ZOrbit (j NY) B) ∨
      (ZOrbit (j NX) B ∧ ZOrbit (j NY) A):=by
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact False.elim ((by decide : NX≠NY) (hi NX NY (zorbit_trans hx (zorbit_symm hy))))
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩
    · exact False.elim ((by decide : NX≠NY) (hi NX NY (zorbit_trans hx (zorbit_symm hy))))
  have haxis:∀p,ZOrbit (j p) A ∨ ZOrbit (j p) B→p=NX∨p=NY:=by
    intro p hp
    rcases haxes with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rcases hp with hp|hp
    · exact Or.inl (hi p NX (zorbit_trans hp (zorbit_symm hx)))
    · exact Or.inr (hi p NY (zorbit_trans hp (zorbit_symm hy)))
    · exact Or.inr (hi p NY (zorbit_trans hp (zorbit_symm hy)))
    · exact Or.inl (hi p NX (zorbit_trans hp (zorbit_symm hx)))
  have hc1:=he NC NX (by decide)
  have hc2:=he NC NY (by decide)
  have hcenter:ZOrbit (j NC) O ∨ ZOrbit (j NC) Cp ∨ ZOrbit (j NC) Cm:=by
    rcases haxes with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact axes_common _ (znear_right hc1 hx) (znear_right hc2 hy)
    · exact axes_common _ (znear_right hc2 hy) (znear_right hc1 hx)
  rcases hcenter with hc|hc|hc
  · exact (by decide : NC≠N0) (hi NC N0 (zorbit_trans hc (zorbit_symm ho)))
  · obtain ⟨e,hd⟩:=hs Cm
    exact forbidden_diagonals j hi he ho haxis Cp Cm (Or.inl ⟨rfl,rfl⟩) hc e hd
  · obtain ⟨e,hd⟩:=hs Cp
    exact forbidden_diagonals j hi he ho haxis Cm Cp (Or.inr ⟨rfl,rfl⟩) hc e hd

end HLHalf.ReverseTwoLocal
