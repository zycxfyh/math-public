import LovaszCompressedComponents

namespace LovaszMin.BoundaryComponents
open Classical BasisCatalog ReducedIntervalMate PathGaps
noncomputable section
variable {n m:Nat} {g:Graph n} {roots:I→Fin n} {ms:I→Fin n→Fin n}
    (P:SharedPairPath roots ms m) (hm:∀ i,Matching g (some (roots i)) (ms i))
    (r:Fin n) (M:Fin n→Fin n) (hM:Matching g (some r) M)
local notation "Q" => complementMate P
local notation "H" => unionGraph Q M (And.left (complementMate_spec P hm)) (mate_involution hM)
variable (B:CompressedBoundary P.e (complementMate P) M (complementMate_spec P hm).1 (mate_involution hM) r)
    (hu:∀ i:I,i=1∨i=2→∀ p,Matching g (some (roots i)) p→p=ms i)
include hm hM hu

/-- Native uniqueness contradiction from a genuine component selection
and a path-only replacement on the unselected vertices. -/
theorem endpoint_switch_contradiction (C:Fin n→Prop)
    (hC:∀ x y,C x→(H).Reachable x y→C y) (hCr:¬C r)
    (d a:Fin (2*m+1)) (hd:d.val=0∨d.val=2*m) (hCd:¬C (P.e d))
    (hCa:C (P.e a)) (ha:a≠B.s) (hn:¬pathStep a (B.mate a))
    (f:Fin (2*m+1)→Fin (2*m+1)) (hf:Function.Involutive f)
    (hfix:∀ x,f x=x↔x=d∨C (P.e x))
    (hstep:∀ x,x≠d→¬C (P.e x)→¬C (P.e (f x)) ∧ pathStep x (f x)) : False := by
  have hselRoot (v) (hv:C v) : v=r ↔ v=P.e d :=
    ⟨fun he=>False.elim (hCr (he ▸ hv)),fun he=>False.elim (hCd (he ▸ hv))⟩
  have hpathRoot (x) (hx:¬C (P.e x)) : f x=x↔P.e x=P.e d := by
    rw [hfix,P.e.injective.eq_iff]
    exact ⟨fun h=>h.resolve_right hx,Or.inl⟩
  have hclosed (x) (hx:¬C (P.e x)) : ¬C (P.e (f x)) := by
    by_cases he:x=d
    · subst x
      rw [(hfix d).mpr (Or.inl rfl)]
      exact hx
    · exact (hstep x he hx).1
  have hedge (x) (hx:¬C (P.e x)) (hne:P.e x≠P.e d) :
      g.adj (P.e x) (P.e (f x))=true :=
    path_step_actual P hm _ _ ((hstep x (fun h=>hne (congrArg P.e h)) hx).2)
  obtain ⟨N,hN,hsel,_,_⟩ := lift_selected_components P hm r M hM C hC (P.e d) f hf
    (Or.inr ⟨d,rfl⟩) hselRoot hpathRoot hclosed hedge
  have htarget : ∃ i:I,(i=1∨i=2)∧P.e d=roots i := by
    rcases hd with hd|hd
    · exact ⟨2,Or.inr rfl,(congrArg P.e (Fin.ext hd)).trans P.start⟩
    · exact ⟨1,Or.inl rfl,(congrArg P.e (Fin.ext hd)).trans P.finish⟩
  obtain ⟨i,hi,he⟩:=htarget
  rw [he] at hN
  have hEq := hu i hi N hN
  have hdiff := component_matching_differs P hm r M hM B a ha hn i hi
  exact hdiff ((hsel _ hCa).symm.trans (congrArg (fun v=>v (P.e a)) hEq))

/-- An actual opposite-parity nonconsecutive compressed pair would
produce a different matching at one unique endpoint. -/
theorem ordered_pair_step_or_same (a b:Fin (2*m+1))
    (ha:a≠B.s) (hab:a.val<b.val) (hmate:B.mate a=b) :
    pathStep a b ∨ parity a=parity b := by
  by_contra h
  have hn : ¬pathStep a b := fun hh=>h (Or.inl hh)
  have hpar : parity a≠parity b := fun hh=>h (Or.inr hh)
  let C (v:Fin n) := (H).Reachable (P.e a) v
  have hCpath (x:Fin (2*m+1)) : C (P.e x)↔x=a∨x=b := by
    change (H).Reachable (P.e a) (P.e x)↔_
    rw [compressed_component_path P hm r M hM B a x ha,hmate]
  have hCroot:¬C r := compressed_component_no_root P hm r M hM B a ha
  obtain ⟨d,hd,hda,hdb,f,hf,hfix,hstep⟩:=two_holes a b hab hpar
  have hCd : ¬C (P.e d) := fun he=>((hCpath d).mp he).elim hda hdb
  have hCa : C (P.e a) := (hCpath a).mpr (Or.inl rfl)
  have hfix' (x) : f x=x↔x=d∨C (P.e x) := by rw [hCpath,hfix]
  have hstep' (x) (hx:x≠d) (hc:¬C (P.e x)) : ¬C (P.e (f x))∧pathStep x (f x) := by
    obtain ⟨⟨_,ha,hb⟩,hs⟩:=hstep x hx (fun he=>hc ((hCpath x).mpr (Or.inl he)))
      (fun he=>hc ((hCpath x).mpr (Or.inr he)))
    exact ⟨fun he=>((hCpath _).mp he).elim ha hb,hs⟩
  exact endpoint_switch_contradiction P hm r M hM B hu C (fun _ _ hx hy=>hx.trans hy)
    hCroot d a hd hCd hCa ha (by simpa [hmate] using hn) f hf hfix' hstep'

theorem compressed_step_or_same (a:Fin (2*m+1)) (ha:a≠B.s) :
    pathStep a (B.mate a)∨parity a=parity (B.mate a) := by
  let b:=B.mate a
  have hd : a.val≠b.val := fun h=>B.noFixed a ha (Fin.ext h.symm)
  rcases lt_or_gt_of_ne hd with h|h
  · exact ordered_pair_step_or_same P hm r M hM B hu a b ha h rfl
  · have hh := ordered_pair_step_or_same P hm r M hM B hu b a (B.retained a ha) h (B.involutive a)
    rcases hh with hh|hh
    · exact Or.inl (hh.elim Or.inr Or.inl)
    · exact Or.inr hh.symm

/-- Actual interlacing of opposite-parity chords is impossible, using
the union of their two real components and five explicit even path
intervals. No global simultaneous chord availability assumption. -/
theorem ordered_interlace_impossible (a b c d:Fin (2*m+1))
    (hab:a.val<b.val) (hbc:b.val<c.val) (hcd:c.val<d.val)
    (hac:B.mate a=c) (hbd:B.mate b=d)
    (hpa:parity a=parity c) (hpb:parity b=parity d) (hpar:parity a≠parity b) : False := by
  have ha:a≠B.s := by
    intro he
    have hh:=hac
    rw [he,B.fixed] at hh
    have hev:=congrArg Fin.val (he.trans hh)
    omega
  have hb:b≠B.s := by
    intro he
    have hh:=hbd
    rw [he,B.fixed] at hh
    have hev:=congrArg Fin.val (he.trans hh)
    omega
  let C (v:Fin n) := (H).Reachable (P.e a) v ∨ (H).Reachable (P.e b) v
  have hCpath (x:Fin (2*m+1)) : C (P.e x)↔ x=a∨x=b∨x=c∨x=d := by
    change ((H).Reachable (P.e a) (P.e x)∨(H).Reachable (P.e b) (P.e x))↔_
    rw [compressed_component_path P hm r M hM B a x ha,
        compressed_component_path P hm r M hM B b x hb,hac,hbd]
    tauto
  have hCroot:¬C r := fun h=>h.elim (compressed_component_no_root P hm r M hM B a ha)
    (compressed_component_no_root P hm r M hM B b hb)
  obtain ⟨t,ht,hta,htb,htc,htd,f,hf,hfix,hstep⟩:=four_holes a b c d hab hbc hcd hpa hpb hpar
  have hCt : ¬C (P.e t) := fun he=>((hCpath t).mp he).elim hta (fun he=>he.elim htb (fun he=>he.elim htc htd))
  have hCa : C (P.e a) := (hCpath a).mpr (Or.inl rfl)
  have hn : ¬pathStep a (B.mate a) := by rw [hac]; unfold pathStep; omega
  have hfix' (x) : f x=x↔x=t∨C (P.e x) := by rw [hCpath,hfix]
  have hstep' (x) (hx:x≠t) (hc:¬C (P.e x)) : ¬C (P.e (f x))∧pathStep x (f x) := by
    obtain ⟨⟨_,ha,hb,hc',hd⟩,hs⟩:=hstep x hx (fun he=>hc ((hCpath x).mpr (Or.inl he)))
      (fun he=>hc ((hCpath x).mpr (Or.inr (Or.inl he))))
      (fun he=>hc ((hCpath x).mpr (Or.inr (Or.inr (Or.inl he)))))
      (fun he=>hc ((hCpath x).mpr (Or.inr (Or.inr (Or.inr he)))))
    exact ⟨fun he=>((hCpath _).mp he).elim ha (fun he=>he.elim hb (fun he=>he.elim hc' hd)),hs⟩
  exact endpoint_switch_contradiction P hm r M hM B hu C
    (fun _ _ hx hy=>hx.elim (fun h=>Or.inl (h.trans hy)) (fun h=>Or.inr (h.trans hy)))
    hCroot t a ht hCt hCa ha hn f hf hfix' hstep'

/-- The actual native compression now qualifies the abstract reduced
mate theorem: both geometric hypotheses come from original endpoint
uniqueness, not from a trusted enumeration or assumed virtual graph. -/
def original_reducedMate : ReducedMate (2*m+1) B.s where
  mate := B.mate
  retained := B.retained
  involutive := fun x _=>B.involutive x
  noFixed := B.noFixed
  stepOrSame := compressed_step_or_same P hm r M hM B hu
  noninterlace := by
    intro a b i j hab hij ham him hpa hpi hne
    intro h
    rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
    · exact ordered_interlace_impossible P hm r M hM B hu a i b j h1 h2 h3 ham him hpa hpi hne
    · exact ordered_interlace_impossible P hm r M hM B hu i a j b h1 h2 h3 him ham hpi hpa hne.symm

#print axioms endpoint_switch_contradiction
#print axioms ordered_pair_step_or_same
#print axioms compressed_step_or_same
#print axioms ordered_interlace_impossible
#print axioms original_reducedMate
end
end LovaszMin.BoundaryComponents
